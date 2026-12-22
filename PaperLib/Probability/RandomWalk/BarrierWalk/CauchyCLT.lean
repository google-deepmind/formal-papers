module

public import PaperLib.Probability.RandomWalk.BarrierWalk.CauchyTailKernel
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Affine

/-!
# Generalized Central Limit Theorem in the Asymmetric Cauchy Domain of Attraction

This module proves the generalized central limit theorem in the asymmetric Cauchy domain of
attraction ($\alpha = 1$, $\beta = -1$) for $\mathbb{N}$-valued independent identically
distributed random variables whose tail satisfies $P(\xi_0 \ge n) \sim \ell(n) / n$ for an
arbitrary (not necessarily Borel-measurable) slowly varying function $\ell$, together with an
explicit inverse-quadratic probability mass function $P(\xi = k) = \frac{1}{k(k+1)}$ ($k \ge 1$)
instantiating all hypotheses with $\ell \equiv 1$ and $c(x) = x$, under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.tendsto_natCast_mul_cos_sub_one_of_pos`,
  `ProbabilityTheory.tendsto_natCast_mul_sin_sub_phi_of_pos`,
  `ProbabilityTheory.tendsto_natCast_mul_theta_sq`: oscillatory cosine and sine tail-kernel
  limits and quadratic centering-phase negligibility without measurability assumptions on $\ell$.
* `ProbabilityTheory.tendsto_charFun_partialSum_cauchyDomain`,
  `ProbabilityTheory.tendstoInDistribution_partialSum_cauchyDomain`,
  `ProbabilityTheory.tendstoInDistribution_partialSum_cauchyDomain_unshifted`: characteristic
  function convergence and shifted/unshifted distributional convergence of normalized partial
  sums to the reflected canonical spectrally negative $1$-stable law.
* `ProbabilityTheory.cauchyTailPMF`, `ProbabilityTheory.cauchyTailPMF_toMeasure_real_Ici`,
  `ProbabilityTheory.cauchyTailIIDMeasure`,
  `ProbabilityTheory.tendsto_truncatedMean_cauchyTailPMF_atTop`,
  `ProbabilityTheory.tendstoInDistribution_cauchyTailIID_partialSum`,
  `ProbabilityTheory.tendstoInDistribution_cauchyTailIID_partialSum_unshifted`: concrete
  Cauchy-tail probability mass function $P(\xi = k) = \frac{1}{k(k+1)}$, infinite truncated-mean
  divergence, and explicit i.i.d. partial-sum distributional limit witnesses.

## References

* Laura Eslava, Sergio I. López, Marco L. Ortiz, *A degree-biased cutting process for random
  recursive trees*, arXiv:2408.05168 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Real
open scoped Asymptotics ENNReal Interval NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Trigonometric Tail-Kernel Asymptotics -/

section TailKernel

private lemma integral_ite_ge_eq_integral_of_le {F : ℝ → ℝ} {a K : ℝ} (ha0 : 0 ≤ a) (haK : a ≤ K)
    (hF : IntervalIntegrable F volume a K) :
    ∫ w in (0 : ℝ)..K, (if a ≤ w then F w else 0) = ∫ w in a..K, F w := by
  have h_sing : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a := ae_iff.mpr (by simp)
  have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ι (0 : ℝ) a → (if a ≤ x then F x else 0) = 0 :=
    h_sing.mono fun x hx hm ↦ by
      rw [uIoc_of_le ha0] at hm
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (lt_of_le_of_ne hm.2 hx).not_ge
  have h0a : IntervalIntegrable (fun w ↦ if a ≤ w then F w else 0) volume 0 a :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (h0.mono fun _ h hx ↦ (h hx).symm))
  have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ι a K → (if a ≤ x then F x else 0) = F x :=
    ae_of_all _ fun _ hx ↦ by
      rw [uIoc_of_le haK] at hx; exact ite_eq_left_iff.mpr fun h ↦ absurd hx.1.le h
  have haK_int : IntervalIntegrable (fun w ↦ if a ≤ w then F w else 0) volume a K :=
    hF.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (h1.mono fun _ h hx ↦ (h hx).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals h0a haK_int,
    (intervalIntegral.integral_congr_ae h0).trans intervalIntegral.integral_zero, zero_add,
    intervalIntegral.integral_congr_ae h1]

private lemma integral_change_var_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} (κ : ℝ → ℝ) {t ck a b : ℝ} (ht : 0 < t) (hck : 0 < ck) (k : ℕ) :
    (k : ℝ) * ∫ y in a..b, (t / ck) * κ ((t / ck) * y) * P.real {ω | y < (X ω : ℝ)} =
      ∫ w in (t * a / ck)..(t * b / ck), κ w * ((k : ℝ) * P.real {ω | w * ck / t < (X ω : ℝ)}) := by
  let u := t / ck
  have hc := intervalIntegral.smul_integral_comp_mul_left
    (f := fun w ↦ κ w * ((k : ℝ) * P.real {ω | w * ck / t < (X ω : ℝ)})) (a := a) (b := b) u
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul,
    show u * a = t * a / ck by dsimp only [u]; ring,
    show u * b = t * b / ck by dsimp only [u]; ring] at hc
  rw [← hc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [show (u * y) * ck / t = y by dsimp only [u]; field_simp [ht.ne', hck.ne'] ]
  dsimp only [u]; ring

section PrivateTailHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ}

private lemma antitone_measureReal_lt (X : Ω → ℕ) :
    Antitone (fun y : ℝ ↦ P.real {ω | y < (X ω : ℝ)}) :=
  fun _ _ hab ↦ measureReal_mono fun _ h ↦ lt_of_le_of_lt hab h

private lemma abs_natCast_mul_integral_small_le {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_bd : ∀ θ : ℝ, |ψ θ| ≤ |θ|) {T₀ t ck : ℝ} (hT₀ : 0 ≤ T₀) (ht : 0 ≤ t) (hck : 0 < ck)
    (k : ℕ) :
    |(k : ℝ) * ∫ y in (0 : ℝ)..T₀, (t / ck) * ψ ((t / ck) * y) * P.real {ω | y < (X ω : ℝ)}| ≤
      (t ^ 2 * T₀ ^ 2) * ((k : ℝ) / ck ^ 2) := by
  have hG := antitone_measureReal_lt (P := P) X
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), ← Real.norm_eq_abs]
  have h_bd : ‖∫ y in (0 : ℝ)..T₀, (t / ck) * ψ ((t / ck) * y) * P.real {ω | y < (X ω : ℝ)}‖ ≤
      ∫ _ in (0 : ℝ)..T₀, (t / ck) ^ 2 * T₀ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hT₀).trans
      (intervalIntegral.integral_mono_on hT₀
        ((hG.intervalIntegrable (μ := volume)).continuousOn_mul (by fun_prop)).norm
        intervalIntegrable_const fun y hy ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (div_nonneg ht hck.le),
      abs_of_nonneg measureReal_nonneg]
    have hψ : |ψ ((t / ck) * y)| ≤ (t / ck) * T₀ := (hψ_bd _).trans <| by
      rw [abs_mul, abs_of_nonneg (div_nonneg ht hck.le), abs_of_nonneg hy.1]
      exact mul_le_mul_of_nonneg_left hy.2 (div_nonneg ht hck.le)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hψ (div_nonneg ht hck.le)) measureReal_le_one
      measureReal_nonneg (by positivity)).trans_eq (by ring)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_bd
  exact (mul_le_mul_of_nonneg_left h_bd (Nat.cast_nonneg k)).trans_eq (by ring)

private lemma tendsto_natCast_mul_tail_comp {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {c : ℝ → ℝ} (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (X ω : ℝ)}) atTop (𝓝 1))
    {t w : ℝ} (ht : 0 < t) (hw : 0 < w) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * P.real {ω | w * c (k : ℝ) / t < (X ω : ℝ)})
      atTop (𝓝 (t / w)) := by
  obtain ⟨L, _, hL, hL_nat, hL_lt, hL_le⟩ :=
    exists_measurable_isSlowlyVarying_tail_equiv (P := P) hℓ htail
  let s : ℝ := w / t
  have hs : 0 < s := div_pos hw ht
  have hc_top := tendsto_cauchyScale_atTop hL (ξ := fun _ ↦ X) hL_nat hc_lim
  have hsc_top := hc_top.const_mul_atTop hs
  have hGge_inv := (tendsto_id_mul_tail_div hL hL_le).inv₀ one_ne_zero
  rw [inv_one] at hGge_inv
  have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * P.real {ω | c (k : ℝ) ≤ (X ω : ℝ)}) atTop (𝓝 1) :=
    hc_lim.comp tendsto_natCast_atTop_atTop
  have hprod := (((h1.mul ((tendsto_id_mul_tail_div hL hL_lt).comp
    (hsc_top.comp tendsto_natCast_atTop_atTop))).mul
    (hGge_inv.comp (hc_top.comp tendsto_natCast_atTop_atTop))).mul
    ((hL.tendsto_div hs).comp (hc_top.comp tendsto_natCast_atTop_atTop))).mul_const s⁻¹
  rw [one_mul, one_mul, one_mul, one_mul, show s⁻¹ = t / w by simp [s, inv_div] ] at hprod
  refine hprod.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hc_top.eventually_gt_atTop 0),
    tendsto_natCast_atTop_atTop.eventually (hc_top.eventually hL.eventually_ne_zero),
    tendsto_natCast_atTop_atTop.eventually (hsc_top.eventually hL.eventually_ne_zero),
    h1.eventually_ne one_ne_zero] with k hck hLc hLsc hkG
  have h_sc : s * c (k : ℝ) = w * c (k : ℝ) / t := by dsimp only [s]; ring
  have hLsc' : L (w * c (k : ℝ) / t) ≠ 0 := h_sc ▸ hLsc
  dsimp only [Function.comp_apply]; rw [h_sc]
  set p := P.real {ω | w * c (k : ℝ) / t < (X ω : ℝ)}
  set q := P.real {ω | c (k : ℝ) ≤ (X ω : ℝ)}
  change (k : ℝ) * q * ((w * c (k : ℝ) / t) * p / L (w * c (k : ℝ) / t)) *
    (c (k : ℝ) * q / L (c (k : ℝ)))⁻¹ * (L (w * c (k : ℝ) / t) / L (c (k : ℝ))) * (t / w) =
    (k : ℝ) * p
  field_simp [hck.ne', hLc, hLsc', right_ne_zero_of_mul hkG, ht.ne', hw.ne']

private lemma tendsto_natCast_div_cauchyScale_sq {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {c : ℝ → ℝ} (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (X ω : ℝ)}) atTop (𝓝 1)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) / c (k : ℝ) ^ 2) atTop (𝓝 0) := by
  obtain ⟨L, hL_meas, hL, hL_nat, _, hL_le⟩ :=
    exists_measurable_isSlowlyVarying_tail_equiv (P := P) hℓ htail
  have hc_top := tendsto_cauchyScale_atTop hL (ξ := fun _ ↦ X) hL_nat hc_lim
  have h_rpow : Tendsto (fun k : ℕ ↦ c (k : ℝ) * L (c (k : ℝ))) atTop atTop :=
    ((hL.tendsto_rpow_mul_atTop hL_meas zero_lt_one).comp
      (hc_top.comp tendsto_natCast_atTop_atTop)).congr
      (fun _ ↦ by dsimp only [Function.comp_apply]; rw [Real.rpow_one])
  have hGge_inv := (tendsto_id_mul_tail_div hL hL_le).inv₀ one_ne_zero
  rw [inv_one] at hGge_inv
  have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * P.real {ω | c (k : ℝ) ≤ (X ω : ℝ)}) atTop (𝓝 1) :=
    hc_lim.comp tendsto_natCast_atTop_atTop
  have hp := (h1.mul (hGge_inv.comp (hc_top.comp tendsto_natCast_atTop_atTop))).mul
    (tendsto_inv_atTop_zero.comp h_rpow)
  rw [one_mul, one_mul] at hp
  refine hp.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hc_top.eventually_gt_atTop 0),
    tendsto_natCast_atTop_atTop.eventually (hc_top.eventually hL.eventually_ne_zero),
    h1.eventually_ne one_ne_zero] with k hck hLc hkG
  dsimp only [Function.comp_apply]; field_simp [hck.ne', hLc, right_ne_zero_of_mul hkG]

private lemma tendsto_integral_Ioc_kernel_mul_tail {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {c : ℝ → ℝ} (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (X ω : ℝ)}) atTop (𝓝 1))
    {t b T₀ : ℝ} (ht : 0 < t) (hb : 0 < b) (hT₀ : 1 ≤ T₀) {K₁ : ℕ}
    (hK₁_ck : ∀ k : ℕ, K₁ ≤ k → T₀ ≤ c (k : ℝ))
    (hK₁_bd : ∀ k : ℕ, K₁ ≤ k → ∀ y : ℝ, T₀ ≤ y → (k : ℝ) * P.real {ω | y < (X ω : ℝ)} ≤
      16 * max ((c (k : ℝ) / y) ^ (1 / 2 : ℝ)) ((c (k : ℝ) / y) ^ (3 / 2 : ℝ)))
    {κ : ℝ → ℝ} (hκ_meas : Measurable κ)
    (hκ_bd : ∀ w ∈ Ioc (0 : ℝ) b, |κ w| ≤ if w ≤ t then w else 1) :
    Tendsto (fun k : ℕ ↦ ∫ w in (0 : ℝ)..b, (if t * T₀ / c (k : ℝ) ≤ w then
        κ w * ((k : ℝ) * P.real {ω | w * c (k : ℝ) / t < (X ω : ℝ)}) else 0))
      atTop (𝓝 (∫ w in (0 : ℝ)..b, κ w * (t / w))) := by
  let G : ℝ → ℝ := fun y ↦ P.real {ω | y < (X ω : ℝ)}
  have hG_anti : Antitone G := antitone_measureReal_lt (P := P) X
  let M : ℝ := 16 * max (t ^ (3 / 2 : ℝ)) (t ^ (1 / 2 : ℝ))
  let bound : ℝ → ℝ := fun w ↦ M * w ^ (-(1 / 2 : ℝ))
  have h_meas : ∀ᶠ k : ℕ in atTop, AEStronglyMeasurable
      (fun w ↦ if t * T₀ / c (k : ℝ) ≤ w then κ w * ((k : ℝ) * G (w * c (k : ℝ) / t)) else 0)
      (volume.restrict (Ι 0 b)) := Eventually.of_forall fun k ↦
    ((hκ_meas.mul (measurable_const.mul
      (hG_anti.measurable.comp ((measurable_id.mul_const _).div_const t)))).ite
      (measurableSet_le measurable_const measurable_id) measurable_const).aestronglyMeasurable
  have h_bd : ∀ᶠ k : ℕ in atTop, ∀ᵐ w ∂volume, w ∈ Ι (0 : ℝ) b →
      ‖if t * T₀ / c (k : ℝ) ≤ w then κ w * ((k : ℝ) * G (w * c (k : ℝ) / t)) else 0‖ ≤
        bound w := by
    filter_upwards [eventually_ge_atTop K₁] with k hk
    filter_upwards with w hw
    rw [uIoc_of_le hb.le] at hw; have hw_pos : 0 < w := hw.1
    have hck_pos : 0 < c (k : ℝ) := (zero_lt_one.trans_le hT₀).trans_le (hK₁_ck k hk)
    by_cases h_w : t * T₀ / c (k : ℝ) ≤ w
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h_w h]
      have hy_ge : T₀ ≤ w * c (k : ℝ) / t := by
        rw [le_div_iff₀ ht, div_le_iff₀ hck_pos] at *; nlinarith
      have hG_bd : (k : ℝ) * G (w * c (k : ℝ) / t) ≤
          16 * max ((t / w) ^ (1 / 2 : ℝ)) ((t / w) ^ (3 / 2 : ℝ)) := by
        have h1 := hK₁_bd k hk (w * c (k : ℝ) / t) hy_ge
        rwa [show c (k : ℝ) / (w * c (k : ℝ) / t) = t / w by
          field_simp [ht.ne', hck_pos.ne', hw_pos.ne'] ] at h1
      have hκw := hκ_bd w hw
      have h_kern : |κ w| * (16 * max ((t / w) ^ (1 / 2 : ℝ)) ((t / w) ^ (3 / 2 : ℝ))) ≤
          bound w := by
        rcases le_or_gt w t with hwt | htw
        · simp only [hwt, ↓reduceIte] at hκw
          rw [max_eq_right (Real.rpow_le_rpow_of_exponent_le ((one_le_div hw_pos).mpr hwt)
            (by norm_num)), Real.div_rpow ht.le hw_pos.le]
          have ht_le : t ^ (3 / 2 : ℝ) ≤ max (t ^ (3 / 2 : ℝ)) (t ^ (1 / 2 : ℝ)) := le_max_left _ _
          calc |κ w| * (16 * (t ^ (3 / 2 : ℝ) / w ^ (3 / 2 : ℝ)))
              ≤ w * (16 * (t ^ (3 / 2 : ℝ) / w ^ (3 / 2 : ℝ))) := by gcongr
            _ = 16 * t ^ (3 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) := by
                rw [div_eq_mul_inv, ← Real.rpow_neg hw_pos.le,
                  show w * (16 * (t ^ (3 / 2 : ℝ) * w ^ (-(3 / 2 : ℝ)))) =
                    16 * t ^ (3 / 2 : ℝ) * (w ^ (1 : ℝ) * w ^ (-(3 / 2 : ℝ))) by
                    rw [Real.rpow_one]; ring, ← Real.rpow_add hw_pos]; norm_num
            _ ≤ bound w := by dsimp only [bound, M]; gcongr
        · simp only [not_le.mpr htw, ↓reduceIte] at hκw
          rw [max_eq_left (Real.rpow_le_rpow_of_exponent_ge (div_pos ht hw_pos)
            ((div_le_one hw_pos).mpr htw.le) (by norm_num)), Real.div_rpow ht.le hw_pos.le]
          have ht_le : t ^ (1 / 2 : ℝ) ≤ max (t ^ (3 / 2 : ℝ)) (t ^ (1 / 2 : ℝ)) := le_max_right _ _
          calc |κ w| * (16 * (t ^ (1 / 2 : ℝ) / w ^ (1 / 2 : ℝ)))
              ≤ 1 * (16 * (t ^ (1 / 2 : ℝ) / w ^ (1 / 2 : ℝ))) := by gcongr
            _ = 16 * t ^ (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) := by
                rw [Real.rpow_neg hw_pos.le, div_eq_mul_inv]; ring
            _ ≤ bound w := by dsimp only [bound, M]; gcongr
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg)]
      exact (mul_le_mul_of_nonneg_left hG_bd (abs_nonneg _)).trans h_kern
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h_w, norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (le_max_of_le_left (Real.rpow_nonneg ht.le _)))
        (Real.rpow_nonneg hw_pos.le _)
  have hc_top := tendsto_cauchyScale_atTop hℓ (ξ := fun _ ↦ X) htail hc_lim
  have h_lim : ∀ᵐ w ∂volume, w ∈ Ι (0 : ℝ) b → Tendsto (fun k : ℕ ↦
      if t * T₀ / c (k : ℝ) ≤ w then κ w * ((k : ℝ) * G (w * c (k : ℝ) / t)) else 0)
      atTop (𝓝 (κ w * (t / w))) := ae_of_all _ fun w hw ↦ by
    rw [uIoc_of_le hb.le] at hw
    refine ((tendsto_const_nhds (x := κ w)).mul
      (tendsto_natCast_mul_tail_comp hℓ htail hc_lim ht hw.1)).congr' ?_
    filter_upwards [((tendsto_const_nhds (x := t * T₀)).div_atTop
      (hc_top.comp tendsto_natCast_atTop_atTop)).eventually (gt_mem_nhds hw.1)] with k hk
    dsimp only [Function.comp_apply] at hk
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk.le h]
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound h_meas h_bd
    ((intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul M) h_lim

private lemma tendsto_of_cauchy_kernel_approx {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {c : ℝ → ℝ} (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (X ω : ℝ)}) atTop (𝓝 1))
    {t L : ℝ} (ht : 0 < t) {A S : ℕ → ℝ} {B : ℝ → ℝ → ℝ} {J_lim : ℝ → ℝ}
    (hS : Tendsto S atTop (𝓝 0))
    (h_err : ∀ K : ℝ, t < K → ∀ᶠ k : ℕ in atTop,
      |A k - (S k + B K (k : ℝ))| ≤ 2 * ((k : ℝ) * P.real {ω | K * c (k : ℝ) / t < (X ω : ℝ)}))
    (h_B : ∀ K : ℝ, t < K → Tendsto (fun k : ℕ ↦ B K (k : ℝ)) atTop (𝓝 (J_lim K)))
    (h_J : Tendsto J_lim atTop (𝓝 L)) :
    Tendsto A atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp h_J (ε / 4) (by positivity)
  let K : ℝ := max K₂ (max (t + 1) (8 * t / ε + 1))
  have hK_t : t < K := lt_of_lt_of_le (lt_add_one t) ((le_max_left _ _).trans (le_max_right _ _))
  have hK_eps : 8 * t / ε < K :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right _ _))
  have h_dir : |J_lim K - L| < ε / 4 := by simpa only [Real.dist_eq] using hK₂ K (le_max_left _ _)
  have h_tail_2 := (tendsto_natCast_mul_tail_comp hℓ htail hc_lim ht (ht.trans hK_t)).const_mul 2
  have h_2tK : 2 * (t / K) < ε / 4 := by
    rw [div_lt_iff₀ hε] at hK_eps
    rw [← mul_div_assoc, div_lt_div_iff₀ (ht.trans hK_t) (by norm_num : (0 : ℝ) < 4)]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| (h_err K hK_t).and <|
    (h_tail_2.eventually (gt_mem_nhds h_2tK)).and <|
    (hS.eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < ε / 4))).and
    ((h_B K hK_t).eventually (Metric.ball_mem_nhds (J_lim K) (by positivity : (0 : ℝ) < ε / 4)))
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hk_err, hk_tail, hk_S, hk_B⟩ := hN k hk
  rw [Real.dist_eq, sub_zero] at hk_S; rw [Real.dist_eq] at hk_B; rw [Real.dist_eq]
  have htri1 := abs_add_le (A k - (S k + B K (k : ℝ))) ((S k + B K (k : ℝ)) - L)
  rw [sub_add_sub_cancel, add_sub_assoc] at htri1
  have htri2 := abs_add_le (S k) (B K (k : ℝ) - L)
  have htri3 := abs_add_le (B K (k : ℝ) - J_lim K) (J_lim K - L)
  rw [sub_add_sub_cancel] at htri3
  linarith [hk_err, hk_tail, hk_S, hk_B, h_dir]

private lemma eventually_cauchyScale_rpow_le {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {c : ℝ → ℝ} (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (X ω : ℝ)}) atTop (𝓝 1)) :
    ∀ᶠ k : ℕ in atTop, ((k : ℝ) / 4) ^ (4 / 5 : ℝ) ≤ c (k : ℝ) := by
  obtain ⟨L, hL_meas, hL, hL_nat, _, hL_le⟩ :=
    exists_measurable_isSlowlyVarying_tail_equiv (P := P) hℓ htail
  have hc_top := tendsto_cauchyScale_atTop hL (ξ := fun _ ↦ X) hL_nat hc_lim
  have hGge_rat := tendsto_id_mul_tail_div hL hL_le
  have h_low := hL.tendsto_rpow_mul_atTop hL_meas (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (hc_top.eventually_gt_atTop 0),
    tendsto_natCast_atTop_atTop.eventually (hc_top.eventually hL.eventually_pos),
    tendsto_natCast_atTop_atTop.eventually
      (hc_top.eventually (hGge_rat.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))),
    tendsto_natCast_atTop_atTop.eventually (hc_top.eventually (h_low.eventually_ge_atTop 1)),
    (hc_lim.comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with k hk1 hck hLc hcG hc_low hkG
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hLc_ge : c (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤ L (c (k : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hc_low (Real.rpow_nonneg hck.le (-(1 / 4)))
    rwa [← mul_assoc, ← Real.rpow_add hck, neg_add_cancel, Real.rpow_zero, one_mul, mul_one] at hm
  rw [lt_div_iff₀ hLc] at hcG
  have h2 : (1 / 2) * c (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      c (k : ℝ) * P.real {ω | c (k : ℝ) ≤ (X ω : ℝ)} := by nlinarith
  rw [mul_comm (c (k : ℝ)) _, ← div_le_iff₀ hck] at h2
  have hc_low' : (1 / 2) * c (k : ℝ) ^ (-(5 / 4 : ℝ)) ≤ P.real {ω | c (k : ℝ) ≤ (X ω : ℝ)} := by
    refine (le_of_eq ?_).trans h2
    rw [show c (k : ℝ) ^ (-(5 / 4 : ℝ)) = c (k : ℝ) ^ (-(1 / 4 : ℝ)) * c (k : ℝ) ^ (-1 : ℝ) by
      rw [← Real.rpow_add hck]; norm_num, Real.rpow_neg_one, div_eq_mul_inv]; ring
  have hk_pow : (k : ℝ) / 4 ≤ c (k : ℝ) ^ (5 / 4 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hc_low' hk_pos.le).trans
      (show (k : ℝ) * P.real {ω | c (k : ℝ) ≤ (X ω : ℝ)} ≤ 2 from hkG.le))
      (Real.rpow_pos_of_pos hck (5 / 4)).le
    have hs : (k : ℝ) * ((1 / 2 : ℝ) * c (k : ℝ) ^ (-(5 / 4 : ℝ)) * c (k : ℝ) ^ (5 / 4 : ℝ)) =
        (k : ℝ) / 2 := by
      rw [mul_assoc (1 / 2 : ℝ), ← Real.rpow_add hck, neg_add_cancel, Real.rpow_zero, mul_one]; ring
    linarith [hm, hs]
  exact (Real.rpow_le_rpow (by positivity) hk_pow (by norm_num)).trans_eq
    (by rw [← Real.rpow_mul hck.le]; norm_num)

private lemma eventually_integral_tailLt_le_rpow {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ))) :
    ∃ C₁ > 0, ∀ᶠ u : ℝ in atTop,
      ∫ y in (0 : ℝ)..u, P.real {ω | y < (X ω : ℝ)} ≤ C₁ * u ^ (1 / 4 : ℝ) := by
  obtain ⟨L, hL_meas, hL, _, hL_lt, _⟩ :=
    exists_measurable_isSlowlyVarying_tail_equiv (P := P) hℓ htail
  let G : ℝ → ℝ := fun y ↦ P.real {ω | y < (X ω : ℝ)}
  have hG_anti : Antitone G := antitone_measureReal_lt (P := P) X
  have h_up := hL.tendsto_rpow_neg_mul_nhds_zero hL_meas (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp <| (eventually_ge_atTop (1 : ℝ)).and <|
    hL.eventually_pos.and <|
    ((tendsto_id_mul_tail_div hL hL_lt).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
    (h_up.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have hY₀_ge : 1 ≤ Y₀ := (hY₀ Y₀ le_rfl).1
  have hY₀_pos : 0 < Y₀ := zero_lt_one.trans_le hY₀_ge
  refine ⟨Y₀ + 8, by positivity, eventually_ge_atTop Y₀ |>.mono fun u hu ↦ ?_⟩
  have h_split := intervalIntegral.integral_add_adjacent_intervals
    (hG_anti.intervalIntegrable (μ := volume) (a := 0) (b := Y₀))
    (hG_anti.intervalIntegrable (μ := volume) (a := Y₀) (b := u))
  have h_head : ∫ y in (0 : ℝ)..Y₀, G y ≤ Y₀ :=
    (intervalIntegral.integral_mono_on hY₀_pos.le (hG_anti.intervalIntegrable (μ := volume))
      intervalIntegrable_const fun _ _ ↦ by simpa using measureReal_le_one).trans_eq (by simp)
  have h_mono : ∫ y in Y₀..u, G y ≤ ∫ y in Y₀..u, 2 * y ^ (-(3 / 4 : ℝ)) := by
    refine intervalIntegral.integral_mono_on hu (hG_anti.intervalIntegrable (μ := volume))
      ((intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ))).const_mul 2) fun y hy ↦ ?_
    have hy_pos : 0 < y := hY₀_pos.trans_le hy.1
    obtain ⟨_, hLy_pos, hy_G, hy_up⟩ := hY₀ y hy.1
    rw [div_lt_iff₀ hLy_pos] at hy_G
    have hLy_le : L y ≤ y ^ (1 / 4 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hy_up.le (Real.rpow_nonneg hy_pos.le (1 / 4))
      rwa [← mul_assoc, ← Real.rpow_add hy_pos, add_neg_cancel, Real.rpow_zero, one_mul, mul_one]
        at hm
    calc G y ≤ 2 * y ^ (1 / 4 : ℝ) / y := (le_div_iff₀ hy_pos).mpr (by linarith)
      _ = 2 * (y ^ (1 / 4 : ℝ) * y ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one y, div_eq_mul_inv]; ring
      _ = 2 * y ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_add hy_pos]; norm_num
  have h_eval : ∫ y in Y₀..u, 2 * y ^ (-(3 / 4 : ℝ)) =
      8 * (u ^ (1 / 4 : ℝ) - Y₀ ^ (1 / 4 : ℝ)) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ)))]; norm_num; ring
  have h_Y₀_le : Y₀ ≤ Y₀ * u ^ (1 / 4 : ℝ) :=
    le_mul_of_one_le_right hY₀_pos.le (Real.one_le_rpow (hY₀_ge.trans hu) (by norm_num))
  linarith [h_split, h_head, h_mono, h_eval, Real.rpow_nonneg hY₀_pos.le (1 / 4 : ℝ), h_Y₀_le]

end PrivateTailHelpers

/-- Cosine tail-kernel limit: for $t > 0$ and $P(X \ge n) \sim \ell(n) / n$ with $\ell$ slowly
varying (not assumed Borel measurable),
$k \int_\Omega (1 - \cos(t X / c(k)))\,dP \to \frac{\pi}{2} t$ as $k \to \infty$. -/
theorem tendsto_natCast_mul_cos_sub_one_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {c : ℝ → ℝ}
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (X ω : ℝ)}) atTop (𝓝 1))
    (hX : Measurable X) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * ∫ ω, (1 - Real.cos ((t / c (k : ℝ)) * (X ω : ℝ))) ∂P)
      atTop (𝓝 (t * (Real.pi / 2))) := by
  let G : ℝ → ℝ := fun y ↦ P.real {ω | y < (X ω : ℝ)}
  have hG_anti : Antitone G := antitone_measureReal_lt (P := P) X
  obtain ⟨T₀, hT₀, K₁, _, hK₁_ck, hK₁_bd⟩ := eventually_potter_tail_bound hℓ htail hc_lim
  let S : ℕ → ℝ := fun k ↦
    (k : ℝ) * ∫ y in (0 : ℝ)..T₀, (t / c (k : ℝ)) * Real.sin ((t / c (k : ℝ)) * y) * G y
  have hS : Tendsto S atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_ge_atTop K₁ |>.mono fun k hk ↦ by
      simpa only [Real.norm_eq_abs] using abs_natCast_mul_integral_small_le (P := P) (X := X)
        Real.continuous_sin (fun _ ↦ Real.abs_sin_le_abs) (zero_le_one.trans hT₀) ht.le
        ((zero_lt_one.trans_le hT₀).trans_le (hK₁_ck k hk)) k)
    (by simpa only [mul_zero] using
      (tendsto_natCast_div_cauchyScale_sq hℓ htail hc_lim).const_mul (t ^ 2 * T₀ ^ 2))
  let B : ℝ → ℝ → ℝ := fun K x ↦ ∫ w in (0 : ℝ)..K,
    (if t * T₀ / c x ≤ w then Real.sin w * (x * G (w * c x / t)) else 0)
  refine tendsto_of_cauchy_kernel_approx hℓ htail hc_lim ht (B := B)
    (J_lim := fun K ↦ t * ∫ w in (0 : ℝ)..K, Real.sin w / w) hS ?_ ?_
    (tendsto_integral_sin_div_eq_pi_div_two.const_mul t)
  · intro K hK
    filter_upwards [eventually_ge_atTop K₁] with k hk
    have hck_T₀ := hK₁_ck k hk
    have hck_pos : 0 < c (k : ℝ) := (zero_lt_one.trans_le hT₀).trans_le hck_T₀
    have h_f_int : ∀ a b : ℝ, IntervalIntegrable
        (fun y ↦ (t / c (k : ℝ)) * Real.sin ((t / c (k : ℝ)) * y) * G y) volume a b := fun _ _ ↦
      (hG_anti.intervalIntegrable (μ := volume)).continuousOn_mul (by fun_prop)
    have hG_comp : Antitone (fun w ↦ (k : ℝ) * G (w * c (k : ℝ) / t)) := fun _ _ h ↦
      mul_le_mul_of_nonneg_left (hG_anti (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h hck_pos.le) ht.le)) (Nat.cast_nonneg k)
    have h_ite := integral_ite_ge_eq_integral_of_le (a := t * T₀ / c (k : ℝ)) (K := K)
      (by positivity) (by rw [div_le_iff₀ hck_pos]; nlinarith [hK, hck_T₀])
      ((hG_comp.intervalIntegrable (μ := volume)).continuousOn_mul Real.continuous_sin.continuousOn)
    have h_chg := integral_change_var_tail (P := P) (X := X) Real.sin (a := T₀)
      (b := K * c (k : ℝ) / t) ht hck_pos k
    rw [show t * (K * c (k : ℝ) / t) / c (k : ℝ) = K by field_simp [ht.ne', hck_pos.ne'] ] at h_chg
    have h_split : S k + B K (k : ℝ) = (k : ℝ) * ∫ y in (0 : ℝ)..(K * c (k : ℝ) / t),
        (t / c (k : ℝ)) * Real.sin ((t / c (k : ℝ)) * y) * G y := by
      dsimp only [S, B, G] at h_ite h_chg ⊢
      rw [h_ite, ← h_chg, ← mul_add,
        intervalIntegral.integral_add_adjacent_intervals (h_f_int 0 T₀) (h_f_int T₀ _)]
    rw [h_split, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), mul_comm 2 _]
    have h_fub := integral_sub_integral_tail_le (P := P) hX
      (f := fun x ↦ 1 - Real.cos ((t / c (k : ℝ)) * x))
      (f' := fun y ↦ (t / c (k : ℝ)) * Real.sin ((t / c (k : ℝ)) * y)) (by simp) (by fun_prop)
      (fun y ↦ (((hasDerivAt_id y).const_mul (t / c (k : ℝ))).cos.const_sub 1).congr_deriv
        (by simp only [id_eq, mul_one]; ring))
      (fun a b ↦ by
        rw [show (1 - Real.cos ((t / c (k : ℝ)) * a)) - (1 - Real.cos ((t / c (k : ℝ)) * b)) =
          Real.cos ((t / c (k : ℝ)) * b) - Real.cos ((t / c (k : ℝ)) * a) by ring]
        exact (abs_sub _ _).trans ((add_le_add (Real.abs_cos_le_one _)
          (Real.abs_cos_le_one _)).trans_eq one_add_one_eq_two))
      (div_nonneg (mul_nonneg (ht.trans hK).le hck_pos.le) ht.le)
    exact (mul_le_mul_of_nonneg_left h_fub (Nat.cast_nonneg k)).trans_eq (by ring)
  · intro K hK
    have h_dct := tendsto_integral_Ioc_kernel_mul_tail hℓ htail hc_lim ht (ht.trans hK)
      hT₀ hK₁_ck hK₁_bd Real.continuous_sin.measurable fun w hw ↦ by
        split_ifs
        · simpa [abs_of_pos hw.1] using (Real.abs_sin_le_abs (x := w))
        · exact Real.abs_sin_le_one w
    rw [show ∫ w in (0 : ℝ)..K, Real.sin w * (t / w) = t * ∫ w in (0 : ℝ)..K, Real.sin w / w by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring] at h_dct
    simpa only [B, G] using h_dct

/-- Sine centered tail-kernel limit: for $t > 0$ and $P(X \ge n) \sim \ell(n) / n$ with $\ell$
slowly varying (not assumed Borel measurable),
$k\bigl(\int_\Omega \sin(t X / c(k))\,dP - \frac{t}{c(k)} \int_0^{c(k)} P(X > y)\,dy\bigr)
\to -\gamma t - t \log t$ as $k \to \infty$. -/
theorem tendsto_natCast_mul_sin_sub_phi_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {c : ℝ → ℝ}
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (X ω : ℝ)}) atTop (𝓝 1))
    (hX : Measurable X) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * ((∫ ω, Real.sin ((t / c (k : ℝ)) * (X ω : ℝ)) ∂P) -
        (t / c (k : ℝ)) * ∫ y in (0 : ℝ)..(c (k : ℝ)), P.real {ω | y < (X ω : ℝ)}))
      atTop (𝓝 (-Real.eulerMascheroniConstant * t - t * Real.log t)) := by
  let G : ℝ → ℝ := fun y ↦ P.real {ω | y < (X ω : ℝ)}
  have hG_anti : Antitone G := antitone_measureReal_lt (P := P) X
  obtain ⟨T₀, hT₀, K₁, _, hK₁_ck, hK₁_bd⟩ := eventually_potter_tail_bound hℓ htail hc_lim
  let S : ℕ → ℝ := fun k ↦
    (k : ℝ) * ∫ y in (0 : ℝ)..T₀, (t / c (k : ℝ)) * (Real.cos ((t / c (k : ℝ)) * y) - 1) * G y
  have hS : Tendsto S atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_ge_atTop K₁ |>.mono fun k hk ↦ by
      simpa only [Real.norm_eq_abs] using abs_natCast_mul_integral_small_le (P := P) (X := X)
        (ψ := fun θ ↦ Real.cos θ - 1) (by fun_prop)
        (fun θ ↦ by simpa only [Real.cos_zero, sub_zero] using Real.abs_cos_sub_cos_le θ 0)
        (zero_le_one.trans hT₀) ht.le ((zero_lt_one.trans_le hT₀).trans_le (hK₁_ck k hk)) k)
    (by simpa only [mul_zero] using
      (tendsto_natCast_div_cauchyScale_sq hℓ htail hc_lim).const_mul (t ^ 2 * T₀ ^ 2))
  let κ : ℝ → ℝ := fun w ↦ if w ≤ t then Real.cos w - 1 else Real.cos w
  let B : ℝ → ℝ → ℝ := fun K x ↦
    ∫ w in (0 : ℝ)..K, if t * T₀ / c x ≤ w then κ w * (x * G (w * c x / t)) else 0
  let J_lim : ℝ → ℝ := fun K ↦
    t * ((∫ w in (0 : ℝ)..t, (Real.cos w - 1) / w) + ∫ w in t..K, Real.cos w / w)
  have h_J : Tendsto J_lim atTop (𝓝 (-Real.eulerMascheroniConstant * t - t * Real.log t)) := by
    simpa only [show t * (-Real.eulerMascheroniConstant - Real.log t) =
      -Real.eulerMascheroniConstant * t - t * Real.log t by ring] using
      (tendsto_integral_cos_sub_one_add_cos_div_of_pos ht).const_mul t
  refine tendsto_of_cauchy_kernel_approx hℓ htail hc_lim ht (B := B) (J_lim := J_lim)
    hS ?_ ?_ h_J
  · intro K hK
    filter_upwards [eventually_ge_atTop K₁] with k hk
    have hck_T₀ := hK₁_ck k hk
    have hck_pos : 0 < c (k : ℝ) := (zero_lt_one.trans_le hT₀).trans_le hck_T₀
    have ha_le_t : t * T₀ / c (k : ℝ) ≤ t := (div_le_iff₀ hck_pos).mpr (by nlinarith [hck_T₀])
    have h_f_int : ∀ a b : ℝ, IntervalIntegrable
        (fun y ↦ (t / c (k : ℝ)) * Real.cos ((t / c (k : ℝ)) * y) * G y) volume a b := fun _ _ ↦
      (hG_anti.intervalIntegrable (μ := volume)).continuousOn_mul (by fun_prop)
    have h_g_int : ∀ a b : ℝ, IntervalIntegrable (fun y ↦ (t / c (k : ℝ)) * G y) volume a b :=
      fun _ _ ↦ (hG_anti.intervalIntegrable (μ := volume)).const_mul _
    have h_diff_int : ∀ a b : ℝ, IntervalIntegrable
        (fun y ↦ (t / c (k : ℝ)) * (Real.cos ((t / c (k : ℝ)) * y) - 1) * G y) volume a b :=
      fun a b ↦ ((h_f_int a b).sub (h_g_int a b)).congr_ae (ae_of_all _ fun y ↦ by
        change (t / c (k : ℝ)) * Real.cos ((t / c (k : ℝ)) * y) * G y -
          (t / c (k : ℝ)) * G y = _; ring)
    have hG_comp : Antitone (fun w ↦ (k : ℝ) * G (w * c (k : ℝ) / t)) := fun _ _ h ↦
      mul_le_mul_of_nonneg_left (hG_anti (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h hck_pos.le) ht.le)) (Nat.cast_nonneg k)
    have hκ_a_t : ∀ᵐ w ∂(volume : Measure ℝ), w ∈ Ι (t * T₀ / c (k : ℝ)) t →
        κ w * ((k : ℝ) * G (w * c (k : ℝ) / t)) =
          (Real.cos w - 1) * ((k : ℝ) * G (w * c (k : ℝ) / t)) :=
      ae_of_all _ fun w hw ↦ by
        rw [uIoc_of_le ha_le_t] at hw; dsimp only [κ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hw.2 h]
    have hκ_t_K : ∀ᵐ w ∂(volume : Measure ℝ), w ∈ Ι t K →
        κ w * ((k : ℝ) * G (w * c (k : ℝ) / t)) =
          Real.cos w * ((k : ℝ) * G (w * c (k : ℝ) / t)) :=
      ae_of_all _ fun w hw ↦ by
        rw [uIoc_of_le hK.le] at hw; dsimp only [κ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw.1.not_ge]
    have h_int1 : IntervalIntegrable (fun w ↦ κ w * ((k : ℝ) * G (w * c (k : ℝ) / t))) volume
        (t * T₀ / c (k : ℝ)) t :=
      ((hG_comp.intervalIntegrable (μ := volume)).continuousOn_mul
        (by fun_prop : Continuous fun w : ℝ ↦ Real.cos w - 1).continuousOn).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (hκ_a_t.mono fun _ h hw ↦ (h hw).symm))
    have h_int2 : IntervalIntegrable (fun w ↦ κ w * ((k : ℝ) * G (w * c (k : ℝ) / t))) volume t K :=
      ((hG_comp.intervalIntegrable (μ := volume)).continuousOn_mul
        Real.continuous_cos.continuousOn).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (hκ_t_K.mono fun _ h hw ↦ (h hw).symm))
    have h_ite := integral_ite_ge_eq_integral_of_le (a := t * T₀ / c (k : ℝ)) (K := K)
      (by positivity) (ha_le_t.trans hK.le) (h_int1.trans h_int2)
    have h_chg1 := integral_change_var_tail (P := P) (X := X) (fun w ↦ Real.cos w - 1) (a := T₀)
      (b := c (k : ℝ)) ht hck_pos k
    have h_chg2 := integral_change_var_tail (P := P) (X := X) Real.cos (a := c (k : ℝ))
      (b := K * c (k : ℝ) / t) ht hck_pos k
    rw [show t * c (k : ℝ) / c (k : ℝ) = t by field_simp [hck_pos.ne'] ] at h_chg1 h_chg2
    rw [show t * (K * c (k : ℝ) / t) / c (k : ℝ) = K by field_simp [ht.ne', hck_pos.ne'] ] at h_chg2
    have h_sub_y : ∫ y in (0 : ℝ)..(c (k : ℝ)),
          (t / c (k : ℝ)) * (Real.cos ((t / c (k : ℝ)) * y) - 1) * G y =
        (∫ y in (0 : ℝ)..(c (k : ℝ)), (t / c (k : ℝ)) * Real.cos ((t / c (k : ℝ)) * y) * G y) -
          (t / c (k : ℝ)) * ∫ y in (0 : ℝ)..(c (k : ℝ)), G y := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (h_f_int 0 (c (k : ℝ))) (h_g_int 0 (c (k : ℝ)))]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have h_split_y : S k + B K (k : ℝ) = (k : ℝ) * ((∫ y in (0 : ℝ)..(K * c (k : ℝ) / t),
          (t / c (k : ℝ)) * Real.cos ((t / c (k : ℝ)) * y) * G y) -
        (t / c (k : ℝ)) * ∫ y in (0 : ℝ)..(c (k : ℝ)), G y) := by
      dsimp only [S, B, G] at h_ite h_chg1 h_chg2 ⊢
      rw [h_ite, ← intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2,
        intervalIntegral.integral_congr_ae hκ_a_t, intervalIntegral.integral_congr_ae hκ_t_K,
        ← h_chg1, ← h_chg2, ← add_assoc, ← mul_add,
        intervalIntegral.integral_add_adjacent_intervals (h_diff_int 0 T₀)
          (h_diff_int T₀ (c (k : ℝ))), h_sub_y,
        ← intervalIntegral.integral_add_adjacent_intervals (h_f_int 0 (c (k : ℝ)))
          (h_f_int (c (k : ℝ)) (K * c (k : ℝ) / t))]; ring
    rw [h_split_y, show (k : ℝ) * ((∫ ω, Real.sin ((t / c (k : ℝ)) * (X ω : ℝ)) ∂P) -
          (t / c (k : ℝ)) * ∫ y in (0 : ℝ)..(c (k : ℝ)), G y) -
        (k : ℝ) * ((∫ y in (0 : ℝ)..(K * c (k : ℝ) / t),
            (t / c (k : ℝ)) * Real.cos ((t / c (k : ℝ)) * y) * G y) -
          (t / c (k : ℝ)) * ∫ y in (0 : ℝ)..(c (k : ℝ)), G y) =
        (k : ℝ) * ((∫ ω, Real.sin ((t / c (k : ℝ)) * (X ω : ℝ)) ∂P) -
          ∫ y in (0 : ℝ)..(K * c (k : ℝ) / t),
            (t / c (k : ℝ)) * Real.cos ((t / c (k : ℝ)) * y) * G y) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    have h_fub := integral_sub_integral_tail_le (P := P) hX
      (f := fun x ↦ Real.sin ((t / c (k : ℝ)) * x))
      (f' := fun y ↦ (t / c (k : ℝ)) * Real.cos ((t / c (k : ℝ)) * y)) (by simp) (by fun_prop)
      (fun y ↦ (((hasDerivAt_id y).const_mul (t / c (k : ℝ))).sin).congr_deriv
        (by simp only [id_eq, mul_one]; ring))
      (fun a b ↦ (abs_sub _ _).trans
        ((add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)).trans_eq one_add_one_eq_two))
      (div_nonneg (mul_nonneg (ht.trans hK).le hck_pos.le) ht.le)
    exact (mul_le_mul_of_nonneg_left h_fub (Nat.cast_nonneg k)).trans_eq (by ring)
  · intro K hK
    have hκ_meas : Measurable κ :=
      (by fun_prop : Continuous fun w : ℝ ↦ Real.cos w - 1).measurable.ite
        (measurableSet_le measurable_id measurable_const) Real.continuous_cos.measurable
    have h_dct := tendsto_integral_Ioc_kernel_mul_tail hℓ htail hc_lim ht (ht.trans hK) hT₀
      hK₁_ck hK₁_bd hκ_meas fun w hw ↦ by
        dsimp only [κ]; split_ifs
        · simpa only [Real.cos_zero, sub_zero, abs_of_pos hw.1] using Real.abs_cos_sub_cos_le w 0
        · exact Real.abs_cos_le_one w
    have h0t : ∀ᵐ w ∂(volume : Measure ℝ), w ∈ Ι (0 : ℝ) t →
        κ w * (t / w) = t * ((Real.cos w - 1) / w) := ae_of_all _ fun w hw ↦ by
      rw [uIoc_of_le ht.le] at hw; dsimp only [κ]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hw.2 h]; ring
    have htK : ∀ᵐ w ∂(volume : Measure ℝ), w ∈ Ι t K → κ w * (t / w) = t * (Real.cos w / w) :=
      ae_of_all _ fun w hw ↦ by
        rw [uIoc_of_le hK.le] at hw; dsimp only [κ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw.1.not_ge]; ring
    have h_i1 : IntervalIntegrable (fun w ↦ κ w * (t / w)) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
      refine MeasureTheory.Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne)
        (C := t)) (hκ_meas.mul (measurable_const.div measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos ht, abs_of_pos hw.1]
      dsimp only [κ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hw.2 h]
      have hc := Real.abs_cos_sub_cos_le w 0
      rw [Real.cos_zero, sub_zero, abs_of_pos hw.1] at hc
      exact (mul_le_mul_of_nonneg_right hc (div_pos ht hw.1).le).trans_eq
        (mul_div_cancel₀ t hw.1.ne')
    have h_i2 : IntervalIntegrable (fun w ↦ κ w * (t / w)) volume t K :=
      ((Real.continuous_cos.continuousOn.div continuousOn_id fun w hw ↦ by
        rw [uIcc_of_le hK.le] at hw; exact (ht.trans_le hw.1).ne').const_mul t).intervalIntegrable
        |>.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (htK.mono fun _ h hw ↦ (h hw).symm))
    have h_eq : ∫ w in (0 : ℝ)..K, κ w * (t / w) = J_lim K := by
      rw [← intervalIntegral.integral_add_adjacent_intervals h_i1 h_i2,
        intervalIntegral.integral_congr_ae h0t, intervalIntegral.integral_congr_ae htK,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_add]
    rw [h_eq] at h_dct; simpa only [B, G] using h_dct

/-- Quadratic negligibility of the per-summand centering phase: for every $t \in \mathbb{R}$,
$k \bigl(\frac{t}{c(k)} \int_0^{c(k)} P(X > y)\,dy - \frac{\gamma t}{k}\bigr)^2 \to 0$ as
$k \to \infty$, without any measurability assumption on $\ell$. -/
theorem tendsto_natCast_mul_theta_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {c : ℝ → ℝ}
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (X ω : ℝ)}) atTop (𝓝 1)) (t : ℝ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * ((t / c (k : ℝ)) *
        (∫ y in (0 : ℝ)..(c (k : ℝ)), P.real {ω | y < (X ω : ℝ)}) -
        Real.eulerMascheroniConstant * t / (k : ℝ)) ^ 2)
      atTop (𝓝 0) := by
  have hc_top := tendsto_cauchyScale_atTop hℓ (ξ := fun _ ↦ X) htail hc_lim
  obtain ⟨C₁, hC₁, h_int_ev⟩ := eventually_integral_tailLt_le_rpow (P := P) hℓ htail
  let I : ℕ → ℝ := fun k ↦ ∫ y in (0 : ℝ)..(c (k : ℝ)), P.real {ω | y < (X ω : ℝ)}
  let δ : ℕ → ℝ := fun k ↦ (t / c (k : ℝ)) * I k - Real.eulerMascheroniConstant * t / (k : ℝ)
  let C₂ : ℝ := |t| * C₁ * (4 : ℝ) ^ (3 / 5 : ℝ) + |Real.eulerMascheroniConstant * t|
  have h_ev : ∀ᶠ k : ℕ in atTop,
      0 ≤ (k : ℝ) * δ k ^ 2 ∧ (k : ℝ) * δ k ^ 2 ≤ C₂ ^ 2 * (k : ℝ) ^ (-(1 / 5 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually (hc_top.eventually_gt_atTop 0),
      tendsto_natCast_atTop_atTop.eventually (hc_top.eventually h_int_ev),
      eventually_cauchyScale_rpow_le hℓ htail hc_lim] with k hk1 hck h_ibd h_ck_low
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have h_inn : 0 ≤ I k := intervalIntegral.integral_nonneg hck.le fun _ _ ↦ measureReal_nonneg
    have h_rbd : I k / c (k : ℝ) ≤ C₁ * (4 : ℝ) ^ (3 / 5 : ℝ) * (k : ℝ) ^ (-(3 / 5 : ℝ)) := by
      have hk4 : 0 < (k : ℝ) / 4 := by positivity
      have h1 : I k / c (k : ℝ) ≤ C₁ * c (k : ℝ) ^ (-(3 / 4 : ℝ)) :=
        (div_le_div_of_nonneg_right h_ibd hck.le).trans_eq <| by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (c (k : ℝ)), mul_assoc, ← Real.rpow_add hck]
          norm_num
      have h2 : c (k : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (4 : ℝ) ^ (3 / 5 : ℝ) * (k : ℝ) ^ (-(3 / 5 : ℝ)) :=
        (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hk4 _) h_ck_low (by norm_num)).trans_eq
          <| by
          rw [← Real.rpow_mul hk4.le, show (4 / 5 : ℝ) * -(3 / 4) = -(3 / 5) by norm_num,
            Real.div_rpow hk_pos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
            div_inv_eq_mul, mul_comm]
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 hC₁.le).trans_eq (by ring))
    have hδ : |δ k| ≤ C₂ * (k : ℝ) ^ (-(3 / 5 : ℝ)) := by
      have h1 : |(t / c (k : ℝ)) * I k| ≤
          |t| * (C₁ * (4 : ℝ) ^ (3 / 5 : ℝ) * (k : ℝ) ^ (-(3 / 5 : ℝ))) := by
        rw [show (t / c (k : ℝ)) * I k = t * (I k / c (k : ℝ)) by ring, abs_mul,
          abs_of_nonneg (div_nonneg h_inn hck.le)]
        exact mul_le_mul_of_nonneg_left h_rbd (abs_nonneg t)
      have h2 : |Real.eulerMascheroniConstant * t / (k : ℝ)| ≤
          |Real.eulerMascheroniConstant * t| * (k : ℝ) ^ (-(3 / 5 : ℝ)) := by
        rw [abs_div, abs_of_pos hk_pos, div_eq_mul_inv, ← Real.rpow_neg_one (k : ℝ)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by norm_num)) (abs_nonneg _)
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [C₂]; ring))
    refine ⟨mul_nonneg hk_pos.le (sq_nonneg _), ?_⟩
    calc (k : ℝ) * δ k ^ 2 = (k : ℝ) * |δ k| ^ 2 := by rw [sq_abs]
      _ ≤ (k : ℝ) * (C₂ * (k : ℝ) ^ (-(3 / 5 : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hδ 2) hk_pos.le
      _ = C₂ ^ 2 * ((k : ℝ) ^ (1 : ℝ) * ((k : ℝ) ^ (-(3 / 5 : ℝ)) * (k : ℝ) ^ (-(3 / 5 : ℝ)))) :=
          by rw [Real.rpow_one]; ring
      _ = C₂ ^ 2 * (k : ℝ) ^ (-(1 / 5 : ℝ)) := by
          rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; norm_num
  exact squeeze_zero' (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)
    (by simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
        tendsto_natCast_atTop_atTop).const_mul (C₂ ^ 2))

end TailKernel

/-! ### 2. Characteristic-Function and Distributional Convergence in the Cauchy Domain -/

section MainCLT

private lemma tendsto_pow_exp_of_tendsto_mul_sub_one {z : ℕ → ℂ} {w : ℂ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℂ) * (z n - 1)) atTop (𝓝 w)) :
    Tendsto (fun n : ℕ ↦ z n ^ n) atTop (𝓝 (Complex.exp w)) := by
  have hinv_mul : Tendsto (fun n : ℕ ↦ ((n : ℂ))⁻¹ * ((n : ℂ) * (z n - 1))) atTop (𝓝 (0 * w)) :=
    ((Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr (fun _ ↦ by simp) |>.mul h
  rw [zero_mul] at hinv_mul
  have hz_sub : Tendsto (fun n : ℕ ↦ z n - 1) atTop (𝓝 0) :=
    hinv_mul.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
      simp [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega) : (n : ℂ) ≠ 0)])
  have hz_norm : Tendsto (fun n : ℕ ↦ ‖z n - 1‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hz_sub.norm
  have hlog : Tendsto (fun n : ℕ ↦ (n : ℂ) * Complex.log (z n)) atTop (𝓝 w) := by
    have hdiff : Tendsto (fun n : ℕ ↦ (n : ℂ) * (Complex.log (z n) - (z n - 1))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [mul_zero] using h.norm.mul hz_norm))
      filter_upwards [hz_norm.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
      have hlog_bd :=
        Complex.norm_log_one_add_sub_self_le (z := z n - 1) (lt_trans hn (by norm_num))
      rw [show 1 + (z n - 1) = z n by ring] at hlog_bd
      have hinv2 : (1 - ‖z n - 1‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
      calc ‖(n : ℂ) * (Complex.log (z n) - (z n - 1))‖
          = ‖(n : ℂ)‖ * ‖Complex.log (z n) - (z n - 1)‖ := norm_mul _ _
        _ ≤ ‖(n : ℂ)‖ * (‖z n - 1‖ ^ 2 * (1 - ‖z n - 1‖)⁻¹ / 2) := by gcongr
        _ ≤ ‖(n : ℂ)‖ * (‖z n - 1‖ ^ 2 * 2 / 2) := by gcongr
        _ = ‖(n : ℂ) * (z n - 1)‖ * ‖z n - 1‖ := by rw [norm_mul]; ring
    simpa only [zero_add] using (hdiff.add h).congr fun n ↦ by ring
  refine (Complex.continuous_exp.tendsto w |>.comp hlog).congr' ?_
  filter_upwards [hz_norm.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
  have hzne : z n ≠ 0 := by intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hn; linarith
  change Complex.exp ((n : ℂ) * Complex.log (z n)) = z n ^ n
  rw [Complex.exp_natCast_mul, Complex.exp_log hzne]

private lemma charFun_map_natCast_re_im {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X) (u : ℝ) :
    (charFun (P.map (fun ω ↦ (X ω : ℝ))) u).re - 1 = -∫ ω, (1 - Real.cos (u * (X ω : ℝ))) ∂P ∧
    (charFun (P.map (fun ω ↦ (X ω : ℝ))) u).im = ∫ ω, Real.sin (u * (X ω : ℝ)) ∂P := by
  have hX_m : Measurable fun ω ↦ (X ω : ℝ) :=
    (measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp hX
  have h_int : Integrable (fun ω ↦ Complex.exp ((u * (X ω : ℝ) : ℝ) * Complex.I)) P :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have h_cf : charFun (P.map (fun ω ↦ (X ω : ℝ))) u =
      ∫ ω, Complex.exp ((u * (X ω : ℝ) : ℝ) * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hX_m.aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by push_cast; rfl)
  have h_cos : Integrable (fun ω ↦ Real.cos (u * (X ω : ℝ))) P :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  refine ⟨?_, ?_⟩
  · rw [h_cf, ← RCLike.re_to_complex, ← integral_re h_int,
      show ∫ ω, RCLike.re (Complex.exp ((u * (X ω : ℝ) : ℝ) * Complex.I)) ∂P =
        ∫ ω, Real.cos (u * (X ω : ℝ)) ∂P from integral_congr_ae (ae_of_all _ fun _ ↦ by
          simp [Complex.exp_mul_I, -Complex.ofReal_mul, Complex.cos_ofReal_re]),
      integral_sub (integrable_const (1 : ℝ)) h_cos, integral_const, probReal_univ,
      smul_eq_mul, mul_one]; ring
  · rw [h_cf, ← RCLike.im_to_complex, ← integral_im h_int]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      simp [Complex.exp_mul_I, -Complex.ofReal_mul, Complex.sin_ofReal_re])

private lemma tendsto_charFun_partialSum_cauchyDomain_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {c : ℝ → ℝ} (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k : ℕ ↦ charFun (P.map (fun ω ↦
        ((∑ i ∈ Finset.range k, (ξ i ω : ℝ)) -
          (k : ℝ) * (∫ y in (0 : ℝ)..(c (k : ℝ)), P.real {ω | y < (ξ 0 ω : ℝ)}) +
          Real.eulerMascheroniConstant * c (k : ℝ)) / c (k : ℝ))) t)
      atTop (𝓝 (charFun (spectrallyNegOneStableMeasure.map Neg.neg) t)) := by
  let G : ℝ → ℝ := fun y ↦ P.real {ω | y < (ξ 0 ω : ℝ)}
  let φ : ℝ → ℝ := fun x ↦ x * ∫ y in (0 : ℝ)..(c x), G y
  let a : ℕ → ℝ := fun k ↦ (φ (k : ℝ) - Real.eulerMascheroniConstant * c (k : ℝ)) / (k : ℝ)
  let θ : ℕ → ℝ := fun k ↦ (t / c (k : ℝ)) * a k
  let z : ℕ → ℂ := fun k ↦
    charFun (P.map (fun ω ↦ (ξ 0 ω : ℝ))) (t / c (k : ℝ)) * Complex.exp (-(θ k : ℂ) * Complex.I)
  have hc_top := tendsto_cauchyScale_atTop hℓ htail hc_lim
  have h_cast : ∀ i, Measurable fun ω ↦ (ξ i ω : ℝ) := fun i ↦
    (measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp (hmeas i)
  have hcf_eq : ∀ᶠ k : ℕ in atTop, charFun (P.map (fun ω ↦
      ((∑ i ∈ Finset.range k, (ξ i ω : ℝ)) - φ (k : ℝ) +
        Real.eulerMascheroniConstant * c (k : ℝ)) / c (k : ℝ))) t = z k ^ k := by
    filter_upwards [eventually_ge_atTop 1] with k hk1
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let Y : ℕ → Ω → ℝ := fun i ω ↦ ((ξ i ω : ℝ) - a k) / c (k : ℝ)
    have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ ((h_cast i).sub_const _).div_const _
    have hka : φ (k : ℝ) - Real.eulerMascheroniConstant * c (k : ℝ) = (k : ℝ) * a k := by
      dsimp only [a]; field_simp [hk0]
    have h_sum_eq : (fun ω ↦ ((∑ i ∈ Finset.range k, (ξ i ω : ℝ)) - φ (k : ℝ) +
        Real.eulerMascheroniConstant * c (k : ℝ)) / c (k : ℝ)) =
        fun ω ↦ ∑ i ∈ Finset.range k, Y i ω := by
      ext ω; simp only [Y]
      rw [show (∑ i ∈ Finset.range k, (ξ i ω : ℝ)) - φ (k : ℝ) +
          Real.eulerMascheroniConstant * c (k : ℝ) =
        (∑ i ∈ Finset.range k, (ξ i ω : ℝ)) - (k : ℝ) * a k by rw [← hka]; ring, ← Finset.sum_div]
      congr 1; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hY_indep : iIndepFun Y P := hindep.comp (fun _ n ↦ ((n : ℝ) - a k) / c (k : ℝ))
      fun _ ↦ measurable_of_countable _
    rw [h_sum_eq, congr_fun ((hY_indep.restrict (Finset.range k)).charFun_map_fun_finsetSum_eq_prod
      (fun i _ ↦ (hY_meas i).aemeasurable)) t]; simp only [Finset.prod_apply]
    have hY_id : ∀ i : ℕ, charFun (P.map (Y i)) t = z k := fun i ↦ by
      have hid_i : P.map (Y i) = P.map (Y 0) := ((hid i).comp
        (measurable_of_countable (f := fun n : ℕ ↦ ((n : ℝ) - a k) / c (k : ℝ)))).map_eq
      have h_aff : P.map (Y 0) =
          (P.map (fun ω ↦ (ξ 0 ω : ℝ))).map (fun x ↦ -(a k / c (k : ℝ)) + (c (k : ℝ))⁻¹ * x) := by
        rw [Measure.map_map (by fun_prop) (h_cast 0)]
        congr 1; ext ω; dsimp only [Y, Function.comp_apply]; ring
      rw [hid_i, h_aff, TauCeti.Probability.charFun_map_affine, mul_comm (Complex.exp _) _]
      dsimp only [z, θ]; congr 2
      · rw [mul_comm (c (k : ℝ))⁻¹ t, div_eq_mul_inv]
      · push_cast; ring
    simp only [hY_id, Finset.prod_const, Finset.card_range]
  have hθ_sq : Tendsto (fun k : ℕ ↦ (k : ℝ) * θ k ^ 2) atTop (𝓝 0) :=
    (tendsto_natCast_mul_theta_sq hℓ htail hc_lim t).congr'
      ((eventually_ge_atTop 1).and
        (tendsto_natCast_atTop_atTop.eventually (hc_top.eventually_gt_atTop 0)) |>.mono
        fun k ⟨hk1, hck⟩ ↦ by
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [θ, a, φ, G]
        rw [show t / c (k : ℝ) * (((k : ℝ) * (∫ y in (0 : ℝ)..c (k : ℝ),
              P.real {ω | y < ↑(ξ 0 ω)}) - Real.eulerMascheroniConstant * c (k : ℝ)) / (k : ℝ)) =
            (t / c (k : ℝ) * ∫ y in (0 : ℝ)..c (k : ℝ), P.real {ω | y < ↑(ξ 0 ω)}) -
              Real.eulerMascheroniConstant * t / (k : ℝ) by field_simp [hk0, hck.ne'] ])
  have hθ_zero : Tendsto θ atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * ((k : ℝ) * θ k ^ 2)) atTop (𝓝 (0 * 0)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hθ_sq
    rw [zero_mul] at hsq0
    have hsq : Tendsto (fun k : ℕ ↦ θ k ^ 2) atTop (𝓝 0) := hsq0.congr'
      (eventually_ge_atTop 1 |>.mono fun k hk1 ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul])
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      simpa only [Real.norm_eq_abs, Real.sqrt_zero] using
        ((Real.continuous_sqrt.tendsto 0).comp hsq).congr fun k ↦ Real.sqrt_sq_eq_abs (θ k)
  have h_re_lim := (tendsto_natCast_mul_cos_sub_one_of_pos hℓ htail hc_lim (hmeas 0) ht).neg
  have h_im_lim : Tendsto (fun k : ℕ ↦
      (k : ℝ) * (∫ ω, Real.sin ((t / c (k : ℝ)) * (ξ 0 ω : ℝ)) ∂P - θ k))
      atTop (𝓝 (-t * Real.log t)) := by
    have h0 := (tendsto_natCast_mul_sin_sub_phi_of_pos hℓ htail hc_lim
      (hmeas 0) ht).add_const (Real.eulerMascheroniConstant * t)
    rw [show -Real.eulerMascheroniConstant * t - t * Real.log t + Real.eulerMascheroniConstant * t =
        -t * Real.log t by ring] at h0
    refine h0.congr' (eventually_ge_atTop 1 |>.and
      (tendsto_natCast_atTop_atTop.eventually (hc_top.eventually_gt_atTop 0)) |>.mono
      fun k ⟨hk1, hck⟩ ↦ ?_)
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [θ, a, φ, G]; field_simp [hk0, hck.ne']; ring
  have h_w_lim : Tendsto (fun k : ℕ ↦
      (k : ℂ) * (charFun (P.map (fun ω ↦ (ξ 0 ω : ℝ))) (t / c (k : ℝ)) - 1 - (θ k : ℂ) * Complex.I))
      atTop (𝓝 ((-(t * (Real.pi / 2)) : ℝ) + ((-t * Real.log t : ℝ) : ℂ) * Complex.I)) := by
    refine (((Complex.continuous_ofReal.tendsto _).comp h_re_lim).add
      (((Complex.continuous_ofReal.tendsto _).comp h_im_lim).mul_const Complex.I)).congr'
      (Eventually.of_forall fun k ↦ ?_)
    obtain ⟨h_re_eq, h_im_eq⟩ := charFun_map_natCast_re_im (P := P) (hmeas 0) (t / c (k : ℝ))
    apply Complex.ext
    · simp only [Function.comp_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.natCast_re,
        Complex.sub_re, Complex.one_re, Complex.natCast_im, zero_mul]; rw [h_re_eq]; ring
    · simp only [Function.comp_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero,
        Complex.natCast_im, Complex.sub_im, Complex.one_im, Complex.natCast_re, sub_zero]
      rw [h_im_eq, zero_add]
  have h_quad : Tendsto (fun k : ℕ ↦ (k : ℂ) * (Complex.exp (-(θ k : ℂ) * Complex.I) - 1 +
      (θ k : ℂ) * Complex.I * Complex.exp (-(θ k : ℂ) * Complex.I))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hθ_sq)
    filter_upwards [hθ_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with k hk
    have hk_bd : ‖(θ k : ℂ) * Complex.I‖ ≤ 1 := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        Real.dist_eq, sub_zero] using hk.le
    have h_fac : Complex.exp (-(θ k : ℂ) * Complex.I) - 1 +
        (θ k : ℂ) * Complex.I * Complex.exp (-(θ k : ℂ) * Complex.I) =
        -(Complex.exp (-(θ k : ℂ) * Complex.I) *
          (Complex.exp ((θ k : ℂ) * Complex.I) - 1 - (θ k : ℂ) * Complex.I)) := by
      rw [mul_sub, mul_sub, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
      ring
    rw [norm_mul, Complex.norm_natCast, h_fac, norm_neg, norm_mul,
      show -(θ k : ℂ) * Complex.I = ((-θ k : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le hk_bd)
      (Nat.cast_nonneg k)).trans_eq <| by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, sq_abs]
  have h_exp_theta : Tendsto (fun k : ℕ ↦ Complex.exp (-(θ k : ℂ) * Complex.I)) atTop (𝓝 1) := by
    simpa only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, Function.comp_def] using
      ((by fun_prop : Continuous fun r : ℝ ↦ Complex.exp (-(r : ℂ) * Complex.I)).tendsto 0).comp
        hθ_zero
  have h_z_lim : Tendsto (fun k : ℕ ↦ (k : ℂ) * (z k - 1)) atTop
      (𝓝 ((-(t * (Real.pi / 2)) : ℝ) + ((-t * Real.log t : ℝ) : ℂ) * Complex.I)) := by
    have h_comb := (h_exp_theta.mul h_w_lim).add h_quad
    rw [one_mul, add_zero] at h_comb; exact h_comb.congr fun k ↦ by dsimp only [z]; ring
  have h_pow := tendsto_pow_exp_of_tendsto_mul_sub_one h_z_lim
  rw [charFun_spectrallyNegOneStableMeasure_map_neg, abs_of_pos ht]
  rw [show ((-(t * (Real.pi / 2)) : ℝ) : ℂ) + ((-t * Real.log t : ℝ) : ℂ) * Complex.I =
      -Complex.I * t * Real.log t - (Real.pi / 2 : ℝ) * t by push_cast; ring] at h_pow
  exact h_pow.congr' (hcf_eq.mono fun _ hk ↦ by dsimp only [φ, G] at hk; exact hk.symm)

/-- Characteristic-function convergence for normalized partial sums of $\mathbb{N}$-valued i.i.d.
increments in the asymmetric Cauchy domain of attraction to the reflected spectrally negative
$1$-stable law, without any measurability hypothesis on $\ell$. -/
theorem tendsto_charFun_partialSum_cauchyDomain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {c : ℝ → ℝ}
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1)) (t : ℝ) :
    Tendsto (fun k : ℕ ↦ charFun (P.map (fun ω ↦
        ((∑ i ∈ Finset.range k, (ξ i ω : ℝ)) -
          (k : ℝ) * (∫ y in (0 : ℝ)..(c (k : ℝ)), P.real {ω | y < (ξ 0 ω : ℝ)}) +
          Real.eulerMascheroniConstant * c (k : ℝ)) / c (k : ℝ))) t)
      atTop (𝓝 (charFun (spectrallyNegOneStableMeasure.map Neg.neg) t)) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h_conj := (Complex.continuous_conj.tendsto _).comp
      (tendsto_charFun_partialSum_cauchyDomain_of_pos hmeas hindep hid hℓ htail hc_lim
        (neg_pos.mpr ht))
    rw [← charFun_neg (t := -t), neg_neg] at h_conj
    exact h_conj.congr fun k ↦ by
      dsimp only [Function.comp_def]; rw [← charFun_neg (t := -t), neg_neg]
  · have _ : IsProbabilityMeasure (spectrallyNegOneStableMeasure.map Neg.neg) :=
      (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
    have hm : ∀ i, Measurable fun ω ↦ (ξ i ω : ℝ) := fun i ↦
      (measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp (hmeas i)
    refine tendsto_nhds_of_eventually_eq (Eventually.of_forall fun k ↦ ?_)
    have _ : IsProbabilityMeasure (P.map fun ω ↦
        ((∑ i ∈ Finset.range k, (ξ i ω : ℝ)) -
          (k : ℝ) * (∫ y in (0 : ℝ)..(c (k : ℝ)), P.real {ω | y < (ξ 0 ω : ℝ)}) +
          Real.eulerMascheroniConstant * c (k : ℝ)) / c (k : ℝ)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable _).aemeasurable).mpr
        inferInstance
    simp
  · exact tendsto_charFun_partialSum_cauchyDomain_of_pos hmeas hindep hid hℓ htail hc_lim ht

/-- **Generalized Central Limit Theorem (Cauchy domain, shifted)**: for $\mathbb{N}$-valued
i.i.d. increments with regularly varying tail $P(\xi \ge n) \sim \ell(n) / n$ (without requiring
$\ell$ to be Borel measurable), the centered and normalized partial sums
$\bigl(\sum_{i < k} \xi_i - \varphi(k) + \gamma c(k)\bigr) / c(k)$ converge in distribution to
$-X$, where $X$ has the canonical spectrally negative $1$-stable law
`spectrallyNegOneStableMeasure`. -/
theorem tendstoInDistribution_partialSum_cauchyDomain {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {c : ℝ → ℝ}
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1)) :
    TendstoInDistribution (fun (k : ℕ) (ω : Ω) ↦
        ((∑ i ∈ Finset.range k, (ξ i ω : ℝ)) -
          (k : ℝ) * (∫ y in (0 : ℝ)..(c (k : ℝ)), P.real {ω | y < (ξ 0 ω : ℝ)}) +
          Real.eulerMascheroniConstant * c (k : ℝ)) / c (k : ℝ))
      atTop (fun x : ℝ ↦ -x) (fun _ ↦ P) spectrallyNegOneStableMeasure := by
  have hm : ∀ i, Measurable fun ω ↦ (ξ i ω : ℝ) := fun i ↦
    (measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp (hmeas i)
  exact TendstoInDistribution.of_tendsto_charFun (fun _ ↦ (by fun_prop : Measurable _).aemeasurable)
    measurable_neg.aemeasurable
    (tendsto_charFun_partialSum_cauchyDomain hmeas hindep hid hℓ htail hc_lim)

/-- **Generalized Central Limit Theorem (Cauchy domain, unshifted)**: without the
$+\gamma c(k)$ Euler–Mascheroni adjustment, the normalized partial sums
$\bigl(\sum_{i < k} \xi_i - \varphi(k)\bigr) / c(k)$ converge in distribution to
$-(X + \gamma)$, where $X$ has law `spectrallyNegOneStableMeasure`. -/
theorem tendstoInDistribution_partialSum_cauchyDomain_unshifted {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ}
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {c : ℝ → ℝ}
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1)) :
    TendstoInDistribution (fun (k : ℕ) (ω : Ω) ↦
        ((∑ i ∈ Finset.range k, (ξ i ω : ℝ)) -
          (k : ℝ) * (∫ y in (0 : ℝ)..(c (k : ℝ)), P.real {ω | y < (ξ 0 ω : ℝ)})) / c (k : ℝ))
      atTop (fun x : ℝ ↦ -(x + Real.eulerMascheroniConstant))
      (fun _ ↦ P) spectrallyNegOneStableMeasure := by
  have hm : ∀ i, Measurable fun ω ↦ (ξ i ω : ℝ) := fun i ↦
    (measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp (hmeas i)
  have hc_top := tendsto_cauchyScale_atTop hℓ htail hc_lim
  refine TendstoInDistribution.of_tendsto_charFun
    (fun _ ↦ (by fun_prop : Measurable _).aemeasurable) (by fun_prop) fun t ↦ ?_
  have h_shift := (tendsto_charFun_partialSum_cauchyDomain hmeas hindep hid hℓ htail
    hc_lim t).mul_const (Complex.exp (((-Real.eulerMascheroniConstant : ℝ) : ℂ) * t * Complex.I))
  have h_comp : spectrallyNegOneStableMeasure.map (fun x : ℝ ↦
      -(x + Real.eulerMascheroniConstant)) =
      (spectrallyNegOneStableMeasure.map Neg.neg).map
        (fun y : ℝ ↦ -Real.eulerMascheroniConstant + 1 * y) := by
    rw [Measure.map_map (by fun_prop) measurable_neg]; congr 1; ext x; dsimp; ring
  rw [h_comp, TauCeti.Probability.charFun_map_affine, one_mul, mul_comm]
  refine h_shift.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hc_top.eventually_gt_atTop 0)] with k hck
  have h_map_aff : (P.map fun ω ↦
      ((∑ i ∈ Finset.range k, (ξ i ω : ℝ)) - (k : ℝ) * (∫ y in (0 : ℝ)..(c (k : ℝ)),
          P.real {ω | y < (ξ 0 ω : ℝ)})) / c (k : ℝ)) =
      (P.map fun ω ↦ ((∑ i ∈ Finset.range k, (ξ i ω : ℝ)) -
          (k : ℝ) * (∫ y in (0 : ℝ)..(c (k : ℝ)), P.real {ω | y < (ξ 0 ω : ℝ)}) +
          Real.eulerMascheroniConstant * c (k : ℝ)) / c (k : ℝ)).map
        (fun y : ℝ ↦ -Real.eulerMascheroniConstant + 1 * y) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; ext ω
    dsimp only [Function.comp_apply]; rw [one_mul, add_div, mul_div_cancel_right₀ _ hck.ne']; ring
  rw [h_map_aff, TauCeti.Probability.charFun_map_affine, one_mul, mul_comm]

end MainCLT

/-! ### 3. Concrete Inverse-Quadratic Cauchy-Tail PMF and i.i.d. Limit Witnesses -/

section Witnesses

private lemma hasSum_telescoping_inv_mul_succ {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦ if n ≤ k then 1 / ((k : ℝ) * ((k : ℝ) + 1)) else 0) (1 / (n : ℝ)) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by split_ifs <;> positivity) _).mpr ?_
  have h_lim : Tendsto (fun N : ℕ ↦ 1 / (n : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (1 / (n : ℝ))) := by
    simpa only [Function.comp_apply, sub_zero, one_div] using
      (tendsto_const_nhds (x := (n : ℝ)⁻¹)).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine h_lim.congr' (eventually_ge_atTop n |>.mono fun N hN ↦ ?_)
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  dsimp only; rw [Finset.sum_range_add]
  have h_init : ∑ k ∈ Finset.range n,
      (if n ≤ k then 1 / ((k : ℝ) * ((k : ℝ) + 1)) else 0) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun hnk ↦
      absurd hnk (Finset.mem_range.mp hk).not_ge
  have h_congr : ∀ i ∈ Finset.range M,
      (if n ≤ n + i then 1 / (((n + i : ℕ) : ℝ) * (((n + i : ℕ) : ℝ) + 1)) else 0) =
        (1 / ((n + i : ℕ) : ℝ)) - (1 / ((n + (i + 1) : ℕ) : ℝ)) := fun i _ ↦ by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_right n i) h]
    have hni : ((n + i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show ((n + (i + 1) : ℕ) : ℝ) = ((n + i : ℕ) : ℝ) + 1 by push_cast; ring]
    field_simp [hni]; ring
  rw [h_init, zero_add, Finset.sum_congr rfl h_congr,
    Finset.sum_range_sub' (fun i ↦ 1 / ((n + i : ℕ) : ℝ)) M, Nat.add_zero]

private lemma hasSum_cauchyTail_ennreal {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦
        if n ≤ k then ((((k : ℝ≥0) * ((k : ℝ≥0) + 1))⁻¹ : ℝ≥0) : ℝ≥0∞) else 0)
      (Real.toNNReal (1 / (n : ℝ)) : ℝ≥0∞) := by
  let g : ℕ → ℝ≥0 := fun k ↦ if n ≤ k then ((k : ℝ≥0) * ((k : ℝ≥0) + 1))⁻¹ else 0
  have hg_real : HasSum (fun k : ℕ ↦ (g k : ℝ)) (Real.toNNReal (1 / (n : ℝ)) : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]
    exact (hasSum_telescoping_inv_mul_succ hn).congr_fun fun k ↦ by
      dsimp only [g]; by_cases hnk : n ≤ k <;> simp [hnk, one_div]
  exact (ENNReal.hasSum_coe.mpr (NNReal.hasSum_coe.mp hg_real)).congr_fun fun k ↦ by
    dsimp only [g]; split_ifs <;> simp

/-- Canonical discrete Cauchy-tail probability mass function on $\mathbb{N}$, assigning mass $0$
to $0$ and $\frac{1}{k(k+1)}$ to each integer $k \ge 1$. -/
noncomputable def cauchyTailPMF : PMF ℕ :=
  ⟨fun k ↦ if k = 0 then 0 else ((((k : ℝ≥0) * ((k : ℝ≥0) + 1))⁻¹ : ℝ≥0) : ℝ≥0∞), by
    have h1 := hasSum_cauchyTail_ennreal (le_refl 1)
    rw [show (Real.toNNReal (1 / ((1 : ℕ) : ℝ)) : ℝ≥0∞) = 1 by simp] at h1
    exact h1.congr_fun fun k ↦ by by_cases hk : k = 0 <;> simp [hk]⟩

/-- Evaluation of `ProbabilityTheory.cauchyTailPMF` at $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem cauchyTailPMF_apply (k : ℕ) :
    cauchyTailPMF k =
      if k = 0 then 0 else ((((k : ℝ≥0) * ((k : ℝ≥0) + 1))⁻¹ : ℝ≥0) : ℝ≥0∞) := by rfl

/-- `ProbabilityTheory.cauchyTailPMF` puts zero mass at $0$. -/
theorem cauchyTailPMF_apply_zero : cauchyTailPMF 0 = 0 := by simp

/-- Exact inverse-linear tail identity for `ProbabilityTheory.cauchyTailPMF`:
$P(\xi \ge n) = 1 / n$ for every integer $n \ge 1$. -/
theorem cauchyTailPMF_toMeasure_real_Ici {n : ℕ} (hn : 1 ≤ n) :
    cauchyTailPMF.toMeasure.real {k : ℕ | n ≤ k} = 1 / (n : ℝ) := by
  change (cauchyTailPMF.toMeasure (Set.Ici n)).toReal = 1 / (n : ℝ)
  rw [cauchyTailPMF.toMeasure_apply measurableSet_Ici]
  have h_ind : (Set.Ici n).indicator (⇑cauchyTailPMF) =
      fun k : ℕ ↦ if n ≤ k then ((((k : ℝ≥0) * ((k : ℝ≥0) + 1))⁻¹ : ℝ≥0) : ℝ≥0∞) else 0 := by
    ext k; by_cases hnk : n ≤ k
    · simp [hnk, show k ≠ 0 by omega]
    · simp [hnk]
  rw [h_ind, (hasSum_cauchyTail_ennreal hn).tsum_eq, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (by positivity)]

/-- Canonical product probability measure on $\mathbb{N}^{\mathbb{N}}$ making the coordinate
projections independent copies of `ProbabilityTheory.cauchyTailPMF`. -/
noncomputable def cauchyTailIIDMeasure : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ ↦ cauchyTailPMF.toMeasure)

/-- Definitional expansion of `ProbabilityTheory.cauchyTailIIDMeasure`. -/
theorem cauchyTailIIDMeasure_def :
    cauchyTailIIDMeasure = Measure.infinitePi (fun _ : ℕ ↦ cauchyTailPMF.toMeasure) := by rfl

/-- `ProbabilityTheory.cauchyTailIIDMeasure` is a Borel probability measure on
$\mathbb{N}^{\mathbb{N}}$. -/
theorem isProbabilityMeasure_cauchyTailIIDMeasure :
    IsProbabilityMeasure cauchyTailIIDMeasure := by
  rw [cauchyTailIIDMeasure_def]; infer_instance

/-- Typeclass instance witnessing that `cauchyTailIIDMeasure` is a probability measure. -/
noncomputable instance instIsProbabilityMeasureCauchyTailIIDMeasure :
    IsProbabilityMeasure cauchyTailIIDMeasure :=
  isProbabilityMeasure_cauchyTailIIDMeasure

private lemma cauchyTailIID_map_eval (i : ℕ) :
    cauchyTailIIDMeasure.map (fun ω : ℕ → ℕ ↦ ω i) = cauchyTailPMF.toMeasure := by
  rw [cauchyTailIIDMeasure_def, Measure.infinitePi_map_eval]

private lemma cauchyTailIID_real_ge_nat {n : ℕ} (hn : 1 ≤ n) :
    cauchyTailIIDMeasure.real {ω : ℕ → ℕ | n ≤ ω 0} = 1 / (n : ℝ) := by
  have hpre : {ω : ℕ → ℕ | n ≤ ω 0} = (fun ω : ℕ → ℕ ↦ ω 0) ⁻¹' Set.Ici n := rfl
  rw [hpre, ← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Ici,
    cauchyTailIID_map_eval 0]
  exact cauchyTailPMF_toMeasure_real_Ici hn

private lemma cauchyTailIID_tail_equiv :
    (fun n : ℕ ↦ cauchyTailIIDMeasure.real {ω : ℕ → ℕ | n ≤ ω 0}) ~[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
  Asymptotics.IsEquivalent.refl.congr_left
    (eventually_ge_atTop 1 |>.mono fun _ hn ↦ (cauchyTailIID_real_ge_nat hn).symm)

private lemma cauchyTailIID_scale_tendsto_one :
    Tendsto (fun x : ℝ ↦ x * cauchyTailIIDMeasure.real {ω : ℕ → ℕ | x ≤ (ω 0 : ℝ)})
      atTop (𝓝 1) := by
  have h_ev : ∀ x : ℝ, 1 ≤ x →
      cauchyTailIIDMeasure.real {ω : ℕ → ℕ | x ≤ (ω 0 : ℝ)} = 1 / (⌈x⌉₊ : ℝ) := fun x hx ↦ by
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hpre : {ω : ℕ → ℕ | x ≤ (ω 0 : ℝ)} = (fun ω : ℕ → ℕ ↦ ω 0) ⁻¹' {k : ℕ | ⌈x⌉₊ ≤ k} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Nat.ceil_le]
    rw [hpre, ← map_measureReal_apply (measurable_pi_apply 0) (measurableSet_Ici (a := ⌈x⌉₊)),
      cauchyTailIID_map_eval 0]
    exact cauchyTailPMF_toMeasure_real_Ici (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx0).ne')
  have h_low : Tendsto (fun x : ℝ ↦ x / (x + 1)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ ↦ (1 + x⁻¹)⁻¹) atTop (𝓝 1) := by
      simpa using
        ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero).inv₀ (by norm_num)
    exact h0.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ by field_simp [hx.ne'])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low (tendsto_const_nhds (x := (1 : ℝ)))
    (eventually_ge_atTop (1 : ℝ) |>.mono fun x hx ↦ ?_)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun x hx ↦ ?_)
  · have hx0 : 0 < x := zero_lt_one.trans_le hx
    rw [h_ev x hx, mul_one_div]
    exact div_le_div_of_nonneg_left hx0.le (by positivity) (Nat.ceil_lt_add_one hx0.le).le
  · have hx0 : 0 < x := zero_lt_one.trans_le hx
    rw [h_ev x hx, mul_one_div]
    exact (div_le_one (hx0.trans_le (Nat.le_ceil x))).mpr (Nat.le_ceil x)

/-- Divergence of the truncated mean $\int_0^u P(\xi > y)\,dy \to +\infty$ as $u \to +\infty$ for
`ProbabilityTheory.cauchyTailPMF`, witnessing that `cauchyTailPMF` has infinite expectation so
finite-mean centering is inapplicable. -/
theorem tendsto_truncatedMean_cauchyTailPMF_atTop :
    Tendsto (fun u : ℝ ↦ ∫ y in (0 : ℝ)..u, cauchyTailPMF.toMeasure.real {k : ℕ | y < (k : ℝ)})
      atTop atTop := by
  have h_phi := tendsto_cauchyScale_div_phi (P := cauchyTailIIDMeasure)
    (ξ := fun i ω ↦ ω i) (ℓ := fun _ ↦ 1) (c := fun x ↦ x)
    (Asymptotics.isSlowlyVarying_const zero_lt_one) cauchyTailIID_tail_equiv
    cauchyTailIID_scale_tendsto_one
  have h_eq : ∀ u : ℝ, ∫ y in (0 : ℝ)..u, cauchyTailIIDMeasure.real {ω : ℕ → ℕ | y < (ω 0 : ℝ)} =
      ∫ y in (0 : ℝ)..u, cauchyTailPMF.toMeasure.real {k : ℕ | y < (k : ℝ)} := fun u ↦
    intervalIntegral.integral_congr fun y _ ↦ by
      have hp : {ω : ℕ → ℕ | y < (ω 0 : ℝ)} = (fun ω : ℕ → ℕ ↦ ω 0) ⁻¹' {k : ℕ | y < (k : ℝ)} := rfl
      rw [hp, ← map_measureReal_apply (measurable_pi_apply 0)
        (measurableSet_lt measurable_const (measurable_of_countable _)), cauchyTailIID_map_eval 0]
  have h_anti : Antitone (fun y : ℝ ↦ cauchyTailPMF.toMeasure.real {k : ℕ | y < (k : ℝ)}) :=
    fun _ _ hab ↦ measureReal_mono fun _ h ↦ lt_of_le_of_lt hab h
  have h_pos : ∀ᶠ u : ℝ in atTop,
      0 < ∫ y in (0 : ℝ)..u, cauchyTailPMF.toMeasure.real {k : ℕ | y < (k : ℝ)} := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have h_sub : ∫ y in (0 : ℝ)..(1 : ℝ), cauchyTailPMF.toMeasure.real {k : ℕ | y < (k : ℝ)} ≤
        ∫ y in (0 : ℝ)..u, cauchyTailPMF.toMeasure.real {k : ℕ | y < (k : ℝ)} := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (h_anti.intervalIntegrable (μ := volume) (a := 0) (b := 1))
        (h_anti.intervalIntegrable (μ := volume) (a := 1) (b := u))]
      linarith [intervalIntegral.integral_nonneg (μ := volume) hu fun y _ ↦
        (measureReal_nonneg : 0 ≤ cauchyTailPMF.toMeasure.real {k : ℕ | y < (k : ℝ)})]
    have h_ge1 : (1 / 2 : ℝ) ≤
        ∫ y in (0 : ℝ)..(1 : ℝ), cauchyTailPMF.toMeasure.real {k : ℕ | y < (k : ℝ)} := by
      simpa using intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_const (c := (1 / 2 : ℝ)))
        (h_anti.intervalIntegrable (μ := volume)) fun y hy ↦
        calc (1 / 2 : ℝ) = cauchyTailPMF.toMeasure.real {k : ℕ | 2 ≤ k} := by
              rw [cauchyTailPMF_toMeasure_real_Ici (by norm_num : 1 ≤ 2)]; norm_num
          _ ≤ cauchyTailPMF.toMeasure.real {k : ℕ | y < (k : ℝ)} :=
              measureReal_mono fun k (hk : 2 ≤ k) ↦
                lt_of_le_of_lt hy.2 (by exact_mod_cast (by omega : 1 < k))
    linarith
  have h_inv_zero : Tendsto
      (fun u : ℝ ↦ (∫ y in (0 : ℝ)..u, cauchyTailPMF.toMeasure.real {k : ℕ | y < (k : ℝ)})⁻¹)
      atTop (𝓝 0) :=
    h_phi.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun u hu ↦ by
      dsimp only; rw [h_eq u]; field_simp [hu.ne'])
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨h_inv_zero, h_pos.mono fun _ hu ↦ inv_pos.mpr hu⟩) |>.congr fun _ ↦ inv_inv _

private lemma cauchyTailIID_iIndepFun :
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℕ) ↦ ω i) cauchyTailIIDMeasure := by
  rw [cauchyTailIIDMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ ω ↦ ω) (fun _ ↦ measurable_id)

private lemma cauchyTailIID_identDistrib (i : ℕ) :
    IdentDistrib (fun ω : ℕ → ℕ ↦ ω i) (fun ω : ℕ → ℕ ↦ ω 0)
      cauchyTailIIDMeasure cauchyTailIIDMeasure :=
  ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
    rw [cauchyTailIID_map_eval, cauchyTailIID_map_eval]⟩

/-- Concrete shifted Cauchy-domain CLT witness: under `cauchyTailIIDMeasure`, the normalized
coordinate partial sums with scale $c(k) = k$ converge in distribution to $-X$, where $X$ has law
`spectrallyNegOneStableMeasure`. -/
theorem tendstoInDistribution_cauchyTailIID_partialSum :
    TendstoInDistribution (fun (k : ℕ) (ω : ℕ → ℕ) ↦
        ((∑ i ∈ Finset.range k, (ω i : ℝ)) -
          (k : ℝ) * (∫ y in (0 : ℝ)..(k : ℝ),
            cauchyTailIIDMeasure.real {ω | y < (ω 0 : ℝ)}) +
          Real.eulerMascheroniConstant * (k : ℝ)) / (k : ℝ))
      atTop (fun x : ℝ ↦ -x) (fun _ ↦ cauchyTailIIDMeasure) spectrallyNegOneStableMeasure :=
  tendstoInDistribution_partialSum_cauchyDomain (ℓ := fun _ ↦ 1) (c := fun x ↦ x)
    (fun i ↦ measurable_pi_apply i) cauchyTailIID_iIndepFun cauchyTailIID_identDistrib
    (Asymptotics.isSlowlyVarying_const zero_lt_one) cauchyTailIID_tail_equiv
    cauchyTailIID_scale_tendsto_one

/-- Concrete unshifted Cauchy-domain CLT witness: under `cauchyTailIIDMeasure`, the unshifted
normalized coordinate partial sums with scale $c(k) = k$ converge in distribution to
$-(X + \gamma)$, where $X$ has law `spectrallyNegOneStableMeasure`. -/
theorem tendstoInDistribution_cauchyTailIID_partialSum_unshifted :
    TendstoInDistribution (fun (k : ℕ) (ω : ℕ → ℕ) ↦
        ((∑ i ∈ Finset.range k, (ω i : ℝ)) -
          (k : ℝ) * (∫ y in (0 : ℝ)..(k : ℝ),
            cauchyTailIIDMeasure.real {ω | y < (ω 0 : ℝ)})) / (k : ℝ))
      atTop (fun x : ℝ ↦ -(x + Real.eulerMascheroniConstant))
      (fun _ ↦ cauchyTailIIDMeasure) spectrallyNegOneStableMeasure :=
  tendstoInDistribution_partialSum_cauchyDomain_unshifted (ℓ := fun _ ↦ 1) (c := fun x ↦ x)
    (fun i ↦ measurable_pi_apply i) cauchyTailIID_iIndepFun cauchyTailIID_identDistrib
    (Asymptotics.isSlowlyVarying_const zero_lt_one) cauchyTailIID_tail_equiv
    cauchyTailIID_scale_tendsto_one

end Witnesses

end ProbabilityTheory
