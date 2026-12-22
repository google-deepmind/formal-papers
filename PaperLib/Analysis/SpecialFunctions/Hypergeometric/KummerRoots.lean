module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSmoothness
public import Mathlib.Data.Set.Card

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.LocalExtr.Rolle
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Positive Spatial Zeros and Sturm–Liouville Theory of Kummer's Function

This module establishes the Sturm–Liouville oscillation theory, parameter Wronskian, exact positive
spatial root count `⌈-a⌉₊`, ordered root branches `Real.kummerPosRoot`, and strict middle-parameter
monotonicity of the first positive root for Kummer's confluent hypergeometric function
`Real.kummerM a b z` (`0 < b`), proved under standard Lean axioms:

1. **Sturm–Liouville form, Green's identity, and parameter Wronskian**:
   self-adjoint identity `(z^b e^{-z} M'(z))' = a z^{b - 1} e^{-z} M(z)`, Green's identity on
   `[z₁, z₂]` and `[0, z₀]`, positivity of the weighted `L²` norm, the parameter Wronskian at any
   positive root `M(a₀, b, z₀) = 0`, and simplicity of both positive spatial roots and real
   first-parameter roots.
2. **Exact positive spatial root count `⌈-a⌉₊`**:
   finiteness of `{z : ℝ | 0 < z ∧ kummerM a b z = 0}`, divergence of `(-1)^N * kummerM a b z` as
   `z → +∞` for `-N ≤ a < -(N - 1)`, Sturm comparison between consecutive roots, and exact
   cardinality `Set.ncard {z : ℝ | 0 < z ∧ kummerM a b z = 0} = Nat.ceil (-a)`.
3. **Ordered positive root branches `Real.kummerPosRoot` and `b`-monotonicity**:
   the `1`-indexed strictly increasing enumeration `Real.kummerPosRoot a b m`, alternating spatial
   derivative signs, positivity on `[0, kummerPosRoot a b 1)`, strict monotonicity of
   `b ↦ kummerPosRoot a b 1` via Koshliakov's Beta integral, and the linear witness
   `kummerPosRoot (-1) b 1 = b`.

## Main declarations

* `Real.hasDerivAt_rpow_mul_exp_neg_mul_deriv_kummerM`, `Real.kummerM_green_identity_Icc`,
  `Real.kummerM_green_identity`, `Real.kummerM_weighted_sq_integral_pos`,
  `Real.kummerM_param_wronskian_at_root`, `Real.deriv_kummerM_mul_deriv_param_neg_of_eq_zero`,
  `Real.deriv_kummerM_ne_zero_of_eq_zero`, `Real.deriv_kummerM_param_ne_zero_of_eq_zero`.
* `Real.finite_posZeros_kummerM`, `Real.tendsto_neg_one_pow_mul_kummerM_atTop`,
  `Real.ncard_posZeros_kummerM`.
* `Real.kummerPosRoot`, `Real.kummerPosRoot_def`, `Real.kummerPosRoot_pos`,
  `Real.kummerM_kummerPosRoot`, `Real.deriv_kummerM_kummerPosRoot_ne_zero`,
  `Real.sign_deriv_kummerM_kummerPosRoot`, `Real.kummerPosRoot_strictMono_index`,
  `Real.kummerM_eq_zero_iff_exists_kummerPosRoot`, `Real.eq_kummerPosRoot_of_strictMono`.
* `Real.kummerM_pos_of_lt_kummerPosRoot_one`, `Real.kummerPosRoot_one_strictMono_right`,
  `Real.kummerPosRoot_neg_one`.

## References

* Matthias Baur, Timo Weidl, *Eigenvalues of the magnetic Dirichlet Laplacian with constant
  magnetic field on disks in the strong field limit*, arXiv:2402.01474 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set Topology
open scoped ContDiff Interval Nat

namespace Real

private lemma add_natCast_ne_zero_of_pos' {b : ℝ} (hb : 0 < b) (n : ℕ) : b + n ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma ascPochhammer_eval_nonneg_of_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ascPochhammer_eval_pos_of_pos {b : ℝ} (hb : 0 < b) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval b := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma intervalIntegral_pos_of_pos_Ioo {f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hint : IntervalIntegrable f volume u v) (hpos : ∀ t ∈ Ioo u v, 0 < f t) :
    0 < ∫ t in u..v, f t := by
  rw [intervalIntegral.integral_of_le huv.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_pos_iff_support_of_nonneg_ae ?_
    (hint.1.mono_set Ioo_subset_Ioc_self) |>.mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change 0 ≤ f t; exact (hpos t ht).le
  · exact lt_of_lt_of_le (by simp [huv])
      (measure_mono fun t ht ↦ ⟨(hpos t ht).ne', ht⟩)

/-! ### 1. Sturm–Liouville Form, Green's Identity, and Parameter Wronskian -/

/-- **Self-adjoint Sturm–Liouville form of Kummer's ODE**: for `0 < b` and `0 < z`,
`d/dt (t^b * exp (-t) * deriv (Real.kummerM a b) t) |_{t = z} =`
`a * z^(b - 1) * exp (-z) * Real.kummerM a b z`. -/
theorem hasDerivAt_rpow_mul_exp_neg_mul_deriv_kummerM (a : ℝ) {b z : ℝ} (hb : 0 < b)
    (hz : 0 < z) :
    HasDerivAt (fun t ↦ t ^ b * exp (-t) * deriv (kummerM a b) t)
      (a * z ^ (b - 1) * exp (-z) * kummerM a b z) z := by
  have hb' := add_natCast_ne_zero_of_pos' hb
  have hd_rpow : HasDerivAt (fun t : ℝ ↦ t ^ b) (b * z ^ (b - 1)) z :=
    hasDerivAt_rpow_const (Or.inl hz.ne')
  have hd_exp : HasDerivAt (fun t : ℝ ↦ exp (-t)) (-exp (-z)) z := by
    simpa using (hasDerivAt_neg z).exp
  have hd_M' : HasDerivAt (deriv (kummerM a b)) (deriv (deriv (kummerM a b)) z) z :=
    (((contDiff_kummerM a hb').deriv' (n := ∞)).differentiable (by simp)) z |>.hasDerivAt
  refine ((hd_rpow.mul hd_exp).mul hd_M').congr_deriv ?_
  have hzb : z ^ b = z ^ (b - 1) * z := by rw [← rpow_add_one hz.ne' (b - 1), sub_add_cancel]
  have hode := kummerM_ode a hb' z
  dsimp only [Pi.mul_apply]; rw [hzb]
  linear_combination z ^ (b - 1) * exp (-z) * hode

private lemma intervalIntegrable_kummerM_weight (a₁ a₂ : ℝ) {b : ℝ} (hb : 0 < b)
    {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂) :
    IntervalIntegrable
      (fun z : ℝ ↦ z ^ (b - 1) * exp (-z) * kummerM a₁ b z * kummerM a₂ b z)
      volume z₁ z₂ := by
  have hb' := add_natCast_ne_zero_of_pos' hb
  have hrpow : IntervalIntegrable (fun z : ℝ ↦ z ^ (b - 1)) volume z₁ z₂ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith) (a := 0) (b := z₂)).mono_set
      (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (hz₁.trans hz)]; exact ⟨hz₁, hz⟩)
        (by rw [Set.uIcc_of_le (hz₁.trans hz)]; exact ⟨hz₁.trans hz, le_rfl⟩))
  have hcont : ContinuousOn (fun z : ℝ ↦ exp (-z) * kummerM a₁ b z * kummerM a₂ b z)
      (Set.uIcc z₁ z₂) :=
    (((continuous_exp.comp continuous_neg).mul (continuous_kummerM a₁ hb')).mul
      (continuous_kummerM a₂ hb')).continuousOn
  exact (hrpow.continuousOn_mul hcont).congr fun z _ ↦ by ring

/-- **Green's identity for Kummer's Sturm–Liouville operator** on `[z₁, z₂]` (`0 ≤ z₁ ≤ z₂`,
`0 < b`). -/
theorem kummerM_green_identity_Icc (a₁ a₂ : ℝ) {b z₁ z₂ : ℝ} (hb : 0 < b) (hz₁ : 0 ≤ z₁)
    (hz : z₁ ≤ z₂) :
    z₂ ^ b * exp (-z₂) *
        (deriv (kummerM a₁ b) z₂ * kummerM a₂ b z₂ -
          kummerM a₁ b z₂ * deriv (kummerM a₂ b) z₂) -
      z₁ ^ b * exp (-z₁) *
        (deriv (kummerM a₁ b) z₁ * kummerM a₂ b z₁ -
          kummerM a₁ b z₁ * deriv (kummerM a₂ b) z₁) =
      (a₁ - a₂) * ∫ z in z₁..z₂,
        z ^ (b - 1) * exp (-z) * kummerM a₁ b z * kummerM a₂ b z := by
  have hb' := add_natCast_ne_zero_of_pos' hb
  let W : ℝ → ℝ := fun t ↦ t ^ b * exp (-t) *
    (deriv (kummerM a₁ b) t * kummerM a₂ b t - kummerM a₁ b t * deriv (kummerM a₂ b) t)
  have hW_cont : ContinuousOn W (Icc z₁ z₂) :=
    (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hb.le).mul
      (continuous_exp.comp continuous_neg).continuousOn).mul
      ((((contDiff_kummerM a₁ hb').continuous_deriv (by simp)).mul
        (continuous_kummerM a₂ hb')).sub
        ((continuous_kummerM a₁ hb').mul
          ((contDiff_kummerM a₂ hb').continuous_deriv (by simp)))).continuousOn)
  have hW_deriv : ∀ t ∈ Ioo z₁ z₂,
      HasDerivAt W
        ((a₁ - a₂) * (t ^ (b - 1) * exp (-t) * kummerM a₁ b t * kummerM a₂ b t)) t := by
    intro t ht
    have ht0 : 0 < t := hz₁.trans_lt ht.1
    have h1 := (hasDerivAt_rpow_mul_exp_neg_mul_deriv_kummerM a₁ hb ht0).mul
      (hasDerivAt_kummerM a₂ hb' t).differentiableAt.hasDerivAt
    have h2 := (hasDerivAt_kummerM a₁ hb' t).differentiableAt.hasDerivAt.mul
      (hasDerivAt_rpow_mul_exp_neg_mul_deriv_kummerM a₂ hb ht0)
    exact ((h1.sub h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp [W]; ring)).congr_deriv (by ring)
  have hint := (intervalIntegrable_kummerM_weight a₁ a₂ hb hz₁ hz).const_mul (a₁ - a₂)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz hW_cont hW_deriv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  exact hftc.symm

/-- **Green's identity on `[0, z₀]`** (`0 < b`, `0 < z₀`):
`z₀^b * exp (-z₀) * (M'(a₁, b, z₀) * M(a₂, b, z₀) - M(a₁, b, z₀) * M'(a₂, b, z₀)) =`
`(a₁ - a₂) * ∫ z in 0..z₀, z^(b - 1) * exp (-z) * M(a₁, b, z) * M(a₂, b, z)`. -/
theorem kummerM_green_identity (a₁ a₂ : ℝ) {b z₀ : ℝ} (hb : 0 < b) (hz₀ : 0 < z₀) :
    z₀ ^ b * exp (-z₀) *
        (deriv (kummerM a₁ b) z₀ * kummerM a₂ b z₀ -
          kummerM a₁ b z₀ * deriv (kummerM a₂ b) z₀) =
      (a₁ - a₂) * ∫ z in (0 : ℝ)..z₀,
        z ^ (b - 1) * exp (-z) * kummerM a₁ b z * kummerM a₂ b z := by
  have h := kummerM_green_identity_Icc a₁ a₂ hb le_rfl hz₀.le
  rwa [zero_rpow hb.ne', zero_mul, zero_mul, sub_zero] at h

/-- Strict positivity of the Sturm–Liouville weighted square norm
`∫ z in 0..z₀, z^(b - 1) * exp (-z) * (Real.kummerM a₀ b z)^2` for `0 < b` and `0 < z₀`. -/
theorem kummerM_weighted_sq_integral_pos (a₀ : ℝ) {b z₀ : ℝ} (hb : 0 < b) (hz₀ : 0 < z₀) :
    0 < ∫ z in (0 : ℝ)..z₀, z ^ (b - 1) * exp (-z) * (kummerM a₀ b z) ^ 2 := by
  have hb' := add_natCast_ne_zero_of_pos' hb
  have hint : IntervalIntegrable
      (fun z : ℝ ↦ z ^ (b - 1) * exp (-z) * (kummerM a₀ b z) ^ 2) volume 0 z₀ := by
    simpa only [sq, mul_assoc] using intervalIntegrable_kummerM_weight a₀ a₀ hb le_rfl hz₀.le
  rw [intervalIntegral.integral_of_le hz₀.le]
  refine setIntegral_pos_iff_support_of_nonneg_ae ?_ hint.1 |>.mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    change 0 ≤ z ^ (b - 1) * exp (-z) * kummerM a₀ b z ^ 2
    have hz_nn : 0 ≤ z := hz.1.le
    positivity
  · have h0 : (0 : ℝ) ∈ {z : ℝ | kummerM a₀ b z ≠ 0} := by simp
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_ne_fun (continuous_kummerM a₀ hb') continuous_const) 0 h0
    set c : ℝ := min z₀ (δ / 2)
    have hc_pos : 0 < c := lt_min hz₀ (half_pos hδ)
    have hsub : Ioo 0 c ⊆
        Function.support (fun z : ℝ ↦ z ^ (b - 1) * exp (-z) * (kummerM a₀ b z) ^ 2) ∩
          Ioc 0 z₀ := fun z hz ↦ by
      refine ⟨?_, hz.1, hz.2.le.trans (min_le_left _ _)⟩
      have hdist : dist z 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]
        exact hz.2.trans_le ((min_le_right _ _).trans (by linarith))
      exact mul_ne_zero (mul_ne_zero (rpow_pos_of_pos hz.1 _).ne' (exp_pos _).ne')
        (pow_ne_zero 2 (hball hdist))
    exact lt_of_lt_of_le (by simp [hc_pos]) (measure_mono hsub)

/-- **Parameter Wronskian identity at a root**: if `0 < b`, `0 < z₀`, and
`Real.kummerM a₀ b z₀ = 0`, then
`z₀^b * exp (-z₀) * deriv (Real.kummerM a₀ b) z₀ * deriv (fun a ↦ Real.kummerM a b z₀) a₀ =`
`- ∫ z in 0..z₀, z^(b - 1) * exp (-z) * (Real.kummerM a₀ b z)^2`. -/
theorem kummerM_param_wronskian_at_root {a₀ b z₀ : ℝ} (hb : 0 < b) (hz₀ : 0 < z₀)
    (hroot : kummerM a₀ b z₀ = 0) :
    z₀ ^ b * exp (-z₀) * deriv (kummerM a₀ b) z₀ * deriv (fun a ↦ kummerM a b z₀) a₀ =
      -∫ z in (0 : ℝ)..z₀, z ^ (b - 1) * exp (-z) * (kummerM a₀ b z) ^ 2 := by
  have hadiff : HasDerivAt (fun a ↦ kummerM a b z₀)
      (deriv (fun a ↦ kummerM a b z₀) a₀) a₀ :=
    ((contDiff_kummerM_left hb z₀).differentiable (by simp) a₀).hasDerivAt
  have hlhs := (hasDerivAt_iff_tendsto_slope.mp hadiff).const_mul
    (z₀ ^ b * exp (-z₀) * deriv (kummerM a₀ b) z₀)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (contDiff_kummerM_uncurry hb).continuous.continuousOn
    (s := Icc (a₀ - 1) (a₀ + 1) ×ˢ Icc 0 z₀)
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM (a₀, 0) ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, hz₀.le⟩⟩)
  have hrhs_nhds : Tendsto (fun a₂ : ℝ ↦ -∫ z in (0 : ℝ)..z₀,
      z ^ (b - 1) * exp (-z) * kummerM a₀ b z * kummerM a₂ b z) (𝓝 a₀)
      (𝓝 (-∫ z in (0 : ℝ)..z₀, z ^ (b - 1) * exp (-z) * (kummerM a₀ b z) ^ 2)) := by
    simp_rw [intervalIntegral.integral_of_le hz₀.le]
    refine Tendsto.neg (tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ z ^ (b - 1) * M ^ 2) ?_ ?_ ?_ ?_)
    · exact Filter.Eventually.of_forall fun a₂ ↦
        (intervalIntegrable_kummerM_weight a₀ a₂ hb le_rfl hz₀.le).1.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds (by linarith : a₀ - 1 < a₀) (by linarith : a₀ < a₀ + 1)]
        with a₂ ha₂
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hMa₀ : |kummerM a₀ b z| ≤ M := by
        simpa [Real.norm_eq_abs] using hM (a₀, z) ⟨⟨by linarith, by linarith⟩, ⟨hz.1.le, hz.2⟩⟩
      have hMa₂ : |kummerM a₂ b z| ≤ M := by
        simpa [Real.norm_eq_abs] using hM (a₂, z) ⟨⟨ha₂.1.le, ha₂.2.le⟩, ⟨hz.1.le, hz.2⟩⟩
      have hexp : exp (-z) ≤ 1 := exp_le_one_iff.mpr (by linarith [hz.1])
      have hzp : 0 < z ^ (b - 1) := rpow_pos_of_pos hz.1 _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hzp, abs_of_pos (exp_pos _)]
      calc z ^ (b - 1) * exp (-z) * |kummerM a₀ b z| * |kummerM a₂ b z|
          ≤ z ^ (b - 1) * 1 * M * M :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hexp hzp.le) hMa₀
              (abs_nonneg _) (by positivity)) hMa₂ (abs_nonneg _)
              (mul_nonneg (by positivity) hM0)
        _ = z ^ (b - 1) * M ^ 2 := by ring
    · exact ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < b - 1)
        (a := 0) (b := z₀)).mul_const (M ^ 2)).1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z _
      simpa only [sq, mul_assoc] using
        (((contDiff_kummerM_left hb z).continuous.tendsto a₀).const_mul
          (z ^ (b - 1) * exp (-z) * kummerM a₀ b z))
  have hrhs : Tendsto (fun a₂ : ℝ ↦ -∫ z in (0 : ℝ)..z₀,
      z ^ (b - 1) * exp (-z) * kummerM a₀ b z * kummerM a₂ b z) (𝓝[≠] a₀)
      (𝓝 (-∫ z in (0 : ℝ)..z₀, z ^ (b - 1) * exp (-z) * (kummerM a₀ b z) ^ 2)) :=
    hrhs_nhds.mono_left nhdsWithin_le_nhds
  have heq : (fun a₂ : ℝ ↦ z₀ ^ b * exp (-z₀) * deriv (kummerM a₀ b) z₀ *
      slope (fun a ↦ kummerM a b z₀) a₀ a₂) =ᶠ[𝓝[≠] a₀]
      fun a₂ : ℝ ↦ -∫ z in (0 : ℝ)..z₀,
        z ^ (b - 1) * exp (-z) * kummerM a₀ b z * kummerM a₂ b z := by
    filter_upwards [self_mem_nhdsWithin] with a₂ (ha₂ : a₂ ≠ a₀)
    have hgreen := kummerM_green_identity a₀ a₂ hb hz₀
    rw [hroot, zero_mul, sub_zero] at hgreen
    rw [slope_def_field, hroot, sub_zero]
    field_simp [sub_ne_zero.mpr ha₂]
    linear_combination hgreen
  exact tendsto_nhds_unique hlhs (hrhs.congr' heq.symm)

/-- Strict negativity of the product of spatial and parameter derivatives at any positive root:
if `0 < b`, `0 < z₀`, and `Real.kummerM a₀ b z₀ = 0`, then
`deriv (Real.kummerM a₀ b) z₀ * deriv (fun a ↦ Real.kummerM a b z₀) a₀ < 0`. -/
theorem deriv_kummerM_mul_deriv_param_neg_of_eq_zero {a₀ b z₀ : ℝ} (hb : 0 < b) (hz₀ : 0 < z₀)
    (hroot : kummerM a₀ b z₀ = 0) :
    deriv (kummerM a₀ b) z₀ * deriv (fun a ↦ kummerM a b z₀) a₀ < 0 := by
  have hw := kummerM_param_wronskian_at_root hb hz₀ hroot
  have hI := kummerM_weighted_sq_integral_pos a₀ hb hz₀
  have hpref : 0 < z₀ ^ b * exp (-z₀) := mul_pos (rpow_pos_of_pos hz₀ b) (exp_pos _)
  rw [mul_assoc] at hw; nlinarith

/-- Simplicity of every positive spatial root of `Real.kummerM a₀ b` (`0 < b`):
if `0 < z₀` and `Real.kummerM a₀ b z₀ = 0`, then `deriv (Real.kummerM a₀ b) z₀ ≠ 0`. -/
theorem deriv_kummerM_ne_zero_of_eq_zero {a₀ b z₀ : ℝ} (hb : 0 < b) (hz₀ : 0 < z₀)
    (hroot : kummerM a₀ b z₀ = 0) :
    deriv (kummerM a₀ b) z₀ ≠ 0 := fun h0 ↦ by
  have hneg := deriv_kummerM_mul_deriv_param_neg_of_eq_zero hb hz₀ hroot
  rw [h0, zero_mul] at hneg; exact lt_irrefl 0 hneg

/-- Simplicity of every real parameter root of `a ↦ Real.kummerM a b z₀` (`0 < b`, `0 < z₀`):
if `Real.kummerM a₀ b z₀ = 0`, then `deriv (fun a ↦ Real.kummerM a b z₀) a₀ ≠ 0`. -/
theorem deriv_kummerM_param_ne_zero_of_eq_zero {a₀ b z₀ : ℝ} (hb : 0 < b) (hz₀ : 0 < z₀)
    (hroot : kummerM a₀ b z₀ = 0) :
    deriv (fun a ↦ kummerM a b z₀) a₀ ≠ 0 := fun h0 ↦ by
  have hneg := deriv_kummerM_mul_deriv_param_neg_of_eq_zero hb hz₀ hroot
  rw [h0, mul_zero] at hneg; exact lt_irrefl 0 hneg

/-! ### 2. Exact Positive Spatial Root Count `⌈-a⌉₊` -/

private lemma card_nonneg_zeros_le_of_iteratedDeriv_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (hne : ∀ x : ℝ, 0 ≤ x → iteratedDeriv k f x ≠ 0)
    (Z : Finset ℝ) (hZ : ∀ z ∈ Z, 0 ≤ z ∧ f z = 0) : Z.card ≤ k := by
  induction k generalizing f Z with
  | zero =>
    rw [Nat.le_zero, Finset.card_eq_zero]
    exact Finset.eq_empty_of_forall_notMem fun z hz ↦
      hne z (hZ z hz).1 (by simpa using (hZ z hz).2)
  | succ m ih =>
    rcases Z.eq_empty_or_nonempty with rfl | hZne
    · simp
    · obtain ⟨Z', hcard, hderiv, hbet, -⟩ :=
        TauCeti.exists_finset_deriv_eq_zero hZne hf.continuous.continuousOn
          fun z hz ↦ (hZ z hz).2
      have hZ' : ∀ z ∈ Z', 0 ≤ z ∧ deriv f z = 0 := fun z hz ↦ by
        obtain ⟨x, hx, _, _, hxz, _⟩ := hbet z hz
        exact ⟨(hZ x hx).1.trans hxz.le, hderiv z hz⟩
      have hle := ih (hf.deriv' (n := ∞))
        (fun x hx ↦ by rw [← iteratedDeriv_succ']; exact hne x hx) Z' hZ'
      omega

private lemma ascPochhammer_eval_sign_of_lt_neg_sub_one (N : ℕ) {a : ℝ}
    (ha : a < -((N : ℝ) - 1)) :
    0 < (-1 : ℝ) ^ N * (ascPochhammer ℝ N).eval a := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hak : a < -(k : ℝ) := by push_cast at ha; linarith
    have hmul := mul_pos (ih (by linarith)) (show 0 < (-1 : ℝ) * (a + k) by linarith)
    rw [pow_succ, ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
    linarith

private lemma lt_neg_sub_one_iff_le_ceil {m : ℕ} (hm : 1 ≤ m) (a : ℝ) :
    a < -((m : ℝ) - 1) ↔ m ≤ ⌈-a⌉₊ := by
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; push_cast; rfl
  calc a < -((m : ℝ) - 1)
      ↔ ((m - 1 : ℕ) : ℝ) < -a := by rw [hm1]; constructor <;> intro h <;> linarith
    _ ↔ m - 1 < ⌈-a⌉₊ := Nat.lt_ceil.symm
    _ ↔ m ≤ ⌈-a⌉₊ := by omega

private lemma iteratedDeriv_ceil_neg_kummerM_ne_zero {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {x : ℝ} (hx : 0 ≤ x) :
    iteratedDeriv (⌈-a⌉₊) (kummerM a b) x ≠ 0 := by
  set N : ℕ := ⌈-a⌉₊
  have hN1 : 1 ≤ N := Nat.ceil_pos.mpr (neg_pos.mpr ha)
  have ha_ge : -(N : ℝ) ≤ a := by linarith [Nat.le_ceil (-a)]
  have ha_lt : a < -((N : ℝ) - 1) := (lt_neg_sub_one_iff_le_ceil hN1 a).mpr le_rfl
  rw [iteratedDeriv_kummerM N hb a x]
  have hpa_ne : (ascPochhammer ℝ N).eval a ≠ 0 := fun h0 ↦ by
    have hp := ascPochhammer_eval_sign_of_lt_neg_sub_one N ha_lt
    rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
  exact mul_ne_zero (div_ne_zero hpa_ne (ascPochhammer_eval_pos_of_pos hb N).ne')
    (kummerM_ne_zero_of_nonneg (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) N]) hx)

/-- Finiteness of the set of positive spatial zeros `{z : ℝ | 0 < z ∧ Real.kummerM a b z = 0}`
for every `a : ℝ` and `0 < b`. -/
theorem finite_posZeros_kummerM (a : ℝ) {b : ℝ} (hb : 0 < b) :
    {z : ℝ | 0 < z ∧ kummerM a b z = 0}.Finite := by
  rcases le_or_gt 0 a with ha | ha
  · exact Set.Finite.subset finite_empty fun z hz ↦
      False.elim (kummerM_ne_zero_of_nonneg ha hb hz.1.le hz.2)
  · by_contra hinf
    obtain ⟨Z, hZsub, hZcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈-a⌉₊ + 1)
    have hle := card_nonneg_zeros_le_of_iteratedDeriv_ne_zero
      (contDiff_kummerM a (add_natCast_ne_zero_of_pos' hb)) (⌈-a⌉₊)
      (fun _ hx ↦ iteratedDeriv_ceil_neg_kummerM_ne_zero ha hb hx) Z
      fun z hz ↦ ⟨(hZsub hz).1.le, (hZsub hz).2⟩
    omega

private lemma ncard_posZeros_kummerM_le (a : ℝ) {b : ℝ} (hb : 0 < b) :
    {z : ℝ | 0 < z ∧ kummerM a b z = 0}.ncard ≤ ⌈-a⌉₊ := by
  rcases le_or_gt 0 a with ha | ha
  · have hemp : {z : ℝ | 0 < z ∧ kummerM a b z = 0} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun z hz ↦ kummerM_ne_zero_of_nonneg ha hb hz.1.le hz.2
    simp [hemp, Nat.ceil_eq_zero.mpr (by linarith : -a ≤ 0)]
  · have hfin := finite_posZeros_kummerM a hb
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact card_nonneg_zeros_le_of_iteratedDeriv_ne_zero
      (contDiff_kummerM a (add_natCast_ne_zero_of_pos' hb)) (⌈-a⌉₊)
      (fun _ hx ↦ iteratedDeriv_ceil_neg_kummerM_ne_zero ha hb hx) hfin.toFinset fun z hz ↦ by
        have hm := hfin.mem_toFinset.mp hz; exact ⟨hm.1.le, hm.2⟩

private lemma kummerM_pos_before_first_posZero (a : ℝ) {b : ℝ} (hb : 0 < b) {z : ℝ} (hz : 0 ≤ z)
    (hbefore : ∀ w : ℝ, 0 < w → kummerM a b w = 0 → z < w) :
    0 < kummerM a b z := by
  by_contra hle
  push Not at hle
  have hz_pos : 0 < z := lt_of_le_of_ne hz fun h0 ↦ by subst h0; simp at hle; linarith
  obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_Icc' hz
    (continuous_kummerM a (add_natCast_ne_zero_of_pos' hb)).continuousOn ⟨hle, by simp⟩
  have hc_pos : 0 < c := lt_of_le_of_ne hcIcc.1 fun h0 ↦ by subst h0; simp at hc0
  exact (hbefore c hc_pos hc0).not_ge hcIcc.2

private lemma deriv_nonpos_of_pos_Ioo_left {a b u v σ : ℝ} (hb : 0 < b) (huv : u < v)
    (hroot : kummerM a b v = 0) (hpos : ∀ t ∈ Ioo u v, 0 < σ * kummerM a b t) :
    σ * deriv (kummerM a b) v ≤ 0 := by
  have hb' := add_natCast_ne_zero_of_pos' hb
  let g : ℝ → ℝ := fun t ↦ σ * kummerM a b t
  have hg : HasDerivAt g (σ * deriv (kummerM a b) v) v :=
    (hasDerivAt_kummerM a hb' v).differentiableAt.hasDerivAt.const_mul σ
  have hd := (hasDerivAt_iff_tendsto_slope.mp hg).mono_left
    (nhdsWithin_mono _ (s := Iio v) fun _ hy ↦ ne_of_lt hy)
  refine le_of_tendsto hd ?_
  filter_upwards [Ioo_mem_nhdsLT huv] with t ht
  have hg_v : g v = 0 := by simp [g, hroot]
  rw [slope_def_field, hg_v, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hpos t ht).le (by linarith [ht.2])

private lemma pos_after_posZero_of_deriv_pos {a b r₀ σ : ℝ} (hb : 0 < b)
    (hσ : σ ≠ 0) (hroot : kummerM a b r₀ = 0)
    (hd_sign : 0 < σ * deriv (kummerM a b) r₀)
    {z : ℝ} (hz : r₀ < z) (hno_root : ∀ c : ℝ, r₀ < c → c ≤ z → kummerM a b c ≠ 0) :
    0 < σ * kummerM a b z := by
  have hb' := add_natCast_ne_zero_of_pos' hb
  let g : ℝ → ℝ := fun t ↦ σ * kummerM a b t
  have hg_r : g r₀ = 0 := by simp [g, hroot]
  have hg_deriv : HasDerivAt g (σ * deriv (kummerM a b) r₀) r₀ :=
    (hasDerivAt_kummerM a hb' r₀).differentiableAt.hasDerivAt.const_mul _
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left
    (nhdsWithin_mono _ (s := Ioi r₀) fun _ hy ↦ ne_of_gt hy)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (Filter.inter_mem (hslope.eventually (Ioi_mem_nhds hd_sign))
      (nhdsWithin_le_nhds (Iio_mem_nhds hz)))
  set t₀ := r₀ + min (δ / 2) ((z - r₀) / 2)
  have hmin_pos : 0 < min (δ / 2) ((z - r₀) / 2) :=
    lt_min (half_pos hδ) (half_pos (sub_pos.mpr hz))
  have ht₀_mem : t₀ ∈ Metric.ball r₀ δ ∩ Ioi r₀ := by
    refine ⟨?_, show r₀ < t₀ by dsimp [t₀]; linarith⟩
    rw [Metric.mem_ball, Real.dist_eq,
      show t₀ - r₀ = min (δ / 2) ((z - r₀) / 2) by dsimp [t₀]; ring, abs_of_pos hmin_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have ht₀_pos : 0 < g t₀ := by
    have hsp : 0 < slope g r₀ t₀ := (hball ht₀_mem).1
    rwa [slope_def_field, hg_r, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr ht₀_mem.2)] at hsp
  have ht₀_lt : t₀ < z := by dsimp [t₀]; linarith [min_le_right (δ / 2) ((z - r₀) / 2)]
  by_contra hgz
  push Not at hgz
  obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_Icc' ht₀_lt.le
    (continuous_const.mul (continuous_kummerM a hb')).continuousOn ⟨hgz, ht₀_pos.le⟩
  exact hno_root c (ht₀_mem.2.trans_le hcIcc.1) hcIcc.2 ((mul_eq_zero.mp hc0).resolve_left hσ)

private lemma kummerM_posZeros_orderEmb_sign (a : ℝ) {b : ℝ} (hb : 0 < b) :
    let Z := (finite_posZeros_kummerM a hb).toFinset
    let r := Z.orderEmbOfFin rfl
    ∀ j : ℕ, (hj : j < Z.card) →
      0 < (-1 : ℝ) ^ (j + 1) * deriv (kummerM a b) (r ⟨j, hj⟩) ∧
      ∀ z : ℝ, r ⟨j, hj⟩ < z → (∀ l : Fin Z.card, j < l.val → z < r l) →
        0 < (-1 : ℝ) ^ (j + 1) * kummerM a b z := by
  intro Z r j
  have hr_mem : ∀ i : Fin Z.card, 0 < r i ∧ kummerM a b (r i) = 0 := fun i ↦
    (finite_posZeros_kummerM a hb).mem_toFinset.mp (Z.orderEmbOfFin_mem rfl i)
  have hZ_exhaust : ∀ w : ℝ, 0 < w → kummerM a b w = 0 → ∃ l : Fin Z.card, w = r l :=
    fun w hw h0 ↦ by
      obtain ⟨l, hl⟩ := (Z.orderIsoOfFin rfl).surjective
        ⟨w, (finite_posZeros_kummerM a hb).mem_toFinset.mpr ⟨hw, h0⟩⟩
      exact ⟨l, (congrArg Subtype.val hl).symm⟩
  induction j with
  | zero =>
    intro hj
    have hleft_pos : ∀ t ∈ Ioo 0 (r ⟨0, hj⟩), 0 < (1 : ℝ) * kummerM a b t := fun t ht ↦ by
      rw [one_mul]
      refine kummerM_pos_before_first_posZero a hb ht.1.le fun w hw hw0 ↦ ?_
      obtain ⟨l, rfl⟩ := hZ_exhaust w hw hw0
      exact ht.2.trans_le (r.monotone (Fin.mk_le_mk.mpr (Nat.zero_le l.val)))
    have hd_le := deriv_nonpos_of_pos_Ioo_left hb (hr_mem ⟨0, hj⟩).1 (hr_mem ⟨0, hj⟩).2 hleft_pos
    rw [one_mul] at hd_le
    have hd_neg : deriv (kummerM a b) (r ⟨0, hj⟩) < 0 :=
      lt_of_le_of_ne hd_le
        (deriv_kummerM_ne_zero_of_eq_zero hb (hr_mem ⟨0, hj⟩).1 (hr_mem ⟨0, hj⟩).2)
    have hd_sign : 0 < (-1 : ℝ) ^ (0 + 1) * deriv (kummerM a b) (r ⟨0, hj⟩) := by
      rw [zero_add, pow_one]; linarith
    refine ⟨hd_sign, fun z hz hnext ↦ pos_after_posZero_of_deriv_pos hb
      (by norm_num) (hr_mem ⟨0, hj⟩).2 hd_sign hz fun c hc1 hc2 hc0 ↦ ?_⟩
    obtain ⟨l, rfl⟩ := hZ_exhaust c ((hr_mem ⟨0, hj⟩).1.trans hc1) hc0
    exact (hnext l (Nat.pos_of_ne_zero fun h0 ↦ hc1.ne (congrArg r (Fin.ext h0.symm)))).not_ge hc2
  | succ k ih =>
    intro hj
    have hk : k < Z.card := Nat.lt_of_succ_lt hj
    have ihk := ih hk
    have hprev_pos : ∀ t ∈ Ioo (r ⟨k, hk⟩) (r ⟨k + 1, hj⟩),
        0 < (-1 : ℝ) ^ (k + 1) * kummerM a b t := fun t ht ↦
      ihk.2 t ht.1 fun l hl ↦ ht.2.trans_le (r.monotone (Fin.mk_le_mk.mpr (by omega)))
    have hd_le := deriv_nonpos_of_pos_Ioo_left hb (r.strictMono (by simp))
      (hr_mem ⟨k + 1, hj⟩).2 hprev_pos
    have hd_neg : (-1 : ℝ) ^ (k + 1) * deriv (kummerM a b) (r ⟨k + 1, hj⟩) < 0 :=
      lt_of_le_of_ne hd_le (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (deriv_kummerM_ne_zero_of_eq_zero hb (hr_mem ⟨k + 1, hj⟩).1 (hr_mem ⟨k + 1, hj⟩).2))
    have hd_sign : 0 < (-1 : ℝ) ^ (k + 1 + 1) * deriv (kummerM a b) (r ⟨k + 1, hj⟩) := by
      rw [pow_succ (-1 : ℝ) (k + 1)]; linarith
    refine ⟨hd_sign, fun z hz hnext ↦ pos_after_posZero_of_deriv_pos hb
      (pow_ne_zero _ (by norm_num)) (hr_mem ⟨k + 1, hj⟩).2 hd_sign hz fun c hc1 hc2 hc0 ↦ ?_⟩
    obtain ⟨l, rfl⟩ := hZ_exhaust c ((hr_mem ⟨k + 1, hj⟩).1.trans hc1) hc0
    have hl_gt : k + 1 < l.val := by
      by_contra hle_l; push Not at hle_l
      exact hc1.not_ge (r.monotone (Fin.mk_le_mk.mpr hle_l))
    exact (hnext l hl_gt).not_ge hc2

private lemma eventually_atTop_sign_kummerM (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ z : ℝ in atTop,
      0 < (-1 : ℝ) ^ ({w : ℝ | 0 < w ∧ kummerM a b w = 0}.ncard) * kummerM a b z := by
  have hfin := finite_posZeros_kummerM a hb
  rw [Set.ncard_eq_toFinset_card _ hfin]
  rcases Nat.eq_zero_or_pos hfin.toFinset.card with h0 | hpos
  · rw [h0, pow_zero]
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    rw [one_mul]
    refine kummerM_pos_before_first_posZero a hb hz fun w hw hw0 ↦ ?_
    exact False.elim (Finset.notMem_empty w
      (Finset.card_eq_zero.mp h0 ▸ hfin.mem_toFinset.mpr ⟨hw, hw0⟩))
  · have hsign := (kummerM_posZeros_orderEmb_sign a hb (hfin.toFinset.card - 1) (by omega)).2
    rw [show hfin.toFinset.card - 1 + 1 = hfin.toFinset.card by omega] at hsign
    filter_upwards [eventually_gt_atTop
      ((hfin.toFinset.orderEmbOfFin rfl) ⟨hfin.toFinset.card - 1, by omega⟩)] with z hz
    exact hsign z hz fun l hl ↦ absurd hl (by omega)

/-- Large-positive-argument divergence: for `1 ≤ N`, `-(N : ℝ) ≤ a < -((N : ℝ) - 1)`, and
`0 < b`, `(-1)^N * Real.kummerM a b z → +∞` as `z → +∞`. -/
theorem tendsto_neg_one_pow_mul_kummerM_atTop {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    (ha_ge : -(N : ℝ) ≤ a) (ha_lt : a < -((N : ℝ) - 1)) (hb : 0 < b) :
    Tendsto (fun z : ℝ ↦ (-1 : ℝ) ^ N * kummerM a b z) atTop atTop := by
  let c : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ N *
    ((ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)))
  have hcN_pos : 0 < c N := by
    dsimp only [c]; rw [← mul_div_assoc]
    exact div_pos (ascPochhammer_eval_sign_of_lt_neg_sub_one N ha_lt)
      (mul_pos (ascPochhammer_eval_pos_of_pos hb N) (Nat.cast_pos.mpr N.factorial_pos))
  have hc_tail_nonneg : ∀ m : ℕ, 0 ≤ c (N + m) := fun m ↦ by
    dsimp only [c]
    have hsplit : (ascPochhammer ℝ (N + m)).eval a =
        (ascPochhammer ℝ N).eval a * (ascPochhammer ℝ m).eval (a + N) := by
      have h1 : (X + (N : ℝ[X])) = (X + (N : ℕ[X])).map (algebraMap ℕ ℝ) := by simp
      have hmul := (congrArg (eval a) (ascPochhammer_mul ℝ N m)).symm
      rwa [eval_mul, h1, ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_natCast] at hmul
    rw [hsplit, ← mul_div_assoc, show (-1 : ℝ) ^ N *
      ((ascPochhammer ℝ N).eval a * (ascPochhammer ℝ m).eval (a + N)) =
      ((-1 : ℝ) ^ N * (ascPochhammer ℝ N).eval a) * (ascPochhammer ℝ m).eval (a + N) by ring]
    exact div_nonneg (mul_nonneg (ascPochhammer_eval_sign_of_lt_neg_sub_one N ha_lt).le
      (ascPochhammer_eval_nonneg_of_nonneg (by linarith) m))
      (mul_pos (ascPochhammer_eval_pos_of_pos hb (N + m))
        (Nat.cast_pos.mpr (N + m).factorial_pos)).le
  set D : ℝ := ∑ k ∈ Finset.range N, |c k|
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_id.const_mul_atTop hcN_pos).atTop_add (tendsto_const_nhds (x := -D)))
  filter_upwards [eventually_ge_atTop (max 1 (D / c N + 1))] with z hz
  have hz1 : 1 ≤ z := (le_max_left _ _).trans hz
  have hzD : D / c N + 1 ≤ z := (le_max_right _ _).trans hz
  have hlin_nonneg : 0 ≤ c N * z - D := by
    have := (div_lt_iff₀ hcN_pos).mp (by linarith : D / c N < z); linarith
  have hsum : HasSum (fun n : ℕ ↦ c n * z ^ n) ((-1 : ℝ) ^ N * kummerM a b z) := by
    simpa only [c, mul_assoc] using (hasSum_kummerM_of_pos a hb z).mul_left ((-1 : ℝ) ^ N)
  have htail : HasSum (fun m : ℕ ↦ c (N + m) * z ^ (N + m))
      ((-1 : ℝ) ^ N * kummerM a b z - ∑ k ∈ Finset.range N, c k * z ^ k) := by
    simpa only [Nat.add_comm N] using (hasSum_nat_add_iff' N).mpr hsum
  have h0_le_tail : c N * z ^ N ≤
      (-1 : ℝ) ^ N * kummerM a b z - ∑ k ∈ Finset.range N, c k * z ^ k := by
    have h := sum_le_hasSum ({0} : Finset ℕ)
      (fun m _ ↦ mul_nonneg (hc_tail_nonneg m) (pow_nonneg (by linarith [hz1]) _)) htail
    simpa using h
  have hhead_bound : -(D * z ^ (N - 1)) ≤ ∑ k ∈ Finset.range N, c k * z ^ k := by
    have habs : |∑ k ∈ Finset.range N, c k * z ^ k| ≤ D * z ^ (N - 1) := by
      calc |∑ k ∈ Finset.range N, c k * z ^ k|
          ≤ ∑ k ∈ Finset.range N, |c k * z ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range N, |c k| * z ^ k :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [abs_mul, abs_of_nonneg (a := z ^ k) (pow_nonneg (by linarith [hz1]) k)]
        _ ≤ ∑ k ∈ Finset.range N, |c k| * z ^ (N - 1) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hz1 (by have := Finset.mem_range.mp hk; omega)) (abs_nonneg _)
        _ = D * z ^ (N - 1) := (Finset.sum_mul _ _ _).symm
    linarith [neg_abs_le (∑ k ∈ Finset.range N, c k * z ^ k)]
  have hzN : z ^ N = z * z ^ (N - 1) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
  change c N * z + -D ≤ (-1 : ℝ) ^ N * kummerM a b z
  calc c N * z + -D
      = (c N * z - D) * 1 := by ring
    _ ≤ (c N * z - D) * z ^ (N - 1) :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hz1) hlin_nonneg
    _ = c N * z ^ N - D * z ^ (N - 1) := by rw [hzN]; ring
    _ ≤ (-1 : ℝ) ^ N * kummerM a b z := by linarith

private lemma exists_kummerM_root_Ioo_zero {a₁ a₂ b r₀ : ℝ} (hb : 0 < b) (hr₀ : 0 < r₀)
    (ha_lt : a₂ < a₁) (hu0 : kummerM a₁ b r₀ = 0)
    (hu_pos : ∀ z ∈ Ioo 0 r₀, 0 < kummerM a₁ b z)
    (hdu_neg : deriv (kummerM a₁ b) r₀ < 0) :
    ∃ s ∈ Ioo 0 r₀, kummerM a₂ b s = 0 := by
  have hb' := add_natCast_ne_zero_of_pos' hb
  by_contra hno
  push Not at hno
  have hv_pos : ∀ z ∈ Ioo 0 r₀, 0 < kummerM a₂ b z := fun z hz ↦ by
    by_contra hv_le; push Not at hv_le
    obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_Icc' hz.1.le
      (continuous_kummerM a₂ hb').continuousOn ⟨hv_le, by simp⟩
    have hc_pos : 0 < c := lt_of_le_of_ne hcIcc.1 fun h0 ↦ by subst h0; simp at hc0
    exact hno c ⟨hc_pos, hcIcc.2.trans_lt hz.2⟩ hc0
  have hv_r₀_nonneg : 0 ≤ kummerM a₂ b r₀ := by
    refine ge_of_tendsto
      (((continuous_kummerM a₂ hb').tendsto r₀).mono_left (nhdsWithin_le_nhds (s := Iio r₀))) ?_
    filter_upwards [Ioo_mem_nhdsLT hr₀] with z hz using (hv_pos z hz).le
  have hgreen := kummerM_green_identity a₁ a₂ hb hr₀
  rw [hu0, zero_mul, sub_zero] at hgreen
  have hlhs_le : r₀ ^ b * exp (-r₀) * (deriv (kummerM a₁ b) r₀ * kummerM a₂ b r₀) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos (rpow_pos_of_pos hr₀ b) (exp_pos _)).le
      (mul_nonpos_of_nonpos_of_nonneg hdu_neg.le hv_r₀_nonneg)
  have hint_pos := intervalIntegral_pos_of_pos_Ioo hr₀
    (intervalIntegrable_kummerM_weight a₁ a₂ hb le_rfl hr₀.le)
    (fun z hz ↦ mul_pos (mul_pos (mul_pos (rpow_pos_of_pos hz.1 _) (exp_pos _))
      (hu_pos z hz)) (hv_pos z hz))
  linarith [mul_pos (sub_pos.mpr ha_lt) hint_pos]

private lemma exists_kummerM_root_Ioo_consecutive {a₁ a₂ b r₁ r₂ σ₁ : ℝ} (hb : 0 < b)
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (ha_lt : a₂ < a₁)
    (hu₁ : kummerM a₁ b r₁ = 0) (hu₂ : kummerM a₁ b r₂ = 0)
    (hu_pos : ∀ z ∈ Ioo r₁ r₂, 0 < σ₁ * kummerM a₁ b z)
    (hdu₁_pos : 0 < σ₁ * deriv (kummerM a₁ b) r₁)
    (hdu₂_neg : σ₁ * deriv (kummerM a₁ b) r₂ < 0) :
    ∃ s ∈ Ioo r₁ r₂, kummerM a₂ b s = 0 := by
  have hb' := add_natCast_ne_zero_of_pos' hb
  by_contra hno
  push Not at hno
  set z_mid : ℝ := (r₁ + r₂) / 2
  have hz_mid : z_mid ∈ Ioo r₁ r₂ := ⟨by dsimp [z_mid]; linarith, by dsimp [z_mid]; linarith⟩
  let σ₂ : ℝ := if 0 < kummerM a₂ b z_mid then 1 else -1
  have hmid_pos : 0 < σ₂ * kummerM a₂ b z_mid := by
    dsimp only [σ₂]; split_ifs with h
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp h) (hno z_mid hz_mid)]
  have hσ_ne : σ₂ ≠ 0 := by dsimp [σ₂]; split_ifs <;> norm_num
  have hv_pos : ∀ z ∈ Ioo r₁ r₂, 0 < σ₂ * kummerM a₂ b z := fun z hz ↦ by
    by_contra hv_le; push Not at hv_le
    rcases le_total z z_mid with hle | hge
    · obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_Icc hle
        (continuous_const.mul (continuous_kummerM a₂ hb')).continuousOn ⟨hv_le, hmid_pos.le⟩
      exact hno c ⟨hz.1.trans_le hcIcc.1, hcIcc.2.trans_lt hz_mid.2⟩
        ((mul_eq_zero.mp hc0).resolve_left hσ_ne)
    · obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_Icc' hge
        (continuous_const.mul (continuous_kummerM a₂ hb')).continuousOn ⟨hv_le, hmid_pos.le⟩
      exact hno c ⟨hz_mid.1.trans_le hcIcc.1, hcIcc.2.trans_lt hz.2⟩
        ((mul_eq_zero.mp hc0).resolve_left hσ_ne)
  have hv₁_nonneg : 0 ≤ σ₂ * kummerM a₂ b r₁ := by
    refine ge_of_tendsto ((((continuous_kummerM a₂ hb').const_mul σ₂).tendsto r₁).mono_left
      (nhdsWithin_le_nhds (s := Ioi r₁))) ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with z hz using (hv_pos z hz).le
  have hv₂_nonneg : 0 ≤ σ₂ * kummerM a₂ b r₂ := by
    refine ge_of_tendsto ((((continuous_kummerM a₂ hb').const_mul σ₂).tendsto r₂).mono_left
      (nhdsWithin_le_nhds (s := Iio r₂))) ?_
    filter_upwards [Ioo_mem_nhdsLT hr] with z hz using (hv_pos z hz).le
  have hgreen := kummerM_green_identity_Icc a₁ a₂ hb hr₁.le hr.le
  simp only [hu₁, hu₂, zero_mul, sub_zero] at hgreen
  have ht2 :
      r₂ ^ b * exp (-r₂) * ((σ₁ * deriv (kummerM a₁ b) r₂) * (σ₂ * kummerM a₂ b r₂)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos (rpow_pos_of_pos (hr₁.trans hr) b) (exp_pos _)).le
      (mul_nonpos_of_nonpos_of_nonneg hdu₂_neg.le hv₂_nonneg)
  have ht1 :
      0 ≤ r₁ ^ b * exp (-r₁) * ((σ₁ * deriv (kummerM a₁ b) r₁) * (σ₂ * kummerM a₂ b r₁)) :=
    mul_nonneg (mul_pos (rpow_pos_of_pos hr₁ b) (exp_pos _)).le
      (mul_nonneg hdu₁_pos.le hv₁_nonneg)
  have hint_pos := intervalIntegral_pos_of_pos_Ioo hr
    (((intervalIntegrable_kummerM_weight a₁ a₂ hb hr₁.le hr.le).const_mul (σ₁ * σ₂)).congr
      fun z _ ↦ by ring)
    (fun z hz ↦ mul_pos (mul_pos (mul_pos (rpow_pos_of_pos (hr₁.trans hz.1) _) (exp_pos _))
      (hu_pos z hz)) (hv_pos z hz))
  have hint_eq : ∫ z in r₁..r₂,
      z ^ (b - 1) * exp (-z) * (σ₁ * kummerM a₁ b z) * (σ₂ * kummerM a₂ b z) =
      σ₁ * σ₂ * ∫ z in r₁..r₂, z ^ (b - 1) * exp (-z) * kummerM a₁ b z * kummerM a₂ b z := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z _ ↦ by ring
  have hrhs_pos : 0 < (a₁ - a₂) * (σ₁ * σ₂ * ∫ z in r₁..r₂,
      z ^ (b - 1) * exp (-z) * kummerM a₁ b z * kummerM a₂ b z) := by
    rw [← hint_eq]; exact mul_pos (sub_pos.mpr ha_lt) hint_pos
  have hcomb : (a₁ - a₂) * (σ₁ * σ₂ * ∫ z in r₁..r₂,
      z ^ (b - 1) * exp (-z) * kummerM a₁ b z * kummerM a₂ b z) =
      r₂ ^ b * exp (-r₂) * ((σ₁ * deriv (kummerM a₁ b) r₂) * (σ₂ * kummerM a₂ b r₂)) -
        r₁ ^ b * exp (-r₁) * ((σ₁ * deriv (kummerM a₁ b) r₁) * (σ₂ * kummerM a₂ b r₁)) := by
    linear_combination -σ₁ * σ₂ * hgreen
  linarith

/-- **Exact positive spatial root count**: for all `a b : ℝ` with `0 < b`,
`Set.ncard {z : ℝ | 0 < z ∧ Real.kummerM a b z = 0} = Nat.ceil (-a)`. -/
theorem ncard_posZeros_kummerM (a : ℝ) {b : ℝ} (hb : 0 < b) :
    {z : ℝ | 0 < z ∧ kummerM a b z = 0}.ncard = ⌈-a⌉₊ := by
  suffices hmain : ∀ N : ℕ, ∀ a : ℝ, ⌈-a⌉₊ = N →
      {z : ℝ | 0 < z ∧ kummerM a b z = 0}.ncard = N from hmain ⌈-a⌉₊ a rfl
  intro N
  induction N with
  | zero =>
    intro a hN
    exact Nat.eq_zero_of_le_zero (hN ▸ ncard_posZeros_kummerM_le a hb)
  | succ M ih =>
    intro a hN
    have hN1 : 1 ≤ M + 1 := by omega
    have ha_ge : -((M + 1 : ℕ) : ℝ) ≤ a := by
      have := Nat.le_ceil (-a); rw [hN] at this; linarith
    have ha_lt : a < -(((M + 1 : ℕ) : ℝ) - 1) :=
      (lt_neg_sub_one_iff_le_ceil hN1 a).mpr (by omega)
    have hK_le : {z : ℝ | 0 < z ∧ kummerM a b z = 0}.ncard ≤ M + 1 :=
      hN ▸ ncard_posZeros_kummerM_le a hb
    have hK_ne :
        ∀ K : ℕ, K = {z : ℝ | 0 < z ∧ kummerM a b z = 0}.ncard → K % 2 = (M + 1) % 2 := by
      intro K hK
      have hev1 := eventually_atTop_sign_kummerM a hb
      rw [← hK] at hev1
      have hev2 :=
        (tendsto_neg_one_pow_mul_kummerM_atTop hN1 ha_ge ha_lt hb).eventually_gt_atTop 0
      obtain ⟨z, hz1, hz2⟩ := (hev1.and hev2).exists
      by_contra hmod
      have hneg_pow : (-1 : ℝ) ^ K = -((-1 : ℝ) ^ (M + 1)) := by
        rcases Nat.even_or_odd K with hKe | hKo <;> rcases Nat.even_or_odd (M + 1) with hMe | hMo
        · rw [Nat.even_iff] at hKe hMe; omega
        · rw [hKe.neg_one_pow, hMo.neg_one_pow]; norm_num
        · rw [hKo.neg_one_pow, hMe.neg_one_pow]
        · rw [Nat.odd_iff] at hKo hMo; omega
      rw [hneg_pow] at hz1; linarith
    rcases Nat.eq_zero_or_pos M with rfl | hM_pos
    · have hparity := hK_ne _ rfl; omega
    · have ihM := ih (-(M : ℝ)) (by simp)
      have hfinM := finite_posZeros_kummerM (-(M : ℝ)) hb
      let ZM := hfinM.toFinset
      have hZM_card : ZM.card = M := by rw [← Set.ncard_eq_toFinset_card _ hfinM, ihM]
      have hZM_pos : 0 < ZM.card := hZM_card ▸ hM_pos
      let r := ZM.orderEmbOfFin rfl
      have hr_mem : ∀ i : Fin ZM.card, 0 < r i ∧ kummerM (-(M : ℝ)) b (r i) = 0 := fun i ↦
        hfinM.mem_toFinset.mp (ZM.orderEmbOfFin_mem rfl i)
      have ha_lt_M : a < -(M : ℝ) := by push_cast at ha_lt; linarith
      have hsignM := kummerM_posZeros_orderEmb_sign (-(M : ℝ)) hb
      have hexists_fin : ∀ i : Fin ZM.card, ∃ s : ℝ,
          (if hi : i.val = 0 then s ∈ Ioo 0 (r i)
           else s ∈ Ioo (r ⟨i.val - 1, by omega⟩) (r i)) ∧ kummerM a b s = 0 := fun i ↦ by
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte]
          rw [show i = ⟨0, hZM_pos⟩ from Fin.ext hi]
          have hs0 := (hsignM 0 hZM_pos).1
          rw [zero_add, pow_one] at hs0
          refine exists_kummerM_root_Ioo_zero hb (hr_mem ⟨0, hZM_pos⟩).1 ha_lt_M
            (hr_mem ⟨0, hZM_pos⟩).2 (fun z hz ↦ kummerM_pos_before_first_posZero _ hb hz.1.le
              fun w hw hw0 ↦ ?_) (by linarith)
          obtain ⟨l, hl⟩ :=
            (ZM.orderIsoOfFin rfl).surjective ⟨w, hfinM.mem_toFinset.mpr ⟨hw, hw0⟩⟩
          have hrl : w = r l := (congrArg Subtype.val hl).symm
          rw [hrl]
          exact hz.2.trans_le (r.monotone (Fin.mk_le_mk.mpr (Nat.zero_le l.val)))
        · simp only [hi, ↓reduceDIte]
          have hj_lt : i.val - 1 < ZM.card := by omega
          have hj1_lt : (i.val - 1) + 1 < ZM.card := by omega
          rw [show i = ⟨(i.val - 1) + 1, hj1_lt⟩ from Fin.ext (by simp; omega)]
          have hsj := hsignM (i.val - 1) hj_lt
          have hsj1 := (hsignM ((i.val - 1) + 1) hj1_lt).1
          rw [pow_succ (-1 : ℝ) ((i.val - 1) + 1)] at hsj1
          refine exists_kummerM_root_Ioo_consecutive hb (hr_mem ⟨i.val - 1, hj_lt⟩).1
            (r.strictMono (show (⟨i.val - 1, hj_lt⟩ : Fin ZM.card) < ⟨(i.val - 1) +
                1, hj1_lt⟩ by simp))
            ha_lt_M (hr_mem ⟨i.val - 1, hj_lt⟩).2 (hr_mem ⟨(i.val - 1) + 1, hj1_lt⟩).2
            (fun z hz ↦ hsj.2 z hz.1 fun l hl ↦ hz.2.trans_le
              (r.monotone (Fin.mk_le_mk.mpr (by omega))))
            hsj.1 (by linarith)
      choose s hs_mem hs_root using hexists_fin
      have hs_pos : ∀ i : Fin ZM.card, 0 < s i := fun i ↦ by
        have hm := hs_mem i
        by_cases hi : i.val = 0 <;> simp only [hi, ↓reduceDIte] at hm
        · exact hm.1
        · exact (hr_mem ⟨i.val - 1, by omega⟩).1.trans hm.1
      have hs_strict : StrictMono s := fun i₁ i₂ hlt ↦ by
        have hm₁ := hs_mem i₁; have hm₂ := hs_mem i₂
        have hi₂ : i₂.val ≠ 0 := by have : i₁.val < i₂.val := hlt; omega
        simp only [hi₂, ↓reduceDIte] at hm₂
        have h_upper₁ : s i₁ < r i₁ := by
          by_cases hi₁ : i₁.val = 0 <;> simp only [hi₁, ↓reduceDIte] at hm₁ <;> exact hm₁.2
        exact (h_upper₁.trans_le
          (r.monotone (Fin.mk_le_mk.mpr (by have : i₁.val < i₂.val := hlt; omega)))).trans hm₂.1
      have hM_le : M ≤ {z : ℝ | 0 < z ∧ kummerM a b z = 0}.ncard := by
        calc M = ZM.card := hZM_card.symm
          _ = (univ : Set (Fin ZM.card)).ncard := by simp
          _ = (range s).ncard := by
              rw [← image_univ, Set.ncard_image_of_injective _ hs_strict.injective]
          _ ≤ {z : ℝ | 0 < z ∧ kummerM a b z = 0}.ncard :=
              Set.ncard_le_ncard (by rintro _ ⟨i, rfl⟩; exact ⟨hs_pos i, hs_root i⟩)
                (finite_posZeros_kummerM a hb)
      have hparity := hK_ne _ rfl
      omega

/-! ### 3. Ordered Positive Root Branches `Real.kummerPosRoot` and `b`-Monotonicity -/

/-- The `m`-th positive spatial root (`1`-indexed) of `z ↦ Real.kummerM a b z` for `1 ≤ m`,
`a < -((m : ℝ) - 1)`, and `0 < b` (taking the default value `0` outside this domain). -/
def kummerPosRoot (a b : ℝ) (m : ℕ) : ℝ :=
  if h : 1 ≤ m ∧ a < -((m : ℝ) - 1) ∧ 0 < b then
    ((finite_posZeros_kummerM a h.2.2).toFinset.orderEmbOfFin rfl)
      ⟨m - 1, by
        rw [← Set.ncard_eq_toFinset_card _ (finite_posZeros_kummerM a h.2.2),
          ncard_posZeros_kummerM a h.2.2]
        exact Nat.lt_ceil.mpr (by rw [Nat.cast_sub h.1]; push_cast; linarith [h.2.1])⟩
  else 0

/-- Definitional unfolding of `Real.kummerPosRoot`. -/
theorem kummerPosRoot_def (a b : ℝ) (m : ℕ) :
    kummerPosRoot a b m =
      if h : 1 ≤ m ∧ a < -((m : ℝ) - 1) ∧ 0 < b then
        ((finite_posZeros_kummerM a h.2.2).toFinset.orderEmbOfFin rfl)
          ⟨m - 1, by
            rw [← Set.ncard_eq_toFinset_card _ (finite_posZeros_kummerM a h.2.2),
              ncard_posZeros_kummerM a h.2.2]
            exact Nat.lt_ceil.mpr (by rw [Nat.cast_sub h.1]; push_cast; linarith [h.2.1])⟩
      else 0 := by
  rw [kummerPosRoot]

/-- Strict positivity `0 < Real.kummerPosRoot a b m` for `1 ≤ m`, `a < -((m : ℝ) - 1)`,
and `0 < b`. -/
theorem kummerPosRoot_pos {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : a < -((m : ℝ) - 1)) (hb : 0 < b) :
    0 < kummerPosRoot a b m := by
  have h : 1 ≤ m ∧ a < -((m : ℝ) - 1) ∧ 0 < b := ⟨hm, ha, hb⟩
  rw [kummerPosRoot_def, dite_eq_left_of_eq_true (eq_true h)]
  exact ((finite_posZeros_kummerM a hb).mem_toFinset.mp
    (Finset.orderEmbOfFin_mem _ rfl _)).1

/-- Root evaluation: `Real.kummerM a b (Real.kummerPosRoot a b m) = 0` for `1 ≤ m`,
`a < -((m : ℝ) - 1)`, and `0 < b`. -/
@[grind =]
theorem kummerM_kummerPosRoot {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : a < -((m : ℝ) - 1))
    (hb : 0 < b) :
    kummerM a b (kummerPosRoot a b m) = 0 := by
  have h : 1 ≤ m ∧ a < -((m : ℝ) - 1) ∧ 0 < b := ⟨hm, ha, hb⟩
  rw [kummerPosRoot_def, dite_eq_left_of_eq_true (eq_true h)]
  exact ((finite_posZeros_kummerM a hb).mem_toFinset.mp
    (Finset.orderEmbOfFin_mem _ rfl _)).2

/-- Simplicity of `Real.kummerPosRoot a b m`:
`deriv (Real.kummerM a b) (kummerPosRoot a b m) ≠ 0` for `1 ≤ m`, `a < -((m : ℝ) - 1)`,
and `0 < b`. -/
theorem deriv_kummerM_kummerPosRoot_ne_zero {a b : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (ha : a < -((m : ℝ) - 1)) (hb : 0 < b) :
    deriv (kummerM a b) (kummerPosRoot a b m) ≠ 0 :=
  deriv_kummerM_ne_zero_of_eq_zero hb (kummerPosRoot_pos hm ha hb) (kummerM_kummerPosRoot hm ha hb)

/-- Alternating sign of the spatial derivative at `Real.kummerPosRoot a b m`:
`0 < (-1)^m * deriv (Real.kummerM a b) (Real.kummerPosRoot a b m)`. -/
theorem sign_deriv_kummerM_kummerPosRoot {a b : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (ha : a < -((m : ℝ) - 1)) (hb : 0 < b) :
    0 < (-1 : ℝ) ^ m * deriv (kummerM a b) (kummerPosRoot a b m) := by
  have h : 1 ≤ m ∧ a < -((m : ℝ) - 1) ∧ 0 < b := ⟨hm, ha, hb⟩
  rw [kummerPosRoot_def, dite_eq_left_of_eq_true (eq_true h)]
  have hlt : m - 1 < (finite_posZeros_kummerM a hb).toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_posZeros_kummerM a hb), ncard_posZeros_kummerM a hb]
    have := (lt_neg_sub_one_iff_le_ceil hm a).mp ha; omega
  have hs := (kummerM_posZeros_orderEmb_sign a hb (m - 1) hlt).1
  rwa [show m - 1 + 1 = m by omega] at hs

/-- Strict monotonicity of `m ↦ Real.kummerPosRoot a b m` across admissible root indices:
if `1 ≤ m₁ < m₂`, `a < -((m₂ : ℝ) - 1)`, and `0 < b`, then
`Real.kummerPosRoot a b m₁ < Real.kummerPosRoot a b m₂`. -/
theorem kummerPosRoot_strictMono_index {a b : ℝ} {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hlt : m₁ < m₂)
    (ha : a < -((m₂ : ℝ) - 1)) (hb : 0 < b) :
    kummerPosRoot a b m₁ < kummerPosRoot a b m₂ := by
  have ha₁ : a < -((m₁ : ℝ) - 1) := by have : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hlt; linarith
  have h₁ : 1 ≤ m₁ ∧ a < -((m₁ : ℝ) - 1) ∧ 0 < b := ⟨hm₁, ha₁, hb⟩
  have h₂ : 1 ≤ m₂ ∧ a < -((m₂ : ℝ) - 1) ∧ 0 < b := ⟨by omega, ha, hb⟩
  rw [kummerPosRoot_def, dite_eq_left_of_eq_true (eq_true h₁),
    kummerPosRoot_def, dite_eq_left_of_eq_true (eq_true h₂)]
  exact ((finite_posZeros_kummerM a hb).toFinset.orderEmbOfFin rfl).strictMono
    (Fin.mk_lt_mk.mpr (by omega))

/-- Exhaustive characterization of all positive spatial roots of `Real.kummerM a b` (`0 < b`):
for `0 < z`, `Real.kummerM a b z = 0` if and only if
`∃ m : ℕ, 1 ≤ m ∧ a < -((m : ℝ) - 1) ∧ z = Real.kummerPosRoot a b m`. -/
theorem kummerM_eq_zero_iff_exists_kummerPosRoot (a : ℝ) {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    kummerM a b z = 0 ↔ ∃ m : ℕ, 1 ≤ m ∧ a < -((m : ℝ) - 1) ∧ z = kummerPosRoot a b m := by
  refine ⟨fun hroot ↦ ?_, fun ⟨m, hm, ha, hzr⟩ ↦ hzr ▸ kummerM_kummerPosRoot hm ha hb⟩
  have hfin := finite_posZeros_kummerM a hb
  obtain ⟨i, hi⟩ :=
    (hfin.toFinset.orderIsoOfFin rfl).surjective ⟨z, hfin.mem_toFinset.mpr ⟨hz, hroot⟩⟩
  have hcard : hfin.toFinset.card = ⌈-a⌉₊ := by
    rw [← Set.ncard_eq_toFinset_card _ hfin, ncard_posZeros_kummerM a hb]
  have ha_lt : a < -(((i.val + 1 : ℕ) : ℝ) - 1) :=
    (lt_neg_sub_one_iff_le_ceil (by omega) a).mpr (by omega)
  refine ⟨i.val + 1, by omega, ha_lt, ?_⟩
  have h : 1 ≤ i.val + 1 ∧ a < -(((i.val + 1 : ℕ) : ℝ) - 1) ∧ 0 < b := ⟨by omega, ha_lt, hb⟩
  rw [kummerPosRoot_def, dite_eq_left_of_eq_true (eq_true h)]
  simpa using (congrArg Subtype.val hi).symm

/-- Uniqueness characterization of `Real.kummerPosRoot`: any strictly increasing enumeration of the
`⌈-a⌉₊` positive spatial zeros of `Real.kummerM a b` (`0 < b`) coincides with `kummerPosRoot`. -/
theorem eq_kummerPosRoot_of_strictMono {a b : ℝ} (hb : 0 < b) {f : ℕ → ℝ}
    (hf_mono : ∀ {m₁ m₂ : ℕ}, 1 ≤ m₁ → m₁ < m₂ → m₂ ≤ ⌈-a⌉₊ → f m₁ < f m₂)
    (hf_mem : ∀ {m : ℕ}, 1 ≤ m → m ≤ ⌈-a⌉₊ → 0 < f m ∧ kummerM a b (f m) = 0)
    {m : ℕ} (hm : 1 ≤ m) (ha : a < -((m : ℝ) - 1)) :
    f m = kummerPosRoot a b m := by
  have hmN : m ≤ ⌈-a⌉₊ := (lt_neg_sub_one_iff_le_ceil hm a).mp ha
  have hfin := finite_posZeros_kummerM a hb
  let Z := hfin.toFinset
  have hZcard : Z.card = ⌈-a⌉₊ := by
    rw [← Set.ncard_eq_toFinset_card _ hfin, ncard_posZeros_kummerM a hb]
  let g : Fin Z.card ↪o ℝ :=
    OrderEmbedding.ofStrictMono (fun i : Fin Z.card ↦ f (i.val + 1)) fun i₁ i₂ hlt ↦
      hf_mono (by omega) (by have : i₁.val < i₂.val := hlt; omega) (by omega)
  have hg_range : Set.range g = (Z : Set ℝ) := by
    have hsub : Set.range g ⊆ (Z : Set ℝ) := by
      rintro _ ⟨i, rfl⟩
      exact Finset.mem_coe.mpr (hfin.mem_toFinset.mpr (hf_mem (by omega) (by omega)))
    have hfin_range : (Set.range g).Finite := Set.finite_range g
    have heq_fin : hfin_range.toFinset = Z :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ Finset.mem_coe.mp (hsub (hfin_range.mem_toFinset.mp hx)))
        (by rw [← Set.ncard_eq_toFinset_card _ hfin_range, ← image_univ,
          Set.ncard_image_of_injective _ g.injective, Set.ncard_univ, Nat.card_fin])
    rw [← hfin_range.coe_toFinset, heq_fin]
  have heq : g = Z.orderEmbOfFin rfl :=
    OrderEmbedding.eq_of_range_eq (by rw [hg_range, Finset.range_orderEmbOfFin])
  have h_eval : f ((⟨m - 1, by omega⟩ : Fin Z.card).val + 1) =
      (Z.orderEmbOfFin rfl) ⟨m - 1, by omega⟩ :=
    congrFun (congrArg DFunLike.coe heq) ⟨m - 1, by omega⟩
  rw [Fin.val_mk, show m - 1 + 1 = m by omega] at h_eval
  have h : 1 ≤ m ∧ a < -((m : ℝ) - 1) ∧ 0 < b := ⟨hm, ha, hb⟩
  rw [h_eval, kummerPosRoot_def, dite_eq_left_of_eq_true (eq_true h)]

/-- Strict positivity of `Real.kummerM a b z` to the left of the first positive spatial root:
for `a < 0`, `0 < b`, and `0 ≤ z < Real.kummerPosRoot a b 1`, `0 < Real.kummerM a b z`. -/
theorem kummerM_pos_of_lt_kummerPosRoot_one {a b z : ℝ} (ha : a < 0) (hb : 0 < b)
    (hz0 : 0 ≤ z) (hz : z < kummerPosRoot a b 1) :
    0 < kummerM a b z := by
  have ha1 : a < -(((1 : ℕ) : ℝ) - 1) := by simpa using ha
  have hadm : 1 ≤ 1 ∧ a < -(((1 : ℕ) : ℝ) - 1) ∧ 0 < b := ⟨le_rfl, ha1, hb⟩
  refine kummerM_pos_before_first_posZero a hb hz0 fun w hw hw0 ↦ hz.trans_le ?_
  rw [kummerPosRoot_def, dite_eq_left_of_eq_true (eq_true hadm)]
  have hfin := finite_posZeros_kummerM a hb
  obtain ⟨l, hl⟩ :=
    (hfin.toFinset.orderIsoOfFin rfl).surjective ⟨w, hfin.mem_toFinset.mpr ⟨hw, hw0⟩⟩
  have hrl : w = (hfin.toFinset.orderEmbOfFin rfl) l := (congrArg Subtype.val hl).symm
  rw [hrl]
  exact (hfin.toFinset.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (Nat.zero_le l.val))

/-- Strict monotonicity of the first positive spatial root `Real.kummerPosRoot a b 1` with respect
to the middle parameter `b > 0` whenever `a < 0`. -/
theorem kummerPosRoot_one_strictMono_right {a b b' : ℝ} (ha : a < 0) (hb : 0 < b)
    (hbb' : b < b') :
    kummerPosRoot a b 1 < kummerPosRoot a b' 1 := by
  have hb' : 0 < b' := hb.trans hbb'
  have hq : 0 < b' - b := sub_pos.mpr hbb'
  have ha1 : a < -(((1 : ℕ) : ℝ) - 1) := by simpa using ha
  set z' : ℝ := kummerPosRoot a b' 1
  have hz'_pos : 0 < z' := kummerPosRoot_pos le_rfl ha1 hb'
  have hz'_root : kummerM a b' z' = 0 := kummerM_kummerPosRoot le_rfl ha1 hb'
  by_contra hnot
  push Not at hnot
  have hM_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < kummerM a b (t * z') := fun t ht ↦
    kummerM_pos_of_lt_kummerPosRoot_one ha hb (mul_pos ht.1 hz'_pos).le
      ((mul_lt_of_lt_one_left hz'_pos ht.2).trans_le hnot)
  have hw_int : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (b - 1) * (1 - t) ^ (b' - b - 1) * kummerM a b (t * z'))
      volume 0 1 :=
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hb hq).mul_continuousOn
      (show Continuous (fun t : ℝ ↦ kummerM a b (t * z')) from
        (continuous_kummerM a (add_natCast_ne_zero_of_pos' hb)).comp
          (continuous_id.mul continuous_const)).continuousOn
  have hint_pos := intervalIntegral_pos_of_pos_Ioo zero_lt_one hw_int fun t ht ↦
    mul_pos (mul_pos (rpow_pos_of_pos ht.1 _) (rpow_pos_of_pos (sub_pos.mpr ht.2) _)) (hM_pos t ht)
  have hpref_pos : 0 < Gamma b' / (Gamma b * Gamma (b' - b)) :=
    div_pos (Gamma_pos_of_pos hb') (mul_pos (Gamma_pos_of_pos hb) (Gamma_pos_of_pos hq))
  have hkosh := kummerM_eq_beta_integral_middle a hb hbb' z'
  rw [hz'_root] at hkosh
  linarith [mul_pos hpref_pos hint_pos]

/-- Explicit linear-polynomial root witness: for `0 < b`, `Real.kummerPosRoot (-1) b 1 = b`. -/
@[simp, grind =]
theorem kummerPosRoot_neg_one {b : ℝ} (hb : 0 < b) :
    kummerPosRoot (-1) b 1 = b := by
  have hroot : kummerM (-1) b b = 0 := by
    rw [kummerM_neg_one b hb.ne' b, div_self hb.ne', sub_self]
  obtain ⟨m, hm1, ha_lt, hbm⟩ := (kummerM_eq_zero_iff_exists_kummerPosRoot (-1) hb hb).mp hroot
  have hm_lt : m < 2 := Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
  rw [← (show m = 1 by omega), ← hbm]

end Real
