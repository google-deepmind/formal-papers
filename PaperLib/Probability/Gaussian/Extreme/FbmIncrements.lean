/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
public import PaperLib.Probability.StochasticProcess.TwoSidedFbm
public import TauCeti.Topology.MetricSpace.Holder

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification

/-!
# Stationary Increments, Signed Scaling, and Grid Laws for Two-Sided Fractional Brownian Motion

This module extends `ProbabilityTheory.IsTwoSidedFBM`
(`PaperLib.Probability.StochasticProcess.TwoSidedFbm`) with index-$\alpha$ ($\alpha = 2 H$)
marginal and increment laws, all-order absolute increment moments, signed time-scaling invariance
(`c ≠ 0`), stationarity of increments (`shift_sub`), i.i.d. forward grid increments at Brownian
index $H = 1 / 2$, and Kolmogorov–Chentsov existence of an everywhere-continuous, origin-pinned,
locally $\gamma$-Hölder ($0 < \gamma < H$) realization on $\mathbb{R}^{\mathbb{R}}$ under standard
Lean axioms.

## Main results

* `ProbabilityTheory.twoSidedFbmCov_div_two`: index-$\alpha$ evaluation formula
  `twoSidedFbmCov (α / 2) t s = (1 / 2) * (|t| ^ α + |s| ^ α - |t - s| ^ α)`.
* `ProbabilityTheory.IsTwoSidedFBM.variance_eval_div_two`,
  `ProbabilityTheory.IsTwoSidedFBM.hasLaw_eval_div_two`,
  `ProbabilityTheory.IsTwoSidedFBM.hasLaw_sub_div_two`: marginal variance, marginal
  Gaussian law, and increment Gaussian law under index parameterization `H = α / 2`.
* `ProbabilityTheory.IsTwoSidedFBM.integral_abs_sub_rpow`: all-order absolute increment
  moments `∫ ω, |B t ω - B s ω| ^ p ∂P = stdGaussianAbsMoment p * |t - s| ^ (p * H)`.
* `ProbabilityTheory.IsTwoSidedFBM.scale_ne_zero`,
  `ProbabilityTheory.IsTwoSidedFBM.shift_sub`: signed nonzero scale self-similarity
  (`c ≠ 0`) and stationarity of increments (`(t, ω) ↦ B (t + t₀) ω - B t₀ ω`).
* `ProbabilityTheory.IsTwoSidedFBM.hasLaw_grid_increment_of_half`,
  `ProbabilityTheory.IsTwoSidedFBM.iIndepFun_grid_increments_of_half`: Gaussian law and
  mutual independence of forward grid increments at `H = 1 / 2`.
* `ProbabilityTheory.exists_locallyHolder_isTwoSidedFBM`: existence of an
  everywhere-continuous, origin-pinned (`B 0 ω = 0`), locally `γ`-Hölder (`0 < γ < H`) realization
  on `ℝ → ℝ` for `0 < H ≤ 1`.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling, Vol. 99, Springer, Cham, 2021, doi:10.1007/978-3-030-61871-1,
  ISBN 978-3-030-61871-1.
* B. B. Mandelbrot and J. W. Van Ness, *Fractional Brownian motions, fractional noises and
  applications*, SIAM Rev. **10** (1968), 422–437.
* V. I. Piterbarg, *Asymptotic Methods in the Theory of Gaussian Processes and Fields*,
  Translations of Mathematical Monographs, Vol. 148, Amer. Math. Soc., 1996, ISBN 0-8218-0423-5.
* Krzysztof Bisewski, Grigori Jasnovidov, *On the speed of convergence of Piterbarg constants*,
  arXiv:2209.13972 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-- Index-`α` (`H = α / 2`) evaluation of `twoSidedFbmCov`:
`twoSidedFbmCov (α / 2) t s = (1 / 2) * (|t| ^ α + |s| ^ α - |t - s| ^ α)`. -/
theorem twoSidedFbmCov_div_two (α t s : ℝ) :
    twoSidedFbmCov (α / 2) t s = (1 / 2 : ℝ) * (|t| ^ α + |s| ^ α - |t - s| ^ α) := by
  rw [twoSidedFbmCov_apply, mul_div_cancel₀ α two_ne_zero, abs_sub_comm]

private lemma integral_abs_rpow_gaussianReal_of_rpow {u α p : ℝ} (hu : 0 ≤ u) (hα : α ≠ 0)
    (hp : 0 < p) :
    ∫ z, |z| ^ p ∂gaussianReal 0 ((u ^ α).toNNReal) =
      stdGaussianAbsMoment p * u ^ (p * α / 2) := by
  set v : ℝ≥0 := (u ^ α).toNNReal
  have hv_coe : (v : ℝ) = u ^ α := Real.coe_toNNReal _ (Real.rpow_nonneg hu _)
  by_cases hv : v = 0
  · have hu0 : u = 0 := ((Real.rpow_eq_zero_iff_of_nonneg hu).mp (hv_coe.symm.trans
      (by simp [hv]))).1
    rw [hv, gaussianReal_zero_var, integral_dirac, abs_zero, Real.zero_rpow hp.ne', hu0,
      Real.zero_rpow (div_ne_zero (mul_ne_zero hp.ne' hα) two_ne_zero), mul_zero]
  · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
      rw [gaussianReal_map_const_mul]; congr 1
      · ring
      · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    have hpull : (fun x : ℝ ↦ |√(v : ℝ) * x| ^ p) =
        fun x : ℝ ↦ u ^ (p * α / 2) * |x| ^ p := funext fun x ↦ by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _)
        (abs_nonneg x), Real.sqrt_eq_rpow, ← Real.rpow_mul (NNReal.coe_nonneg v), hv_coe,
        ← Real.rpow_mul hu, show α * (1 / 2 * p) = p * α / 2 by ring]
    rw [hpull, integral_const_mul, ← stdGaussianAbsMoment_def, mul_comm]

namespace IsTwoSidedFBM

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H α : ℝ} {B : ℝ → Ω → ℝ} {P : Measure Ω}

/-- Marginal variance formula at Hurst parameter `α / 2` (`α ≠ 0`): `Var[B t; P] = |t| ^ α`. -/
theorem variance_eval_div_two (hB : IsTwoSidedFBM (α / 2) B P) (hα : α ≠ 0) (t : ℝ) :
    Var[B t; P] = |t| ^ α := by
  rw [hB.variance_eval (div_ne_zero hα two_ne_zero) t, mul_div_cancel₀ α two_ne_zero]

/-- Marginal Gaussian law at Hurst parameter `α / 2` (`α ≠ 0`):
`HasLaw (B t) (gaussianReal 0 ((|t| ^ α).toNNReal)) P`. -/
theorem hasLaw_eval_div_two (hB : IsTwoSidedFBM (α / 2) B P) (hα : α ≠ 0) (t : ℝ) :
    HasLaw (B t) (gaussianReal 0 ((|t| ^ α).toNNReal)) P := by
  simpa only [mul_div_cancel₀ α two_ne_zero] using hB.hasLaw_eval (div_ne_zero hα two_ne_zero) t

/-- Stationary Gaussian increment law at Hurst parameter `α / 2` (`α ≠ 0`):
`HasLaw (B t - B s) (gaussianReal 0 ((|t - s| ^ α).toNNReal)) P`. -/
theorem hasLaw_sub_div_two (hB : IsTwoSidedFBM (α / 2) B P) (hα : α ≠ 0) (t s : ℝ) :
    HasLaw (B t - B s) (gaussianReal 0 ((|t - s| ^ α).toNNReal)) P := by
  simpa only [mul_div_cancel₀ α two_ne_zero] using hB.hasLaw_sub (div_ne_zero hα two_ne_zero) s t

/-- All-order absolute increment moments of two-sided fractional Brownian motion: for `0 < p` and
`H ≠ 0`, `∫ ω, |B t ω - B s ω| ^ p ∂P = stdGaussianAbsMoment p * |t - s| ^ (p * H)`. -/
theorem integral_abs_sub_rpow (hB : IsTwoSidedFBM H B P) {p : ℝ} (hp : 0 < p) (hH : H ≠ 0)
    (t s : ℝ) :
    ∫ ω, |B t ω - B s ω| ^ p ∂P = stdGaussianAbsMoment p * |t - s| ^ (p * H) := by
  have h1 := ((hB.hasLaw_sub hH s t).integral_comp (f := fun z : ℝ ↦ |z| ^ p) (by fun_prop)).trans
    (integral_abs_rpow_gaussianReal_of_rpow (abs_nonneg _) (mul_ne_zero two_ne_zero hH) hp)
  simpa only [Function.comp_apply, Pi.sub_apply, show p * (2 * H) / 2 = p * H by ring] using h1

/-- **Signed scale self-similarity**: for any `c ≠ 0`, the rescaled process
`(t, ω) ↦ |c| ^ (-H) * B (c * t) ω` is a two-sided fractional Brownian motion with Hurst parameter
`H`. -/
theorem scale_ne_zero (hB : IsTwoSidedFBM H B P) {c : ℝ} (hc : c ≠ 0) :
    IsTwoSidedFBM H (fun t ω ↦ |c| ^ (-H) * B (c * t) ω) P := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hpos : 0 < -c := neg_pos.mpr hc_neg
    have hsc := hB.isTwoSidedFBM_neg.isTwoSidedFBM_scale hpos
    simpa only [abs_of_neg hc_neg, neg_mul, neg_neg] using hsc
  · simpa only [abs_of_pos hc_pos] using hB.isTwoSidedFBM_scale hc_pos

/-- **Stationarity of increments**: for `0 < H` and every base time `t₀ : ℝ`, the shifted-increment
process `(t, ω) ↦ B (t + t₀) ω - B t₀ ω` is a two-sided fractional Brownian motion with Hurst
parameter `H`. -/
theorem shift_sub (hB : IsTwoSidedFBM H B P) (hH : 0 < H) (t₀ : ℝ) :
    IsTwoSidedFBM H (fun t ω ↦ B (t + t₀) ω - B t₀ ω) P where
  isGaussianProcess := by
    classical
    exact hB.isGaussianProcess.of_isGaussianProcess fun t ↦ ⟨{t + t₀, t₀},
      { toFun x := x ⟨t + t₀, by simp⟩ - x ⟨t₀, by simp⟩
        map_add' _ _ := by simp only [Pi.add_apply]; abel
        map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
      by simp⟩
  integral_eval t := by
    rw [integral_sub (hB.integrable_eval (t + t₀)) (hB.integrable_eval t₀),
      hB.integral_eval (t + t₀), hB.integral_eval t₀, sub_self]
  covariance_eval s t := by
    have : IsProbabilityMeasure P := hB.isProbabilityMeasure
    rw [covariance_fun_sub_fun_sub
      (hB.isGaussianProcess.hasGaussianLaw_eval (s + t₀)).memLp_two
      (hB.isGaussianProcess.hasGaussianLaw_eval t₀).memLp_two
      (hB.isGaussianProcess.hasGaussianLaw_eval (t + t₀)).memLp_two
      (hB.isGaussianProcess.hasGaussianLaw_eval t₀).memLp_two,
      hB.covariance_eval (s + t₀) (t + t₀), hB.covariance_eval (s + t₀) t₀,
      hB.covariance_eval t₀ (t + t₀), hB.covariance_eval t₀ t₀,
      twoSidedFbmCov_self hH.ne' t₀, twoSidedFbmCov_apply, twoSidedFbmCov_apply,
      twoSidedFbmCov_apply, twoSidedFbmCov_apply,
      show t + t₀ - (s + t₀) = t - s by ring, show t₀ - (s + t₀) = -s by ring,
      show t + t₀ - t₀ = t by ring, abs_neg]
    ring
  ae_continuous := hB.ae_continuous.mono fun _ hω ↦
    (hω.comp (continuous_id.add continuous_const)).sub continuous_const

/-- At Hurst exponent `H = 1 / 2`, for every grid step `0 < δ` and index `k : ℕ`, the forward grid
increment `ω ↦ B (((k : ℝ) + 1) * δ) ω - B ((k : ℝ) * δ) ω` has Gaussian law
`gaussianReal 0 δ.toNNReal`. -/
theorem hasLaw_grid_increment_of_half (hB : IsTwoSidedFBM (1 / 2) B P) {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) :
    HasLaw (fun ω ↦ B (((k : ℝ) + 1) * δ) ω - B ((k : ℝ) * δ) ω)
      (gaussianReal 0 δ.toNNReal) P := by
  have hlaw := hB.hasLaw_sub (by norm_num : (1 / 2 : ℝ) ≠ 0) ((k : ℝ) * δ) (((k : ℝ) + 1) * δ)
  rwa [show ((k : ℝ) + 1) * δ - (k : ℝ) * δ = δ by ring, abs_of_pos hδ,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hlaw

/-- At Hurst exponent `H = 1 / 2`, for every grid step `0 < δ`, the forward grid increments
`k ↦ (fun ω ↦ B (((k : ℝ) + 1) * δ) ω - B ((k : ℝ) * δ) ω)` (`k : ℕ`) are mutually independent
under `P`. -/
theorem iIndepFun_grid_increments_of_half (hB : IsTwoSidedFBM (1 / 2) B P) {δ : ℝ} (hδ : 0 < δ) :
    iIndepFun (fun (k : ℕ) ω ↦ B (((k : ℝ) + 1) * δ) ω - B ((k : ℝ) * δ) ω) P := by
  let τ : ℕ → ℝ≥0 := fun k ↦ (k : ℝ≥0) * δ.toNNReal
  have hmono : Monotone τ := fun _ _ hij ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le
  have hind := hB.isBrownianReal_pos_of_half.toIsPreBrownianReal.hasIndepIncrements.nat hmono
  have hcoe (k : ℕ) : ((τ k : ℝ≥0) : ℝ) = (k : ℝ) * δ := by simp [τ, Real.coe_toNNReal δ hδ.le]
  convert hind using 1; ext k ω; rw [hcoe (k + 1), hcoe k, Nat.cast_add, Nat.cast_one]

end IsTwoSidedFBM

/-! ### Locally `γ`-Hölder origin-pinned realization on `ℝ → ℝ` -/

section LocallyHolderRealization

private lemma exists_locallyHolder_modification_real {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {p q : ℝ} {M : ℝ≥0} {X : ℝ → Ω → ℝ}
    (hX : IsAEKolmogorovProcess X P p q M) (hq : 1 < q) :
    ∃ Y : ℝ → Ω → ℝ, IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 1) / p →
        ∀ T : ℝ≥0, MemHolderOn γ (Y · ω) (Icc (-(T : ℝ)) (T : ℝ))) := by
  classical
  -- Step 1: Construct compact-interval Hölder modifications `Yk` on `[-k - 1, k + 1]`.
  let R (k : ℕ) : ℝ := (k : ℝ) + 1
  have hab (k : ℕ) : -R k ≤ R k := by dsimp [R]; linarith
  let hXk (k : ℕ) : IsAEKolmogorovProcess (fun t : Icc (-R k) (R k) ↦ X t) P p q M :=
    hX.restrict (Icc (-R k) (R k))
  let Yk (k : ℕ) : Icc (-R k) (R k) → Ω → ℝ := (hXk k).holderModificationIcc (hab k) hq
  have hYk_mod (k : ℕ) : IsModification P (fun t : Icc (-R k) (R k) ↦ X t) (Yk k) :=
    (hXk k).isModification_holderModificationIcc (hab k) hq
  have hYk_cont (k : ℕ) (ω : Ω) : Continuous (Yk k · ω) :=
    (hXk k).continuous_holderModificationIcc (hab k) hq ω
  have hYk_hold (k : ℕ) (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (q - 1) / p) :
      MemHolder γ (Yk k · ω) := (hXk k).memHolder_holderModificationIcc (hab k) hq ω hγ₀ hγ
  -- Step 2: Patch all stages on the full-measure coherence event `Coh`.
  have hsub (k n : ℕ) (hkn : k ≤ n) : Icc (-R k) (R k) ⊆ Icc (-R n) (R n) := fun _ ht ↦ by
    have hkn' : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    exact ⟨by dsimp [R] at ht ⊢; linarith [ht.1], by dsimp [R] at ht ⊢; linarith [ht.2]⟩
  let Coh : Ω → Prop := fun ω ↦ ∀ k n : ℕ, ∀ hkn : k ≤ n,
    ∀ (t : ℝ) (ht : t ∈ Icc (-R k) (R k)), Yk k ⟨t, ht⟩ ω = Yk n ⟨t, hsub k n hkn ht⟩ ω
  have hcompat_all : ∀ᵐ ω ∂P, Coh ω :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun hkn ↦ by
      let incl : Icc (-R k) (R k) → Icc (-R n) (R n) := fun t ↦ ⟨t.val, hsub k n hkn t.property⟩
      have hincl_cont : Continuous incl := Continuous.subtype_mk continuous_subtypeVal _
      have hmod_kn := (hYk_mod k).symm.trans ((hYk_mod n).reindex incl)
      filter_upwards [hmod_kn.indistinguishable_of_continuous (.of_forall (hYk_cont k))
        (.of_forall fun ω ↦ (hYk_cont n ω).comp hincl_cont)] with ω hω t ht using hω ⟨t, ht⟩
  have hmem_ceil (t : ℝ) : t ∈ Icc (-R ⌈|t|⌉₊) (R ⌈|t|⌉₊) :=
    abs_le.mp ((Nat.le_ceil |t|).trans (by dsimp [R]; linarith))
  let Y : ℝ → Ω → ℝ := fun t ω ↦ if Coh ω then Yk ⌈|t|⌉₊ ⟨t, hmem_ceil t⟩ ω else 0
  have hY_eq_stage (ω : Ω) (hω : Coh ω) (N : ℕ) (t : Icc (-R N) (R N)) :
      Y t.val ω = Yk N t ω := by
    simp only [Y, ite_eq_left hω]
    rcases le_total ⌈|t.val|⌉₊ N with hle | hge
    · exact hω ⌈|t.val|⌉₊ N hle t.val (hmem_ceil t.val)
    · exact (hω N ⌈|t.val|⌉₊ hge t.val t.property).symm
  -- Step 3: Verify local Hölder regularity, everywhere path continuity, and modification.
  have hY_hold (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (q - 1) / p) (T : ℝ≥0) :
      MemHolderOn γ (Y · ω) (Icc (-(T : ℝ)) (T : ℝ)) := by
    by_cases hω : Coh ω
    · set N : ℕ := ⌈(T : ℝ)⌉₊
      have hTN : Icc (-(T : ℝ)) (T : ℝ) ⊆ Icc (-R N) (R N) := fun _ hx ↦
        ⟨by dsimp [R]; linarith [hx.1, Nat.le_ceil (T : ℝ)],
         by dsimp [R]; linarith [hx.2, Nat.le_ceil (T : ℝ)]⟩
      obtain ⟨C, hC⟩ := hYk_hold N ω γ hγ₀ hγ
      exact ⟨C, fun x hx y hy ↦ by
        dsimp only
        rw [hY_eq_stage ω hω N ⟨x, hTN hx⟩, hY_eq_stage ω hω N ⟨y, hTN hy⟩]
        exact hC ⟨x, hTN hx⟩ ⟨y, hTN hy⟩⟩
    · simp only [Y, ite_eq_right hω]; exact ⟨0, fun _ _ _ _ ↦ by simp⟩
  have hY_cont (ω : Ω) : Continuous (Y · ω) := by
    by_cases hω : Coh ω
    · rw [continuous_iff_continuousAt]; intro x
      set N : ℕ := ⌈|x|⌉₊
      have hx_mem : x ∈ Ioo (-R N) (R N) :=
        abs_lt.mp ((Nat.le_ceil |x|).trans_lt (by dsimp [R]; linarith))
      have hnhds : Icc (-R N) (R N) ∈ 𝓝 x := Icc_mem_nhds hx_mem.1 hx_mem.2
      let ιN : ℝ → Icc (-R N) (R N) := fun t ↦ ⟨max (-R N) (min (R N) t),
        le_max_left _ _, max_le (hab N) (min_le_left _ _)⟩
      have hιN_cont : Continuous ιN := Continuous.subtype_mk
        (continuous_const.max (continuous_const.min continuous_id)) _
      have hcontOn : ContinuousOn (Y · ω) (Icc (-R N) (R N)) :=
        (((hYk_cont N ω).comp hιN_cont).continuousOn).congr fun t ht ↦ by
          dsimp only [Function.comp_apply, ιN]
          have hιt : (⟨max (-R N) (min (R N) t),
              le_max_left _ _, max_le (hab N) (min_le_left _ _)⟩ : Icc (-R N) (R N)) = ⟨t, ht⟩ := by
            ext; dsimp only; rw [min_eq_right ht.2, max_eq_right ht.1]
          rw [hιt, hY_eq_stage ω hω N ⟨t, ht⟩]
      exact hcontOn.continuousAt hnhds
    · simpa only [Y, ite_eq_right hω] using continuous_const
  have hXY : IsModification P X Y := fun t ↦ by
    filter_upwards [hcompat_all, hYk_mod ⌈|t|⌉₊ ⟨t, hmem_ceil t⟩] with ω hω hmod
    simpa only [Y, ite_eq_left hω] using hmod
  exact ⟨Y, hXY, hY_cont, hY_hold⟩

private lemma isAEKolmogorovProcess_twoSidedFbm_coord {H : ℝ} (hH0 : 0 < H)
    {P : Measure (ℝ → ℝ)} [IsProbabilityMeasure P]
    (hlaw_sub : ∀ s t : ℝ,
      HasLaw (fun ω : ℝ → ℝ ↦ ω t - ω s) (gaussianReal 0 ((|t - s| ^ (2 * H)).toNNReal)) P)
    {p : ℝ} (hp : 0 < p) (hq : 1 < p * H) :
    IsAEKolmogorovProcess (fun (t : ℝ) (ω : ℝ → ℝ) ↦ ω t) P p (p * H)
      ⟨stdGaussianAbsMoment p, stdGaussianAbsMoment_nonneg p⟩ := by
  let M : ℝ≥0 := ⟨stdGaussianAbsMoment p, stdGaussianAbsMoment_nonneg p⟩
  refine ⟨fun t ω ↦ ω t, IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun t ↦ measurable_pi_apply t) (fun s t ↦ ?_) hp (zero_lt_one.trans hq),
    fun _ ↦ EventuallyEq.rfl⟩
  rcases eq_or_ne s t with rfl | hst
  · simp [ENNReal.zero_rpow_of_pos hp]
  · have hmom : ∫ ω : ℝ → ℝ, |ω s - ω t| ^ p ∂P = M * |s - t| ^ (p * H) := by
      have h_int := ((hlaw_sub t s).integral_comp (f := fun z : ℝ ↦ |z| ^ p) (by fun_prop)).trans
        (integral_abs_rpow_gaussianReal_of_rpow (abs_nonneg _)
          (mul_ne_zero two_ne_zero hH0.ne') hp)
      change (∫ ω : ℝ → ℝ, |ω s - ω t| ^ p ∂P) = stdGaussianAbsMoment p * |s - t| ^ (p * H)
      simpa only [Function.comp_apply, show p * (2 * H) / 2 = p * H by ring] using h_int
    have henorm : ∀ ω : ℝ → ℝ, edist (ω s) (ω t) ^ p = ENNReal.ofReal (|ω s - ω t| ^ p) :=
      fun ω ↦ by rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    have hint : Integrable (fun ω : ℝ → ℝ ↦ |ω s - ω t| ^ p) P :=
      (hlaw_sub t s).integrable_fun_comp (f := fun z : ℝ ↦ |z| ^ p)
        (integrable_abs_rpow_gaussianReal _ hp.le)
    rw [lintegral_congr henorm,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), hmom,
      ENNReal.ofReal_mul (NNReal.coe_nonneg M), ENNReal.ofReal_coe_nnreal, edist_dist,
      Real.dist_eq, ENNReal.ofReal_rpow_of_pos (abs_pos.mpr (sub_ne_zero.mpr hst))]

/-- **Kolmogorov–Chentsov locally Hölder existence for two-sided fBM**: for every `0 < H ≤ 1`,
there exist a probability measure `P` on `ℝ → ℝ` and a two-sided fractional Brownian motion
`B : ℝ → (ℝ → ℝ) → ℝ` with Hurst exponent `H` under `P` such that every path `B · ω` is continuous
on `ℝ`, satisfies `B 0 ω = 0`, and is `γ`-Hölder on `[-T, T]` for every `0 < γ < H` and `T : ℝ≥0`.
-/
theorem exists_locallyHolder_isTwoSidedFBM {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    ∃ (P : Measure (ℝ → ℝ)) (B : ℝ → (ℝ → ℝ) → ℝ),
      IsTwoSidedFBM H B P ∧ (∀ ω, Continuous (B · ω)) ∧ (∀ ω, B 0 ω = 0) ∧
        ∀ (ω : ℝ → ℝ) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H →
          ∀ T : ℝ≥0, MemHolderOn γ (B · ω) (Icc (-(T : ℝ)) (T : ℝ)) := by
  classical
  -- Step 1: Canonical Gaussian projective-limit measure and increment Gaussian laws.
  let P : Measure (ℝ → ℝ) :=
    gaussianProcessLaw 0 (twoSidedFbmCov H) (isCovarianceKernel_twoSidedFbmCov hH0 hH1)
  let X : ℝ → (ℝ → ℝ) → ℝ := fun t ω ↦ ω t
  have hgp : IsGaussianProcess X P :=
    isGaussianProcess_eval_gaussianProcessLaw 0 (twoSidedFbmCov H) _
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have hmean : ∀ t : ℝ, ∫ ω, X t ω ∂P = 0 :=
    integral_eval_gaussianProcessLaw 0 (twoSidedFbmCov H) _
  have hcov : ∀ s t : ℝ, cov[X s, X t; P] = twoSidedFbmCov H s t :=
    covariance_eval_gaussianProcessLaw 0 (twoSidedFbmCov H) _
  have hlaw_sub : ∀ s t : ℝ, HasLaw (X t - X s)
      (gaussianReal 0 ((|t - s| ^ (2 * H)).toNNReal)) P := fun s t ↦ by
    have hgauss : HasGaussianLaw (X t - X s) P := hgp.hasGaussianLaw_sub
    refine ⟨hgauss.aemeasurable, ?_⟩
    rw [hgauss.map_eq_gaussianReal]
    have hm : ∫ ω, (X t - X s) ω ∂P = 0 := by
      change ∫ ω, (X t ω - X s ω) ∂P = 0
      rw [integral_sub (hgp.hasGaussianLaw_eval t).integrable
        (hgp.hasGaussianLaw_eval s).integrable, hmean t, hmean s, sub_self]
    have hv : Var[X t - X s; P] = |t - s| ^ (2 * H) := by
      rw [variance_sub (hgp.hasGaussianLaw_eval t).memLp_two
        (hgp.hasGaussianLaw_eval s).memLp_two,
        ← covariance_self (hgp.aemeasurable t), ← covariance_self (hgp.aemeasurable s),
        hcov t t, hcov s s, hcov t s, twoSidedFbmCov_self hH0.ne' t,
        twoSidedFbmCov_self hH0.ne' s, twoSidedFbmCov_symm, twoSidedFbmCov_apply]
      ring
    rw [hm, hv]
  -- Step 2: Build a sequence of locally `(H - 1 / p_n)`-Hölder modifications `Yn`.
  have hkol : ∀ (n : ℕ), 1 ≤ n →
      ∃ Yn : ℝ → (ℝ → ℝ) → ℝ, IsModification P X Yn ∧ (∀ ω, Continuous (Yn · ω)) ∧
        (∀ (ω : ℝ → ℝ) (γ : ℝ≥0), 0 < (γ : ℝ) →
          (γ : ℝ) < H - (1 : ℝ) / (2 * ((n : ℝ) + 2 / H)) →
          ∀ T : ℝ≥0, MemHolderOn γ (Yn · ω) (Icc (-(T : ℝ)) (T : ℝ))) := fun n _ ↦ by
    let p : ℝ := 2 * ((n : ℝ) + 2 / H)
    have hp : 0 < p := by positivity
    let q : ℝ := p * H
    have hq : 1 < q := by
      dsimp [q, p]
      have : 2 * (2 / H) * H = 4 := by field_simp [hH0.ne']; ring
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hH0.le]
    have hK_proc : IsAEKolmogorovProcess X P p q
        ⟨stdGaussianAbsMoment p, stdGaussianAbsMoment_nonneg p⟩ :=
      isAEKolmogorovProcess_twoSidedFbm_coord hH0 hlaw_sub hp hq
    obtain ⟨Yn, hmod, hcont, hhold⟩ := exists_locallyHolder_modification_real hK_proc hq
    refine ⟨Yn, hmod, hcont, fun ω γ hγ₀ hγ T ↦ hhold ω γ hγ₀ ?_ T⟩
    have hqp : (q - 1) / p = H - 1 / p := by
      dsimp [q]; field_simp [hp.ne']
    rw [hqp]; exact hγ
  choose Yn hYn_mod hYn_cont hYn_hold using fun k : ℕ ↦ hkol (k + 1) (Nat.le_add_left 1 k)
  -- Step 3: Restrict `Yn 0` to the full-measure event `Good` of joint agreement and `Yn 0 0 = 0`.
  have hY0_ind : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ t : ℝ, Yn 0 t ω = Yn k t ω := fun k ↦
    ((hYn_mod 0).symm.trans (hYn_mod k)).indistinguishable_of_continuous
      (.of_forall (hYn_cont 0)) (.of_forall (hYn_cont k))
  have hX0_zero : ∀ᵐ ω ∂P, Yn 0 0 ω = 0 := by
    have hlaw0 : HasLaw (X 0) (gaussianReal 0 0) P := by
      have hg := hgp.hasGaussianLaw_eval 0
      refine ⟨hg.aemeasurable, ?_⟩
      rw [hg.map_eq_gaussianReal, hmean 0, ← covariance_self (hgp.aemeasurable 0),
        hcov 0 0, twoSidedFbmCov_self hH0.ne' 0, abs_zero,
        Real.zero_rpow (mul_ne_zero two_ne_zero hH0.ne'), Real.toNNReal_zero]
    rw [gaussianReal_zero_var] at hlaw0
    filter_upwards [hlaw0.ae_eq_of_dirac, hYn_mod 0 0] with ω h0 hmod using hmod.symm.trans h0
  let Good : (ℝ → ℝ) → Prop := fun ω ↦ Yn 0 0 ω = 0 ∧ ∀ k : ℕ, ∀ t : ℝ, Yn 0 t ω = Yn k t ω
  have hGood_ae : ∀ᵐ ω ∂P, Good ω := hX0_zero.and (ae_all_iff.mpr hY0_ind)
  let B : ℝ → (ℝ → ℝ) → ℝ := fun t ω ↦ if Good ω then Yn 0 t ω else 0
  have hXB : IsModification P X B := fun t ↦ by
    filter_upwards [hGood_ae, hYn_mod 0 t] with ω hω hmod
    simpa only [B, ite_eq_left hω] using hmod
  have hB_cont : ∀ ω, Continuous (B · ω) := fun ω ↦ by
    by_cases hω : Good ω
    · simpa only [B, ite_eq_left hω] using hYn_cont 0 ω
    · simpa only [B, ite_eq_right hω] using continuous_const
  have hB_zero : ∀ ω, B 0 ω = 0 := fun ω ↦ by
    by_cases hω : Good ω
    · simp only [B, ite_eq_left hω]; exact hω.1
    · simp [B, hω]
  have hB_hold : ∀ (ω : ℝ → ℝ) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H →
      ∀ T : ℝ≥0, MemHolderOn γ (B · ω) (Icc (-(T : ℝ)) (T : ℝ)) := fun ω γ hγ₀ hγ T ↦ by
    by_cases hω : Good ω
    · obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * (H - (γ : ℝ))))
      have hden_pos : (0 : ℝ) < 2 * (((k + 1 : ℕ) : ℝ) + 2 / H) := by positivity
      have hk_gt : 1 / (2 * (H - (γ : ℝ))) < ((k + 1 : ℕ) : ℝ) + 2 / H := by
        push_cast; linarith [show (0 : ℝ) < 2 / H by positivity]
      have hinv_lt : 1 / (2 * (((k + 1 : ℕ) : ℝ) + 2 / H)) < H - (γ : ℝ) := by
        rw [div_lt_iff₀ hden_pos]
        have hprod_lt := (div_lt_iff₀ (mul_pos two_pos (sub_pos.mpr hγ))).mp hk_gt
        linarith
      obtain ⟨C, hC⟩ := hYn_hold k ω γ hγ₀ (by linarith) T
      exact ⟨C, fun x hx y hy ↦ by
        simp only [B, ite_eq_left hω, hω.2 k x, hω.2 k y]
        exact hC x hx y hy⟩
    · simp only [B, ite_eq_right hω]; exact ⟨0, fun _ _ _ _ ↦ by simp⟩
  have hcov_B : ∀ s t : ℝ, cov[B s, B t; P] = twoSidedFbmCov H s t := fun s t ↦ by
    rw [← hcov s t, covariance, covariance, integral_congr_ae (hXB s).symm,
      integral_congr_ae (hXB t).symm]
    refine integral_congr_ae ?_
    filter_upwards [(hXB s).symm, (hXB t).symm] with ω hs ht
    rw [hs, ht]
  exact ⟨P, B, ⟨hgp.congr hXB,
    fun t ↦ by rw [← integral_congr_ae (hXB t), hmean t],
    hcov_B, .of_forall hB_cont⟩, hB_cont, hB_zero, hB_hold⟩

end LocallyHolderRealization

end ProbabilityTheory
