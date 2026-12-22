/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.OperatorBV.VanSchaftingenBump
public import PaperLib.Analysis.OperatorBV.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hyperplane Slice Optimization and Cancelling Schwartz Pairing Estimate

For a finite-dimensional real inner product space `H` of dimension `n = dim_ℝ H ≥ 1` (`d = n + 1`),
this module combines the tangential convolution and Morrey near-field bounds of
`PaperLib.Analysis.BoundedVariation.OperatorBV.VanSchaftingenBump` with the cancelling adjugate PDE
identity of `PaperLib.Analysis.BoundedVariation.OperatorBV.CancellingAdjugate` to establish:

1. **Model hyperplane slice pairing estimate**
   (`PaperLib.OperatorBV.exists_integral_inner_firstOrderApply_model_le`): along a cancelling
   normal `(1, 0)` on `WithLp 2 (ℝ × H)`, `2m`-fold normal integration by parts, the cancelling
   adjugate PDE identity, and slice-by-slice optimization in `τ > 0` yield
   `‖∫ ⟪A₀(D)u, w⟫ φ‖ₑ ≤ C ‖A₀(D)u‖_{L¹} ‖Dφ‖_{L^d}`.
2. **Global Schwartz pairing estimate**
   (`PaperLib.OperatorBV.exists_enorm_integral_inner_firstOrderApply_schwartz_le`): summing over
   the unit-sphere adjoint kernel decomposition yields the whole-space pairing bound against any
   vector-valued Schwartz field `Φ ∈ 𝓢(E, W)`.

## Main results

* `PaperLib.OperatorBV.exists_integral_inner_firstOrderApply_model_le`
* `PaperLib.OperatorBV.exists_enorm_integral_inner_firstOrderApply_schwartz_le`

## References

* J. Van Schaftingen, *Limiting Sobolev inequalities for vector fields and canceling linear
  differential operators*, J. Eur. Math. Soc. (JEMS) 15 (2013), no. 3, 877–921.
* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric OperatorBV Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval NNReal SchwartzMap Topology

namespace PaperLib.OperatorBV

/-! ### Section 1: One-Dimensional Taylor & Leibniz Integration by Parts Helpers -/

section OneDimIBP

private theorem real_holderConjugate_finrank_succ (d : ℕ) (hd : 2 ≤ d) :
    Real.HolderConjugate ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) (d : ℝ) := by
  rw [Real.holderConjugate_iff]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
  have hd_eq : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast (show (d - 1) + 1 = d by omega)
  refine ⟨?_, ?_⟩
  · rw [one_lt_div hd1_pos]; linarith
  · rw [inv_div]
    calc ((d - 1 : ℕ) : ℝ) / (d : ℝ) + (d : ℝ)⁻¹
        = (((d - 1 : ℕ) : ℝ) + 1) / (d : ℝ) := by field_simp
      _ = 1 := by rw [hd_eq, div_self hd_pos.ne']

private theorem contDiff_lineDeriv_const_smooth {E₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {f : E₀ → ℝ} (hf : ContDiff ℝ ∞ f) (v : E₀) :
    ContDiff ℝ ∞ (fun x ↦ lineDeriv ℝ f x v) := by
  rw [show (fun x ↦ lineDeriv ℝ f x v) = fun x ↦ fderiv ℝ f x v from
    funext fun x ↦ (hf.differentiable (by simp) x).lineDeriv_eq_fderiv]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem contDiff_iteratedDeriv_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  induction k generalizing f with
  | zero => rw [iteratedDeriv_zero]; exact hf
  | succ k ih =>
    have hd : ContDiff ℝ ∞ (deriv f) := by
      have heq : deriv f = fun t ↦ lineDeriv ℝ f t (1 : ℝ) := funext fun t ↦ by
        simp [lineDeriv, deriv_comp_const_add]
      rw [heq]; exact contDiff_lineDeriv_const_smooth hf (1 : ℝ)
    rw [iteratedDeriv_succ']; exact ih hd

private theorem iteratedDeriv_sub_pow_eq (t₀ : ℝ) (p q : ℕ) (s : ℝ) :
    iteratedDeriv q (fun r : ℝ ↦ (r - t₀) ^ p) s =
      (p.descFactorial q : ℝ) * (s - t₀) ^ (p - q) := by
  rw [congrFun (iteratedDeriv_comp_sub_const (f := (· ^ p)) (n := q) (s := t₀)) s,
    iteratedDeriv_pow]

private theorem iteratedDeriv_sub_pow_at_self (t₀ : ℝ) {p q : ℕ} (hq : q < p) :
    iteratedDeriv q (fun s : ℝ ↦ (s - t₀) ^ p) t₀ = 0 := by
  rw [iteratedDeriv_sub_pow_eq, sub_self, zero_pow (by omega), mul_zero]

private theorem iteratedDeriv_sub_pow_mul_at_self (t₀ : ℝ) {p i : ℕ} (hi : i < p)
    {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    iteratedDeriv i (fun s : ℝ ↦ (s - t₀) ^ p * G s) t₀ = 0 := by
  have hp_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ (s - t₀) ^ p) := (contDiff_id.sub contDiff_const).pow p
  change iteratedDeriv i (((fun s : ℝ ↦ (s - t₀) ^ p) * G)) t₀ = 0
  rw [← iteratedDerivWithin_univ,
    iteratedDerivWithin_mul (mem_univ t₀) uniqueDiffOn_univ
      (hp_cd.contDiffWithinAt.of_le (by simp)) (hG.contDiffWithinAt.of_le (by simp))]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  have hqp : q < p := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)) hi
  simp only [iteratedDerivWithin_univ]
  rw [iteratedDeriv_sub_pow_at_self t₀ hqp, mul_zero, zero_mul]

private theorem taylor_ibp_zero_right {H_fun : ℝ → ℝ} (hH : ContDiff ℝ ∞ H_fun)
    {t₀ S : ℝ} (hS0 : ∀ k, iteratedDeriv k H_fun S = 0) :
    ∀ N : ℕ, 1 ≤ N →
      H_fun t₀ = (-1 : ℝ) ^ N / (Nat.factorial (N - 1) : ℝ) *
        ∫ s in t₀..S, (s - t₀) ^ (N - 1) * iteratedDeriv N H_fun s := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [pow_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_mul,
      iteratedDeriv_one]
    have hd1 : Continuous (deriv H_fun) := by
      have hc := (contDiff_iteratedDeriv_smooth hH 1).continuous
      rwa [iteratedDeriv_one] at hc
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (fun s _ ↦ hH.differentiable (by simp) s) (hd1.intervalIntegrable t₀ S)
    rw [hftc, show H_fun S = 0 from by simpa using hS0 0]; ring
  | succ N hN1 ih =>
    rw [ih]
    let u : ℝ → ℝ := fun s ↦ (s - t₀) ^ N / (Nat.factorial N : ℝ)
    let u' : ℝ → ℝ := fun s ↦ (s - t₀) ^ (N - 1) / (Nat.factorial (N - 1) : ℝ)
    let v : ℝ → ℝ := iteratedDeriv N H_fun
    let v' : ℝ → ℝ := iteratedDeriv (N + 1) H_fun
    have hu_deriv (s : ℝ) : HasDerivAt u (u' s) s := by
      dsimp only [u, u']
      have hp : HasDerivAt (fun r : ℝ ↦ (r - t₀) ^ N)
          ((N : ℝ) * (s - t₀) ^ (N - 1) * (1 - 0)) s :=
        ((hasDerivAt_id s).sub (hasDerivAt_const s t₀)).pow N
      convert hp.div_const (Nat.factorial N : ℝ) using 1
      have hfac : (Nat.factorial N : ℝ) = (N : ℝ) * (Nat.factorial (N - 1) : ℝ) := by
        have hN : N = (N - 1) + 1 := by omega
        conv_lhs => rw [hN, Nat.factorial_succ]
        rw [← hN, Nat.cast_mul]
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac_ne : (Nat.factorial (N - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac]; field_simp; ring
    have hv_cd : ContDiff ℝ ∞ v := contDiff_iteratedDeriv_smooth hH N
    have hv_deriv (s : ℝ) : HasDerivAt v (v' s) s := by
      dsimp only [v, v']; rw [iteratedDeriv_succ]
      exact (hv_cd.differentiable (by simp) s).hasDerivAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun s _ ↦ hu_deriv s) (fun s _ ↦ hv_deriv s)
      (Continuous.intervalIntegrable (by fun_prop) t₀ S)
      ((contDiff_iteratedDeriv_smooth hH (N + 1)).continuous.intervalIntegrable t₀ S)
    have hvS : v S = 0 := hS0 N
    have hut₀ : u t₀ = 0 := by simp [u, zero_pow (show N ≠ 0 by omega)]
    rw [hvS, hut₀, mul_zero, zero_mul, sub_zero, zero_sub] at hibp
    have hpull1 : ∫ s in t₀..S, u' s * v s =
        1 / (Nat.factorial (N - 1) : ℝ) * ∫ s in t₀..S, (s - t₀) ^ (N - 1) * v s := by
      have heq1 : (fun s ↦ u' s * v s) =
          fun s ↦ (1 / (Nat.factorial (N - 1) : ℝ)) * ((s - t₀) ^ (N - 1) * v s) :=
        funext fun s ↦ by dsimp only [u']; ring
      rw [intervalIntegral.integral_congr fun s _ ↦ congrFun heq1 s,
        intervalIntegral.integral_const_mul]
    have hpull2 : ∫ s in t₀..S, u s * v' s =
        1 / (Nat.factorial N : ℝ) * ∫ s in t₀..S, (s - t₀) ^ N * v' s := by
      have heq2 : (fun s ↦ u s * v' s) =
          fun s ↦ (1 / (Nat.factorial N : ℝ)) * ((s - t₀) ^ N * v' s) :=
        funext fun s ↦ by dsimp only [u]; ring
      rw [intervalIntegral.integral_congr fun s _ ↦ congrFun heq2 s,
        intervalIntegral.integral_const_mul]
    rw [hpull1, hpull2] at hibp
    have hneg : 1 / (Nat.factorial (N - 1) : ℝ) * ∫ s in t₀..S, (s - t₀) ^ (N - 1) * v s =
        -(1 / (Nat.factorial N : ℝ) * ∫ s in t₀..S, (s - t₀) ^ N * v' s) := by linarith
    simp only [Nat.add_sub_cancel, v, v'] at hneg ⊢
    calc (-1 : ℝ) ^ N / (Nat.factorial (N - 1) : ℝ) * ∫ s in t₀..S, (s - t₀) ^ (N - 1) *
            iteratedDeriv N H_fun s
        = (-1 : ℝ) ^ N * (1 / (Nat.factorial (N - 1) : ℝ) *
            ∫ s in t₀..S, (s - t₀) ^ (N - 1) * iteratedDeriv N H_fun s) := by ring
      _ = (-1 : ℝ) ^ N * (-(1 / (Nat.factorial N : ℝ) *
            ∫ s in t₀..S, (s - t₀) ^ N * iteratedDeriv (N + 1) H_fun s)) := by rw [hneg]
      _ = (-1 : ℝ) ^ (N + 1) / (Nat.factorial N : ℝ) *
            ∫ s in t₀..S, (s - t₀) ^ N * iteratedDeriv (N + 1) H_fun s := by
          rw [pow_succ]; ring

private theorem ibp_iteratedDeriv_left_zero_right {F G : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    {t₀ : ℝ} (S : ℝ) (hS0 : ∀ k, iteratedDeriv k F S = 0)
    {p j : ℕ} (hjp : j ≤ p) :
    ∫ s in t₀..S, (s - t₀) ^ p * iteratedDeriv j F s * G s =
      (-1 : ℝ) ^ j * ∫ s in t₀..S, F s * iteratedDeriv j (fun r ↦ (r - t₀) ^ p * G r) s := by
  let W : ℝ → ℝ := fun r ↦ (r - t₀) ^ p * G r
  have hW : ContDiff ℝ ∞ W := ((contDiff_id.sub contDiff_const).pow p).mul hG
  suffices ∀ m : ℕ, m ≤ j →
      ∫ s in t₀..S, iteratedDeriv m F s * iteratedDeriv (j - m) W s =
        (-1 : ℝ) ^ m * ∫ s in t₀..S, F s * iteratedDeriv j W s by
    have hj := this j le_rfl
    simpa only [Nat.sub_self, iteratedDeriv_zero, W, mul_comm ((_ - t₀) ^ p), mul_assoc] using hj
  intro m; induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hmj
    let i : ℕ := j - (m + 1)
    have hij : i < j := by omega
    have hi_succ : i + 1 = j - m := by omega
    let u : ℝ → ℝ := iteratedDeriv (i + 1) W
    let v : ℝ → ℝ := iteratedDeriv m F
    have hu_cd : ContDiff ℝ ∞ (iteratedDeriv i W) := contDiff_iteratedDeriv_smooth hW i
    have hv_cd : ContDiff ℝ ∞ v := contDiff_iteratedDeriv_smooth hF m
    have hu_deriv (s : ℝ) : HasDerivAt (iteratedDeriv i W) (u s) s := by
      dsimp only [u]; rw [iteratedDeriv_succ]; exact (hu_cd.differentiable (by simp) s).hasDerivAt
    have hv_deriv (s : ℝ) : HasDerivAt v (iteratedDeriv (m + 1) F s) s := by
      rw [iteratedDeriv_succ]; exact (hv_cd.differentiable (by simp) s).hasDerivAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun s _ ↦ hu_deriv s) (fun s _ ↦ hv_deriv s)
      ((contDiff_iteratedDeriv_smooth hW (i + 1)).continuous.intervalIntegrable t₀ S)
      ((contDiff_iteratedDeriv_smooth hF (m + 1)).continuous.intervalIntegrable t₀ S)
    have hvS : v S = 0 := hS0 m
    have hut₀ : iteratedDeriv i W t₀ = 0 :=
      iteratedDeriv_sub_pow_mul_at_self t₀ (Nat.lt_of_lt_of_le hij hjp) hG
    rw [hvS, hut₀, mul_zero, zero_mul, sub_zero, zero_sub] at hibp
    have hcomm1 : ∫ s in t₀..S, iteratedDeriv (m + 1) F s * iteratedDeriv i W s =
        ∫ s in t₀..S, iteratedDeriv i W s * iteratedDeriv (m + 1) F s :=
      intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
    have hcomm2 : ∫ s in t₀..S, u s * v s =
        ∫ s in t₀..S, iteratedDeriv m F s * iteratedDeriv (j - m) W s := by
      dsimp only [u, v]; rw [hi_succ]
      exact intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
    change ∫ s in t₀..S, iteratedDeriv (m + 1) F s * iteratedDeriv i W s = _
    rw [hcomm1, hibp, hcomm2, ih (Nat.le_of_succ_le hmj), pow_succ]
    ring

private theorem iteratedCoordDerivFun_ibp_right {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    (β : Fin (Module.finrank ℝ H) → ℕ) {f_c ψ : H → ℝ}
    (hf_c : ContDiff ℝ ∞ f_c) (hf_cs : HasCompactSupport f_c) (hψ : ContDiff ℝ ∞ ψ) :
    ∫ x', iteratedCoordDerivFun β f_c x' * ψ x' =
      (-1 : ℝ) ^ (∑ i, β i) * ∫ x', f_c x' * iteratedCoordDerivFun β ψ x' := by
  have hibp := integral_smul_iteratedCoordDerivFun_eq volume β hf_c hf_cs hψ
  simp_rw [smul_eq_mul] at hibp
  have hsq : (-1 : ℝ) ^ (∑ i, β i) * (-1 : ℝ) ^ (∑ i, β i) = 1 := by
    rw [← mul_pow]; norm_num
  calc ∫ x', iteratedCoordDerivFun β f_c x' * ψ x'
      = (-1 : ℝ) ^ (∑ i, β i) * ((-1 : ℝ) ^ (∑ i, β i) *
          ∫ x', iteratedCoordDerivFun β f_c x' * ψ x') := by rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℝ) ^ (∑ i, β i) * ∫ x', f_c x' * iteratedCoordDerivFun β ψ x' := by rw [← hibp]

end OneDimIBP

/-! ### Section 2: Hyperplane Slice Pairing Estimate Along a Cancelling Direction -/

section ModelHyperplaneSlice

private theorem pow_mul_scale_rpow_le {d P : ℕ} (hd : 2 ≤ d)
    {t₀ s τ : ℝ} (hτ : 0 < τ) (hts : t₀ ≤ s) :
    ‖(s - t₀) ^ P‖ₑ *
      ENNReal.ofReal ((s + (τ - t₀)) ^ ((1 : ℝ) / (d : ℝ) - ((P + 1 : ℕ) : ℝ))) ≤
        ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) := by
  set σ : ℝ := s + (τ - t₀)
  have hst : 0 ≤ s - t₀ := sub_nonneg.mpr hts
  have hτσ : τ ≤ σ := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := hτ.trans_le hτσ
  have hst_σ : s - t₀ ≤ σ := by dsimp [σ]; linarith
  rw [Real.eNorm_of_nonneg (pow_nonneg hst P), ← ENNReal.ofReal_mul (pow_nonneg hst P)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow : (s - t₀) ^ P ≤ σ ^ (P : ℝ) := by
    rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hst hst_σ P
  have hprod : σ ^ (P : ℝ) * σ ^ ((1 : ℝ) / (d : ℝ) - ((P + 1 : ℕ) : ℝ)) =
      σ ^ ((1 : ℝ) / (d : ℝ) - 1) := by
    rw [← Real.rpow_add hσ_pos]; congr 1; push_cast; ring
  have hexp_nonpos : (1 : ℝ) / (d : ℝ) - 1 ≤ 0 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hdiv : (1 : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd1 (by positivity)
    linarith
  calc (s - t₀) ^ P * σ ^ ((1 : ℝ) / (d : ℝ) - ((P + 1 : ℕ) : ℝ))
      ≤ σ ^ (P : ℝ) * σ ^ ((1 : ℝ) / (d : ℝ) - ((P + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hσ_pos.le _)
    _ = σ ^ ((1 : ℝ) / (d : ℝ) - 1) := hprod
    _ ≤ τ ^ ((1 : ℝ) / (d : ℝ) - 1) :=
        Real.rpow_le_rpow_of_nonpos hτ hτσ hexp_nonpos

private theorem continuous_measurable_eNorm {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SeminormedAddCommGroup Y] {g : X → Y} (hg : Continuous g) :
    Measurable fun x ↦ ‖g x‖ₑ :=
  (ENNReal.continuous_coe.comp hg.nnNorm).measurable

private theorem withLp_prod_ext {α β : Type*} {p q : WithLp 2 (α × β)}
    (h1 : (WithLp.ofLp p).1 = (WithLp.ofLp q).1)
    (h2 : (WithLp.ofLp p).2 = (WithLp.ofLp q).2) : p = q := by
  cases p; cases q; congr; exact Prod.ext h1 h2

private theorem contDiff_iteratedDeriv_fst_withLp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f_E : WithLp 2 (ℝ × H) → ℝ} (hf_E : ContDiff ℝ ∞ f_E) (q : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × H ↦ iteratedDeriv q (fun r ↦ f_E (WithLp.toLp 2 (r, p.2))) p.1) := by
  let e₀ : WithLp 2 (ℝ × H) := WithLp.toLp 2 ((1 : ℝ), (0 : H))
  let step : (WithLp 2 (ℝ × H) → ℝ) → (WithLp 2 (ℝ × H) → ℝ) := fun h z ↦ lineDeriv ℝ h z e₀
  have heq (p : ℝ × H) :
      iteratedDeriv q (fun r ↦ f_E (WithLp.toLp 2 (r, p.2))) p.1 =
        (step^[q] f_E) (WithLp.toLp 2 p) := by
    symm; rcases p with ⟨s, x'⟩
    induction q generalizing s with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change deriv (fun r : ℝ ↦ (step^[k] f_E) (WithLp.toLp 2 (s, x') + r • e₀)) 0 = _
      have hfun : (fun r : ℝ ↦ (step^[k] f_E) (WithLp.toLp 2 (s, x') + r • e₀)) =
          fun r : ℝ ↦ iteratedDeriv k (fun t ↦ f_E (WithLp.toLp 2 (t, x'))) (s + r) := by
        ext r
        have hp : WithLp.toLp 2 (s, x') + r • e₀ = WithLp.toLp 2 (s + r, x') := by
          apply withLp_prod_ext <;> simp [e₀]
        rw [hp, ih (s + r)]
      rw [hfun, deriv_comp_const_add, add_zero, iteratedDeriv_succ]
  have hcd_iter : ∀ (k : ℕ) {h : WithLp 2 (ℝ × H) → ℝ}, ContDiff ℝ ∞ h →
      ContDiff ℝ ∞ (step^[k] h) := by
    intro k; induction k with
    | zero => intro h hh; exact hh
    | succ k ih =>
      intro h hh
      exact ih (contDiff_lineDeriv_const_smooth hh e₀)
  rw [funext heq]
  exact (hcd_iter q hf_E).comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.contDiff

private theorem contDiff_iteratedDeriv_fst_prod {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : ℝ × H → ℝ} (hG : ContDiff ℝ ∞ G) (c : ℝ) (q : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × H ↦ iteratedDeriv q (fun r ↦ G (r + c, p.2)) p.1) := by
  let e₀ : ℝ × H := ((1 : ℝ), (0 : H))
  let step : (ℝ × H → ℝ) → (ℝ × H → ℝ) := fun h z ↦ lineDeriv ℝ h z e₀
  have heq (p : ℝ × H) :
      iteratedDeriv q (fun r ↦ G (r + c, p.2)) p.1 = (step^[q] G) (p.1 + c, p.2) := by
    symm; rcases p with ⟨s, x'⟩
    induction q generalizing s with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change deriv (fun r : ℝ ↦ (step^[k] G) ((s + c, x') + r • e₀)) 0 = _
      have hfun : (fun r : ℝ ↦ (step^[k] G) ((s + c, x') + r • e₀)) =
          fun r : ℝ ↦ iteratedDeriv k (fun t ↦ G (t + c, x')) (s + r) := by
        ext r
        have hp : (s + c, x') + r • e₀ = ((s + r) + c, x') := by ext <;> simp [e₀]; ring
        rw [hp, ih (s + r)]
      rw [hfun, deriv_comp_const_add, add_zero, iteratedDeriv_succ]
  have hcd_iter : ∀ (k : ℕ) {h : ℝ × H → ℝ}, ContDiff ℝ ∞ h →
      ContDiff ℝ ∞ (step^[k] h) := by
    intro k; induction k with
    | zero => intro h hh; exact hh
    | succ k ih => intro h hh; exact ih (contDiff_lineDeriv_const_smooth hh e₀)
  rw [funext heq]
  exact (hcd_iter q hG).comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)

private theorem integrable_restrict_Ioc_prod {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {F : ℝ × H → ℝ} (hF : Continuous F) (t₀ S R : ℝ)
    (hsupp : ∀ s x', R < ‖x'‖ → F (s, x') = 0) :
    Integrable F ((volume.restrict (Ioc t₀ S)).prod volume) := by
  set B := closedBall (0 : H) (max R 0)
  have hint_on : Integrable F ((volume.prod volume).restrict ((Ioc t₀ S) ×ˢ B)) :=
    (hF.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
        (prod_mono Ioc_subset_Icc_self Subset.rfl)
  rw [← Measure.prod_restrict, ← Measure.restrict_univ (μ := volume.restrict (Ioc t₀ S)),
    Measure.prod_restrict] at hint_on
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero hint_on fun p hp ↦ ?_
  apply hsupp p.1 p.2; by_contra! hle
  exact hp ⟨trivial, mem_closedBall_zero_iff.mpr (hle.trans (le_max_left R 0))⟩

/-- **Hyperplane slice pairing estimate along a cancelling direction.**
For `dim_ℝ H ≥ 1`, `d = dim_ℝ H + 1`, `dim_ℝ V ≥ 1`, an `ℝ`-elliptic symbol
`A₀ : WithLp 2 (ℝ × H) →L[ℝ] (V →L[ℝ] W)`, and `w ∈ ker(A₀(1, 0)*)`, there exists `C > 0` such that
`‖∫ ⟪A₀(D)u x, w⟫_ℝ * φ x dx‖ₑ ≤ C * ‖A₀(D)u‖_{L¹} * ‖Dφ‖_{L^d}` for all `u ∈ 𝓓(⊤, V)` and
`φ ∈ 𝓢(WithLp 2 (ℝ × H), ℝ)`. -/
theorem exists_integral_inner_firstOrderApply_model_le {H V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hH : 1 ≤ Module.finrank ℝ H) (hV : 1 ≤ Module.finrank ℝ V)
    {A₀ : WithLp 2 (ℝ × H) →L[ℝ] (V →L[ℝ] W)} (hA₀ : IsEllipticSymbol A₀)
    {w : W} (hw : adjointSymbol A₀ (WithLp.toLp 2 (1, 0)) w = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : 𝓓((⊤ : Opens (WithLp 2 (ℝ × H))), V)) (φ : 𝓢(WithLp 2 (ℝ × H), ℝ)),
        ‖∫ x, ⟪firstOrderApply A₀ (u : WithLp 2 (ℝ × H) → V) x, w⟫_ℝ * φ x‖ₑ ≤ ENNReal.ofReal C *
            eLpNorm (firstOrderApply A₀ (u : WithLp 2 (ℝ × H) → V)) 1 volume *
            eLpNorm (fderiv ℝ (φ : WithLp 2 (ℝ × H) → ℝ))
              ((Module.finrank ℝ H + 1 : ℕ) : ℝ≥0∞) volume := by
  classical
  set n := Module.finrank ℝ H
  set d := n + 1
  set m := Module.finrank ℝ V
  set E₀ := WithLp 2 (ℝ × H)
  have hd2 : 2 ≤ d := by omega
  have h2m_pos : 1 ≤ 2 * m := by omega
  let ρ : ContDiffBump (0 : H) := ⟨1 / 2, 1, by positivity, by norm_num⟩
  have hρ : ρ.rOut ≤ 1 := le_rfl
  obtain ⟨R_op, hR_pde⟩ := exists_cancelling_normal_tangential_pde hV hA₀ hw
  obtain ⟨C_M, hCM_pos, hMorrey⟩ := exists_morrey_bump_sub_bound hH ρ hρ
  let IdxD := { p : ℕ × (Fin n → ℕ) //
    p.1 ≤ 2 * m ∧ (∑ i, p.2 i) ≤ 2 * m ∧ 1 ≤ p.1 + ∑ i, p.2 i }
  have hFinIdx : Finite IdxD := by
    let emb : IdxD → Fin (2 * m + 1) × (Fin n → Fin (2 * m + 1)) := fun p ↦
      (⟨p.val.1, Nat.lt_succ_of_le p.property.1⟩, fun i ↦ ⟨p.val.2 i, Nat.lt_succ_of_le
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ i)).trans p.property.2.1)⟩)
    exact Finite.of_injective emb fun p q hpq ↦ Subtype.ext <| Prod.ext
      (Fin.mk.inj (Prod.mk.inj hpq).1)
      (funext fun i ↦ Fin.mk.inj (congrFun (Prod.mk.inj hpq).2 i))
  let _ : Fintype IdxD := @Fintype.ofFinite IdxD hFinIdx
  have hD_each (p : IdxD) : ∃ C : ℝ, 0 < C ∧
      ∀ {g : H → ℝ}, ContDiff ℝ ∞ g → ∀ (σ : ℝ), 0 < σ → ∀ x' : H, ‖iteratedDeriv p.val.1
            (fun s ↦ iteratedCoordDerivFun p.val.2
              (fun y' ↦ ∫ z', ρ.normed volume z' * g (y' - s • z')) x') σ‖ₑ ≤
          ENNReal.ofReal C * ENNReal.ofReal
              (σ ^ ((1 : ℝ) / (d : ℝ) - (p.val.1 : ℝ) - ((∑ i, p.val.2 i : ℕ) : ℝ))) *
            eLpNorm (fderiv ℝ g) (d : ℝ≥0∞) volume :=
    exists_scaled_bump_conv_deriv_bound hH ρ p.val.1 p.val.2 p.property.2.2
  choose C_D hCD_pos hCD_bd using hD_each
  let B_D : ℝ := (∑ p : IdxD, C_D p) + 1
  have hBD_pos : 0 < B_D := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun p _ ↦ (hCD_pos p).le) one_pos
  have hBD_unif {a : ℕ} {β : Fin n → ℕ} (ha : a ≤ 2 * m) (hβ : ∑ i, β i ≤ 2 * m)
      (haβ : 1 ≤ a + ∑ i, β i) {g : H → ℝ} (hg : ContDiff ℝ ∞ g) {σ : ℝ} (hσ : 0 < σ) (x' : H) :
      ‖iteratedDeriv a (fun s ↦ iteratedCoordDerivFun β
            (fun y' ↦ ∫ z', ρ.normed volume z' * g (y' - s • z')) x') σ‖ₑ ≤
        ENNReal.ofReal B_D *
          ENNReal.ofReal (σ ^ ((1 : ℝ) / (d : ℝ) - (a : ℝ) - ((∑ i, β i : ℕ) : ℝ))) *
          eLpNorm (fderiv ℝ g) (d : ℝ≥0∞) volume := by
    let p : IdxD := ⟨(a, β), ha, hβ, haβ⟩
    have hp_bd := hCD_bd p hg σ hσ x'; dsimp only [p] at hp_bd
    refine hp_bd.trans ?_; gcongr
    have hle : C_D p ≤ ∑ q : IdxD, C_D q :=
      Finset.single_le_sum (fun q _ ↦ (hCD_pos q).le) (Finset.mem_univ p)
    linarith
  let C₁ : ℝ := C_M * ‖w‖ + 1
  have hC₁_pos : 0 < C₁ := by positivity
  let C₂_low : ℝ := ∑ j ∈ Finset.range (2 * m),
    ((2 * m).choose j : ℝ) * ‖w‖ *
      ∑ q ∈ Finset.range (j + 1), ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)
  let C₂_top : ℝ := ∑ k : Fin (2 * m), ∑ β ∈ multiIndicesEq n (2 * m - k.val),
    ‖R_op k β‖ *
      ∑ q ∈ Finset.range (k.val +
          1), ((k.val.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)
  let C₂ : ℝ := (C₂_low + C₂_top) / (Nat.factorial (2 * m - 1) : ℝ) + 1
  have hC₂_low_nn : 0 ≤ C₂_low := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hC₂_top_nn : 0 ≤ C₂_top := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁ + C₂, add_pos hC₁_pos hC₂_pos, fun u φ ↦ ?_⟩
  let f : E₀ → W := firstOrderApply A₀ (u : E₀ → V)
  have hf_cd : ContDiff ℝ ∞ f := contDiff_firstOrderApply A₀ u.contDiff
  have hf_cs : HasCompactSupport f := hasCompactSupport_firstOrderApply A₀ u.hasCompactSupport
  obtain ⟨R₀, hR₀_ball⟩ := hf_cs.isCompact.isBounded.subset_ball (0 : E₀)
  have hf_zero_of_norm_ge {s : ℝ} {x' : H} (hs : max R₀ 0 < |s| ∨ max R₀ 0 < ‖x'‖) :
      f (WithLp.toLp 2 (s, x')) = 0 := by
    apply image_eq_zero_of_notMem_tsupport; intro hmem
    have hb := mem_ball_zero_iff.mp (hR₀_ball hmem)
    have hpos : 0 < R₀ := (norm_nonneg _).trans_lt hb
    have hsq : s ^ 2 + ‖x'‖ ^ 2 < R₀ ^ 2 := by
      have h1 : ‖WithLp.toLp 2 (s, x')‖ ^ 2 < R₀ ^ 2 :=
        pow_lt_pow_left₀ hb (norm_nonneg _) (by positivity)
      rwa [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] at h1
    rcases hs with hs1 | hx1
    · have hR0 : R₀ < |s| := (le_max_left R₀ 0).trans_lt hs1
      nlinarith [sq_abs s, sq_nonneg ‖x'‖]
    · have hR0 : R₀ < ‖x'‖ := (le_max_left R₀ 0).trans_lt hx1
      nlinarith [sq_nonneg s]
  have hlint_box_le (t₀ S : ℝ) :
      ∫⁻ x' : H, ∫⁻ s in Ioc t₀ S, ‖f (WithLp.toLp 2 (s, x'))‖ₑ ≤ eLpNorm f 1 volume := by
    have hmeas_f : Measurable fun p : ℝ × H ↦ ‖f (WithLp.toLp 2 p)‖ₑ :=
      continuous_measurable_eNorm
        (hf_cd.continuous.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.continuous)
    rw [← lintegral_prod_symm _ hmeas_f.aemeasurable,
      ← Measure.restrict_univ (μ := (volume : Measure H)), Measure.prod_restrict]
    calc ∫⁻ p in (Ioc t₀ S) ×ˢ univ, ‖f (WithLp.toLp 2 p)‖ₑ ∂(volume.prod volume)
        ≤ ∫⁻ p : ℝ × H, ‖f (WithLp.toLp 2 p)‖ₑ ∂(volume.prod volume) :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ z : E₀, ‖f z‖ₑ :=
          (WithLp.volume_preserving_toLp ℝ H).lintegral_comp
            (continuous_measurable_eNorm hf_cd.continuous)
      _ = eLpNorm f 1 volume :=
          (eLpNorm_one_eq_lintegral_eNorm hf_cd.continuous.aestronglyMeasurable).symm
  have hslice_tau (t₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
      let g : H → ℝ := fun x' ↦ φ (WithLp.toLp 2 (t₀, x'))
      ‖∫ x' : H, ⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ * g x'‖ₑ ≤
        ENNReal.ofReal C₁ * (∫⁻ x' : H, ‖f (WithLp.toLp 2 (t₀, x'))‖ₑ) *
            ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ))) *
            eLpNorm (fderiv ℝ g) (d : ℝ≥0∞) volume +
          ENNReal.ofReal C₂ * eLpNorm f 1 volume * ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) *
            eLpNorm (fderiv ℝ g) (d : ℝ≥0∞) volume := by
    intro g
    have hg_cd : ContDiff ℝ ∞ g :=
      (φ.smooth ⊤).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.contDiff.comp
        (contDiff_const.prodMk contDiff_id))
    set D_g : ℝ≥0∞ := eLpNorm (fderiv ℝ g) (d : ℝ≥0∞) volume
    set S_f : ℝ≥0∞ := ∫⁻ x' : H, ‖f (WithLp.toLp 2 (t₀, x'))‖ₑ
    let Ψ₀ : ℝ → H → ℝ := fun σ y' ↦ ∫ z', ρ.normed volume z' * g (y' - σ • z')
    let Ψ : ℝ → H → ℝ := fun s y' ↦ Ψ₀ (s + (τ - t₀)) y'
    have hΨ_t₀ (x' : H) : Ψ t₀ x' = Ψ₀ τ x' := by dsimp [Ψ]; ring_nf
    have hΨ₀_cd : ContDiff ℝ ∞ Ψ₀.uncurry := by
      set k := tsupport (ρ.normed (volume : Measure H))
      have hset (p : ℝ × H) : ∫ z' in k, ρ.normed volume z' * g (p.2 - p.1 • z') = Ψ₀ p.1 p.2 :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z' hz' ↦ by
          simp [image_eq_zero_of_notMem_tsupport hz']
      have hcd_u : ContDiff ℝ ∞
          (Function.uncurry fun (p : ℝ × H) (z' : H) ↦ ρ.normed volume z' * g (p.2 - p.1 • z')) :=
        (ρ.contDiff_normed.comp contDiff_snd).mul
          (hg_cd.comp (contDiff_fst.snd.sub (contDiff_fst.fst.smul contDiff_snd)))
      have hp := hcd_u.parametric_integral (μ := volume)
        (ρ.hasCompactSupport_normed (μ := volume)).isCompact Subset.rfl
        ((ρ.hasCompactSupport_normed (μ := volume)).isCompact.measure_lt_top (μ := volume)).ne
      have hset_u : (fun p : ℝ × H ↦ ∫ z' in k, ρ.normed volume z' * g (p.2 - p.1 • z')) =
          Ψ₀.uncurry := funext hset
      rwa [hset_u] at hp
    have hΨ_cd_s (x' : H) : ContDiff ℝ ∞ (fun s ↦ Ψ s x') :=
      hΨ₀_cd.comp ((contDiff_id.add contDiff_const).prodMk contDiff_const)
    have hΨ_cd_x (s : ℝ) : ContDiff ℝ ∞ (Ψ s) :=
      hΨ₀_cd.comp (contDiff_const.prodMk contDiff_id)
    have hf_slice_cs (s : ℝ) : HasCompactSupport (fun x' : H ↦ f (WithLp.toLp 2 (s, x'))) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : H) (max R₀ 0 + 1)) fun x' hx' ↦ ?_
      rw [mem_closedBall_zero_iff]; by_contra! hgt
      exact Function.mem_support.mp hx' (hf_zero_of_norm_ge (.inr (by linarith)))
    have hint_near : Integrable
        (fun x' : H ↦ ⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ * (g x' - Ψ t₀ x')) volume :=
      (((hf_cd.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.contDiff.comp
        (contDiff_const.prodMk contDiff_id))).continuous.inner continuous_const).mul
        (hg_cd.continuous.sub (hΨ_cd_x t₀).continuous)).integrable_of_hasCompactSupport
        (((hf_slice_cs t₀).comp_left (g := fun y ↦ ⟪y, w⟫_ℝ) (inner_zero_left w)).mul_right)
    have hint_moll : Integrable
        (fun x' : H ↦ ⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ * Ψ t₀ x') volume :=
      (((hf_cd.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.contDiff.comp
        (contDiff_const.prodMk contDiff_id))).continuous.inner continuous_const).mul
        (hΨ_cd_x t₀).continuous).integrable_of_hasCompactSupport
        (((hf_slice_cs t₀).comp_left (g := fun y ↦ ⟪y, w⟫_ℝ) (inner_zero_left w)).mul_right)
    have hsplit_int : ∫ x' : H, ⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ * g x' =
        (∫ x' : H, ⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ * (g x' - Ψ t₀ x')) +
          ∫ x' : H, ⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ * Ψ t₀ x' := by
      rw [← integral_add hint_near hint_moll]
      exact integral_congr_ae (.of_forall fun x' ↦ by ring)
    have hnear_bd : ‖∫ x' : H, ⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ * (g x' - Ψ t₀ x')‖ₑ ≤
        ENNReal.ofReal C₁ * S_f * ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ))) * D_g := by
      have hpt (x' : H) :
          ‖⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ * (g x' - Ψ t₀ x')‖ₑ ≤
            ‖f (WithLp.toLp 2 (t₀, x'))‖ₑ *
              (ENNReal.ofReal C₁ * ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ))) * D_g) := by
        rw [eNorm_mul, hΨ_t₀]
        have hin : ‖⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ‖ₑ ≤
            ‖f (WithLp.toLp 2 (t₀, x'))‖ₑ * ‖w‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (norm_nonneg _), Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)
        calc ‖⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ‖ₑ * ‖g x' - Ψ₀ τ x'‖ₑ
            ≤ (‖f (WithLp.toLp 2 (t₀, x'))‖ₑ * ‖w‖ₑ) *
                (ENNReal.ofReal C_M * ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ))) * D_g) :=
              mul_le_mul' hin (hMorrey hg_cd τ hτ x')
          _ = ‖f (WithLp.toLp 2 (t₀, x'))‖ₑ *
                ((ENNReal.ofReal C_M * ‖w‖ₑ) *
                  ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ))) * D_g) := by ring
          _ ≤ ‖f (WithLp.toLp 2 (t₀, x'))‖ₑ *
                (ENNReal.ofReal C₁ * ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ))) * D_g) := by
              gcongr
              rw [← ofReal_norm, ← ENNReal.ofReal_mul hCM_pos.le]
              exact ENNReal.ofReal_le_ofReal (by dsimp [C₁]; linarith)
      have hf_sl_meas : AEStronglyMeasurable (fun x' : H ↦ f (WithLp.toLp 2 (t₀, x'))) volume :=
        (hf_cd.continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.continuous.comp
            (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      calc ‖∫ x' : H, ⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ * (g x' - Ψ t₀ x')‖ₑ
          ≤ ∫⁻ x' : H, ‖⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ * (g x' - Ψ t₀ x')‖ₑ :=
            eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ x' : H, ‖f (WithLp.toLp 2 (t₀, x'))‖ₑ *
              (ENNReal.ofReal C₁ * ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ))) * D_g) :=
            lintegral_mono hpt
        _ = S_f * (ENNReal.ofReal C₁ * ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ))) * D_g) :=
            lintegral_mul_const'' _ hf_sl_meas.eNorm
        _ = ENNReal.ofReal C₁ * S_f * ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ))) * D_g := by ring
    set S : ℝ := max (t₀ + 1) (max R₀ 0 + 2)
    have htS : t₀ ≤ S := (lt_of_lt_of_le (by linarith) (le_max_left _ _)).le
    have hS_vanish_f {s : ℝ} (hs : S - 1 < s) (x' : H) : f (WithLp.toLp 2 (s, x')) = 0 := by
      apply hf_zero_of_norm_ge (.inl ?_)
      have h1 : max R₀ 0 + 2 ≤ S := le_max_right _ _
      have hpos : 0 < s := by linarith [le_max_right R₀ 0]
      rw [abs_of_pos hpos]; linarith
    have hS0_clm (L : W →L[ℝ] ℝ) (x' : H) (k : ℕ) :
        iteratedDeriv k (fun s ↦ L (f (WithLp.toLp 2 (s, x')))) S = 0 := by
      have hev : (fun s ↦ L (f (WithLp.toLp 2 (s, x')))) =ᶠ[𝓝 S] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds (show S - 1 < S by linarith)] with s hs
        rw [hS_vanish_f hs x', map_zero]
      rw [hev.iteratedDeriv k |>.eq_of_nhds, iteratedDeriv_const]; simp
    have hS0_prod (x' : H) (k : ℕ) :
        iteratedDeriv k (fun s ↦ ⟪f (WithLp.toLp 2 (s, x')), w⟫_ℝ * Ψ s x') S = 0 := by
      have hev : (fun s ↦ ⟪f (WithLp.toLp 2 (s, x')), w⟫_ℝ * Ψ s x') =ᶠ[𝓝 S] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds (show S - 1 < S by linarith)] with s hs
        rw [hS_vanish_f hs x', inner_zero_left, zero_mul]
      rw [hev.iteratedDeriv k |>.eq_of_nhds, iteratedDeriv_const]; simp
    have htaylor_pt (x' : H) :
        ⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ * Ψ t₀ x' = 1 / (Nat.factorial (2 * m - 1) : ℝ) *
            ∫ s in t₀..S, (s - t₀) ^ (2 * m - 1) *
              iteratedDeriv (2 * m) (fun r ↦ ⟪f (WithLp.toLp 2 (r, x')), w⟫_ℝ * Ψ r x') s := by
      have hf_s : ContDiff ℝ ∞ (fun r ↦ ⟪f (WithLp.toLp 2 (r, x')), w⟫_ℝ) :=
        (innerSLFlip ℝ w).contDiff.comp (hf_cd.comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.contDiff.comp
            (contDiff_id.prodMk contDiff_const)))
      have ht :=
        taylor_ibp_zero_right (t₀ := t₀) (hf_s.mul (hΨ_cd_s x')) (hS0_prod x') (2 * m) h2m_pos
      have hsign : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      rwa [hsign] at ht
    let term_j (j : ℕ) (x' : H) : ℝ :=
      ((2 * m).choose j : ℝ) * ∫ s in t₀..S, (s - t₀) ^ (2 * m - 1) *
          iteratedDeriv j (fun r ↦ ⟪f (WithLp.toLp 2 (r, x')), w⟫_ℝ) s *
          iteratedDeriv (2 * m - j) (fun r ↦ Ψ r x') s
    have hleib_pt (x' : H) :
        ∫ s in t₀..S, (s - t₀) ^ (2 * m - 1) *
            iteratedDeriv (2 * m) (fun r ↦ ⟪f (WithLp.toLp 2 (r, x')), w⟫_ℝ * Ψ r x') s =
          (∑ j ∈ Finset.range (2 * m), term_j j x') + term_j (2 * m) x' := by
      have hf_s : ContDiff ℝ ∞ (fun r ↦ ⟪f (WithLp.toLp 2 (r, x')), w⟫_ℝ) :=
        (innerSLFlip ℝ w).contDiff.comp (hf_cd.comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.contDiff.comp
            (contDiff_id.prodMk contDiff_const)))
      have hexp (s : ℝ) :
          (s - t₀) ^ (2 * m - 1) *
              iteratedDeriv (2 * m) (fun r ↦ ⟪f (WithLp.toLp 2 (r, x')), w⟫_ℝ * Ψ r x') s =
            ∑ j ∈ Finset.range (2 * m + 1), ((2 * m).choose j : ℝ) * ((s - t₀) ^ (2 * m - 1) *
                iteratedDeriv j (fun r ↦ ⟪f (WithLp.toLp 2 (r, x')), w⟫_ℝ) s *
                iteratedDeriv (2 * m - j) (fun r ↦ Ψ r x') s) := by
        change (s - t₀) ^ (2 * m - 1) *
          iteratedDeriv (2 * m) (((fun r ↦ ⟪f (WithLp.toLp 2 (r, x')), w⟫_ℝ) *
            (fun r ↦ Ψ r x'))) s = _
        rw [← iteratedDerivWithin_univ, iteratedDerivWithin_mul (mem_univ s) uniqueDiffOn_univ
            ((hf_s.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt)
            (((hΨ_cd_s x').of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [iteratedDerivWithin_univ]; ring
      simp_rw [hexp]
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul]
        exact Finset.sum_range_succ (fun j ↦ term_j j x') (2 * m)
      · intro j _
        have hc_j : Continuous (fun s ↦ ((2 * m).choose j : ℝ) * ((s - t₀) ^ (2 * m - 1) *
            iteratedDeriv j (fun r ↦ ⟪f (WithLp.toLp 2 (r, x')), w⟫_ℝ) s *
            iteratedDeriv (2 * m - j) (fun r ↦ Ψ r x') s)) :=
          continuous_const.mul ((((continuous_id.sub continuous_const).pow (2 * m - 1)).mul
            (contDiff_iteratedDeriv_smooth hf_s j).continuous).mul
              (contDiff_iteratedDeriv_smooth (hΨ_cd_s x') (2 * m - j)).continuous)
        exact hc_j.intervalIntegrable t₀ S
    have hL_zero_x (L : W →L[ℝ] ℝ) (q : ℕ) (s : ℝ) {x' : H} (hx' : max R₀ 0 + 1 < ‖x'‖) :
        iteratedDeriv q (fun r ↦ L (f (WithLp.toLp 2 (r, x')))) s = 0 := by
      have h0 (r : ℝ) : L (f (WithLp.toLp 2 (r, x'))) = 0 := by
        rw [hf_zero_of_norm_ge (.inr (by linarith)), map_zero]
      rw [funext h0, iteratedDeriv_const]; split_ifs <;> rfl
    have hterm_j_supp (j : ℕ) : HasCompactSupport (term_j j) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : H) (max R₀ 0 + 1)) fun x' hx' ↦ ?_
      rw [mem_closedBall_zero_iff]; by_contra! hgt
      apply Function.mem_support.mp hx'
      dsimp only [term_j]
      have h0 (s : ℝ) : (s - t₀) ^ (2 * m - 1) *
          iteratedDeriv j (fun r ↦ ⟪f (WithLp.toLp 2 (r, x')), w⟫_ℝ) s *
          iteratedDeriv (2 * m - j) (fun r ↦ Ψ r x') s = 0 := by
        rw [show (fun r ↦ ⟪f (WithLp.toLp 2 (r, x')), w⟫_ℝ) =
          fun r ↦ innerSLFlip ℝ w (f (WithLp.toLp 2 (r, x'))) from rfl,
          hL_zero_x (innerSLFlip ℝ w) j s hgt]
        ring
      simp_rw [h0]; simp
    have hterm_j_cont (j : ℕ) : Continuous (term_j j) := by
      dsimp only [term_j]; refine continuous_const.mul ?_
      simp_rw [intervalIntegral.integral_of_le htS]
      have hfj_cd := contDiff_iteratedDeriv_fst_withLp ((innerSLFlip ℝ w).contDiff.comp hf_cd) j
      have hΨj_cd := contDiff_iteratedDeriv_fst_prod hΨ₀_cd (τ - t₀) (2 * m - j)
      have hswap : ContDiff ℝ ∞ (fun p : H × ℝ ↦ (p.2, p.1)) := contDiff_snd.prodMk contDiff_fst
      have hcd_all : ContDiff ℝ ∞ (Function.uncurry fun (x' : H) (s : ℝ) ↦
          (s - t₀) ^ (2 * m - 1) * iteratedDeriv j (fun r ↦ ⟪f (WithLp.toLp 2 (r, x')), w⟫_ℝ) s *
            iteratedDeriv (2 * m - j) (fun r ↦ Ψ r x') s) :=
        (((contDiff_snd.sub contDiff_const).pow _).mul
          (hfj_cd.comp hswap)).mul (hΨj_cd.comp hswap)
      exact (hcd_all.parametric_integral (μ := volume) isCompact_Icc Ioc_subset_Icc_self
        measure_Ioc_lt_top.ne).continuous
    have hclm_mixed_bd (L : W →L[ℝ] ℝ) (j b : ℕ) (β : Fin n → ℕ)
        (hj_le : j ≤ 2 * m - 1) (hjb : j + b + (∑ i, β i) = 2 * m) :
        ‖∫ x' : H, ∫ s in t₀..S, (s - t₀) ^ (2 * m - 1) *
            iteratedDeriv j (fun r ↦ L (f (WithLp.toLp 2 (r, x')))) s *
            iteratedDeriv b (fun r ↦ iteratedCoordDerivFun β (Ψ r) x') s‖ₑ ≤
          ENNReal.ofReal (‖L‖ * ∑ q ∈ Finset.range (j + 1),
              ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)) *
            eLpNorm f 1 volume *
            ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g := by
      have hG_eq (x' : H) (r : ℝ) :
          iteratedCoordDerivFun β (Ψ r) x' =
            iteratedCoordDerivFun β (Ψ₀ (r + (τ - t₀))) x' := rfl
      have hΨβ_cd (x' : H) : ContDiff ℝ ∞ (fun r ↦ iteratedCoordDerivFun β (Ψ r) x') := by
        have h1 (r : ℝ) : iteratedCoordDerivFun β (Ψ r) x' =
            ∫ z', ρ.normed volume z' *
              iteratedCoordDerivFun β g (x' - (r + (τ - t₀)) • z') :=
          iteratedCoordDerivFun_integral_compact_kernel β
            ρ.contDiff_normed (ρ.hasCompactSupport_normed (μ := volume)) hg_cd (r + (τ - t₀)) x'
        simp_rw [h1]
        set k := tsupport (ρ.normed (volume : Measure H))
        have hset (r : ℝ) : ∫ z' in k, ρ.normed volume z' *
              iteratedCoordDerivFun β g (x' - (r + (τ - t₀)) • z') =
            ∫ z', ρ.normed volume z' *
              iteratedCoordDerivFun β g (x' - (r + (τ - t₀)) • z') :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun z' hz' ↦ by
            simp [image_eq_zero_of_notMem_tsupport hz']
        have hcd_u : ContDiff ℝ ∞ (Function.uncurry fun (r : ℝ) (z' : H) ↦
            ρ.normed volume z' * iteratedCoordDerivFun β g (x' - (r + (τ - t₀)) • z')) :=
          (ρ.contDiff_normed.comp contDiff_snd).mul
            ((contDiff_iteratedCoordDerivFun β hg_cd).comp
              (contDiff_const.sub ((contDiff_fst.add contDiff_const).smul contDiff_snd)))
        have hp := hcd_u.parametric_integral (μ := volume)
          (ρ.hasCompactSupport_normed (μ := volume)).isCompact Subset.rfl
          ((ρ.hasCompactSupport_normed (μ := volume)).isCompact.measure_lt_top (μ := volume)).ne
        rwa [funext hset] at hp
      have hpt_x (x' : H) :
          ‖∫ s in t₀..S, (s - t₀) ^ (2 * m - 1) *
              iteratedDeriv j (fun r ↦ L (f (WithLp.toLp 2 (r, x')))) s *
              iteratedDeriv b (fun r ↦ iteratedCoordDerivFun β (Ψ r) x') s‖ₑ ≤
            (∫⁻ s in Ioc t₀ S, ‖f (WithLp.toLp 2 (s, x'))‖ₑ) *
              (ENNReal.ofReal (‖L‖ * ∑ q ∈ Finset.range (j + 1),
                  ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)) *
                ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g) := by
        have hfL_s : ContDiff ℝ ∞ (fun r ↦ L (f (WithLp.toLp 2 (r, x')))) :=
          L.contDiff.comp (hf_cd.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.contDiff.comp
            (contDiff_id.prodMk contDiff_const)))
        have hG_s : ContDiff ℝ ∞ (iteratedDeriv b (fun r ↦ iteratedCoordDerivFun β (Ψ r) x')) :=
          contDiff_iteratedDeriv_smooth (hΨβ_cd x') b
        rw [ibp_iteratedDeriv_left_zero_right hfL_s hG_s S (hS0_clm L x') hj_le,
          intervalIntegral.integral_of_le htS, eNorm_mul,
          show ‖(-1 : ℝ) ^ j‖ₑ = 1 by simp, one_mul]
        have hpt_s (s : ℝ) (hs : s ∈ Ioc t₀ S) :
            ‖L (f (WithLp.toLp 2 (s, x'))) *
                iteratedDeriv j (fun r ↦ (r - t₀) ^ (2 * m - 1) *
                  iteratedDeriv b (fun u ↦ iteratedCoordDerivFun β (Ψ u) x') r) s‖ₑ ≤
              ‖f (WithLp.toLp 2 (s, x'))‖ₑ *
                (ENNReal.ofReal (‖L‖ * ∑ q ∈ Finset.range (j + 1),
                    ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)) *
                  ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g) := by
          rw [eNorm_mul]
          have hL_le : ‖L (f (WithLp.toLp 2 (s, x')))‖ₑ ≤
              ‖f (WithLp.toLp 2 (s, x'))‖ₑ * ENNReal.ofReal ‖L‖ := by
            rw [← ofReal_norm, ← ofReal_norm, mul_comm, ← ENNReal.ofReal_mul (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (L.le_opNorm _)
          have hmul_der :
              iteratedDeriv j (fun r ↦ (r - t₀) ^ (2 * m - 1) *
                  iteratedDeriv b (fun u ↦ iteratedCoordDerivFun β (Ψ u) x') r) s =
                ∑ q ∈ Finset.range (j + 1),
                  (j.choose q : ℝ) * (((2 * m - 1).descFactorial q : ℝ) *
                    (s - t₀) ^ (2 * m - 1 - q)) *
                    iteratedDeriv (j - q + b)
                      (fun σ ↦ iteratedCoordDerivFun β (Ψ₀ σ) x') (s + (τ - t₀)) := by
            change iteratedDeriv j (((fun r : ℝ ↦ (r - t₀) ^ (2 * m - 1)) *
              iteratedDeriv b (fun u ↦ iteratedCoordDerivFun β (Ψ u) x'))) s = _
            have hp_pow : ContDiff ℝ ∞ (fun r : ℝ ↦ (r - t₀) ^ (2 * m - 1)) :=
              (contDiff_id.sub contDiff_const).pow _
            rw [← iteratedDerivWithin_univ,
              iteratedDerivWithin_mul (mem_univ s) uniqueDiffOn_univ
                ((hp_pow.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt)
                ((hG_s.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt)]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp only [iteratedDerivWithin_univ]
            have hit_add : iteratedDeriv (j - q)
                (iteratedDeriv b (fun u ↦ iteratedCoordDerivFun β (Ψ u) x')) s =
                iteratedDeriv (j - q + b) (fun u ↦ iteratedCoordDerivFun β (Ψ u) x') s := by
              simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
            rw [iteratedDeriv_sub_pow_eq, hit_add, funext (hG_eq x'),
              congrFun (iteratedDeriv_comp_add_const (n := j - q + b)
                (f := fun σ ↦ iteratedCoordDerivFun β (Ψ₀ σ) x') (s := τ - t₀)) s]
          rw [hmul_der]
          have hsum_bd :
              ‖∑ q ∈ Finset.range (j + 1),
                  (j.choose q : ℝ) * (((2 * m - 1).descFactorial q : ℝ) *
                    (s - t₀) ^ (2 * m - 1 - q)) *
                    iteratedDeriv (j - q + b)
                      (fun σ ↦ iteratedCoordDerivFun β (Ψ₀ σ) x') (s + (τ - t₀))‖ₑ ≤
                ENNReal.ofReal (∑ q ∈ Finset.range (j + 1),
                    ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)) *
                  ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g := by
            refine (eNorm_sum_le _ _).trans ?_
            have hq_bd (q : ℕ) (hq : q ∈ Finset.range (j + 1)) :
                ‖(j.choose q : ℝ) * (((2 * m - 1).descFactorial q : ℝ) *
                    (s - t₀) ^ (2 * m - 1 - q)) *
                    iteratedDeriv (j - q + b)
                      (fun σ ↦ iteratedCoordDerivFun β (Ψ₀ σ) x') (s + (τ - t₀))‖ₑ ≤
                  ENNReal.ofReal ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D) *
                    ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g := by
              have hqj : q ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
              have hσ_pos : 0 < s + (τ - t₀) := by linarith [hs.1]
              have hder0 := hBD_unif (a := j - q + b) (β := β) (by omega) (by omega) (by omega)
                hg_cd hσ_pos x'
              have hexp_sum :
                  (1 : ℝ) / (d : ℝ) - ((j - q + b : ℕ) : ℝ) - ((∑ i, β i : ℕ) : ℝ) =
                    (1 : ℝ) / (d : ℝ) - ((2 * m - q : ℕ) : ℝ) := by
                have hnat : (j - q + b) + ∑ i, β i = 2 * m - q := by omega
                have hc : (((j - q + b) + ∑ i, β i : ℕ) : ℝ) = ((2 * m - q : ℕ) : ℝ) := by
                  rw [hnat]
                push_cast at hc ⊢; linarith
              rw [hexp_sum] at hder0
              have hpow_le := pow_mul_scale_rpow_le hd2 (P := 2 * m - 1 - q) hτ hs.1.le
              have hp1_eq : (2 * m - 1 - q) + 1 = 2 * m - q := by omega
              rw [hp1_eq] at hpow_le
              rw [show (j.choose q : ℝ) * (((2 * m - 1).descFactorial q : ℝ) *
                    (s - t₀) ^ (2 * m - 1 - q)) *
                    iteratedDeriv (j - q + b)
                      (fun σ ↦ iteratedCoordDerivFun β (Ψ₀ σ) x') (s + (τ - t₀)) =
                  ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ)) *
                    ((s - t₀) ^ (2 * m - 1 - q) *
                      iteratedDeriv (j - q + b)
                        (fun σ ↦ iteratedCoordDerivFun β (Ψ₀ σ) x') (s + (τ - t₀))) by ring,
                eNorm_mul, Real.eNorm_of_nonneg (by positivity), eNorm_mul]
              calc ENNReal.ofReal ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ)) *
                    (‖(s - t₀) ^ (2 * m - 1 - q)‖ₑ *
                      ‖iteratedDeriv (j - q + b)
                        (fun σ ↦ iteratedCoordDerivFun β (Ψ₀ σ) x') (s + (τ - t₀))‖ₑ)
                  ≤ ENNReal.ofReal ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ)) *
                      (‖(s - t₀) ^ (2 * m - 1 - q)‖ₑ *
                        (ENNReal.ofReal B_D * ENNReal.ofReal ((s + (τ - t₀)) ^
                          ((1 : ℝ) / (d : ℝ) - ((2 * m - q : ℕ) : ℝ))) * D_g)) := by gcongr
                _ = (ENNReal.ofReal ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ)) *
                      ENNReal.ofReal B_D) *
                      (‖(s - t₀) ^ (2 * m - 1 - q)‖ₑ * ENNReal.ofReal ((s + (τ - t₀)) ^
                        ((1 : ℝ) / (d : ℝ) - ((2 * m - q : ℕ) : ℝ)))) * D_g := by ring
                _ ≤ ENNReal.ofReal ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D) *
                      ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g := by
                    rw [← ENNReal.ofReal_mul (by positivity)]; gcongr
            refine (Finset.sum_le_sum hq_bd).trans_eq ?_
            rw [← Finset.sum_mul, ← Finset.sum_mul,
              ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
          calc ‖L (f (WithLp.toLp 2 (s, x')))‖ₑ * _
              ≤ (‖f (WithLp.toLp 2 (s, x'))‖ₑ * ENNReal.ofReal ‖L‖) *
                  (ENNReal.ofReal (∑ q ∈ Finset.range (j + 1),
                      ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)) *
                    ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g) :=
                mul_le_mul' hL_le hsum_bd
            _ = ‖f (WithLp.toLp 2 (s, x'))‖ₑ *
                  (ENNReal.ofReal (‖L‖ * ∑ q ∈ Finset.range (j + 1),
                      ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)) *
                    ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g) := by
                rw [ENNReal.ofReal_mul (norm_nonneg _)]; ring
        have hmeas_fs : Measurable (fun s ↦ ‖f (WithLp.toLp 2 (s, x'))‖ₑ) :=
          continuous_measurable_eNorm
            (hf_cd.continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.continuous.comp
              (continuous_id.prodMk continuous_const)))
        calc ‖∫ s in Ioc t₀ S, L (f (WithLp.toLp 2 (s, x'))) *
                iteratedDeriv j (fun r ↦ (r - t₀) ^ (2 * m - 1) *
                  iteratedDeriv b (fun u ↦ iteratedCoordDerivFun β (Ψ u) x') r) s‖ₑ
            ≤ ∫⁻ s in Ioc t₀ S, ‖L (f (WithLp.toLp 2 (s, x'))) *
                iteratedDeriv j (fun r ↦ (r - t₀) ^ (2 * m - 1) *
                  iteratedDeriv b (fun u ↦ iteratedCoordDerivFun β (Ψ u) x') r) s‖ₑ :=
              eNorm_integral_le_lintegral_eNorm _
          _ ≤ ∫⁻ s in Ioc t₀ S, ‖f (WithLp.toLp 2 (s, x'))‖ₑ *
                (ENNReal.ofReal (‖L‖ * ∑ q ∈ Finset.range (j + 1),
                    ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)) *
                  ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g) :=
              setLIntegral_mono' measurableSet_Ioc hpt_s
          _ = (∫⁻ s in Ioc t₀ S, ‖f (WithLp.toLp 2 (s, x'))‖ₑ) *
                (ENNReal.ofReal (‖L‖ * ∑ q ∈ Finset.range (j + 1),
                    ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)) *
                  ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g) :=
              lintegral_mul_const _ hmeas_fs
      have hmeas_fp0 : Measurable fun p : ℝ × H ↦ ‖f (WithLp.toLp 2 p)‖ₑ :=
        continuous_measurable_eNorm
          (hf_cd.continuous.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.continuous)
      have hmeas_int_s :
          Measurable (fun x' : H ↦ ∫⁻ s in Ioc t₀ S, ‖f (WithLp.toLp 2 (s, x'))‖ₑ) :=
        hmeas_fp0.lintegral_prod_left'
      calc ‖∫ x' : H, ∫ s in t₀..S, (s - t₀) ^ (2 * m - 1) *
              iteratedDeriv j (fun r ↦ L (f (WithLp.toLp 2 (r, x')))) s *
              iteratedDeriv b (fun r ↦ iteratedCoordDerivFun β (Ψ r) x') s‖ₑ
          ≤ ∫⁻ x' : H, ‖∫ s in t₀..S, (s - t₀) ^ (2 * m - 1) *
              iteratedDeriv j (fun r ↦ L (f (WithLp.toLp 2 (r, x')))) s *
              iteratedDeriv b (fun r ↦ iteratedCoordDerivFun β (Ψ r) x') s‖ₑ :=
            eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ x' : H, (∫⁻ s in Ioc t₀ S, ‖f (WithLp.toLp 2 (s, x'))‖ₑ) *
              (ENNReal.ofReal (‖L‖ * ∑ q ∈ Finset.range (j + 1),
                  ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)) *
                ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g) := lintegral_mono hpt_x
        _ = (∫⁻ x' : H, ∫⁻ s in Ioc t₀ S, ‖f (WithLp.toLp 2 (s, x'))‖ₑ) *
              (ENNReal.ofReal (‖L‖ * ∑ q ∈ Finset.range (j + 1),
                  ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)) *
                ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g) :=
            lintegral_mul_const _ hmeas_int_s
        _ ≤ eLpNorm f 1 volume *
              (ENNReal.ofReal (‖L‖ * ∑ q ∈ Finset.range (j + 1),
                  ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)) *
                ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g) := by
            gcongr; exact hlint_box_le t₀ S
        _ = _ := by ring
    have hlow_sum_bd :
        ‖∑ j ∈ Finset.range (2 * m), ∫ x' : H, term_j j x'‖ₑ ≤
          ENNReal.ofReal C₂_low * eLpNorm f 1 volume *
            ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g := by
      refine (eNorm_sum_le _ _).trans ?_
      have hj_bd (j : ℕ) (hj : j ∈ Finset.range (2 * m)) :
          ‖∫ x' : H, term_j j x'‖ₑ ≤
            ENNReal.ofReal (((2 * m).choose j : ℝ) * ‖w‖ *
              ∑ q ∈ Finset.range (j + 1),
                ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)) *
              eLpNorm f 1 volume *
              ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g := by
        have hj_lt : j < 2 * m := Finset.mem_range.mp hj
        dsimp only [term_j]
        rw [integral_const_mul, eNorm_mul, Real.eNorm_of_nonneg (Nat.cast_nonneg _)]
        have hbd0 := hclm_mixed_bd (innerSLFlip ℝ w) j (2 * m - j) 0 (by omega) (by simp; omega)
        simp only [iteratedCoordDerivFun_zero] at hbd0
        have hnorm_w : ‖innerSLFlip ℝ w‖ ≤ ‖w‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun y ↦
            (abs_real_inner_le_norm y w).trans_eq (mul_comm _ _)
        have hmul_c : ENNReal.ofReal ((2 * m).choose j : ℝ) *
            ENNReal.ofReal (‖innerSLFlip ℝ w‖ * ∑ q ∈ Finset.range (j + 1),
              ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)) ≤
            ENNReal.ofReal (((2 * m).choose j : ℝ) * ‖w‖ * ∑ q ∈ Finset.range (j + 1),
              ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)) := by
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hnorm_w
              (Finset.sum_nonneg fun _ _ ↦ by positivity)) (Nat.cast_nonneg _))
        calc ENNReal.ofReal ((2 * m).choose j : ℝ) * _
            ≤ ENNReal.ofReal ((2 * m).choose j : ℝ) *
                (ENNReal.ofReal (‖innerSLFlip ℝ w‖ * ∑ q ∈ Finset.range (j + 1),
                    ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)) *
                  eLpNorm f 1 volume *
                  ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g) := by gcongr; exact hbd0
          _ = (ENNReal.ofReal ((2 * m).choose j : ℝ) *
                ENNReal.ofReal (‖innerSLFlip ℝ w‖ * ∑ q ∈ Finset.range (j + 1),
                    ((j.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D))) *
                eLpNorm f 1 volume * ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g := by ring
          _ ≤ _ := by gcongr
      refine (Finset.sum_le_sum hj_bd).trans_eq ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    have htop_bd :
        ‖∫ x' : H, term_j (2 * m) x'‖ₑ ≤
          ENNReal.ofReal C₂_top * eLpNorm f 1 volume *
            ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g := by
      have hterm2m_eq (x' : H) : term_j (2 * m) x' =
          ∫ s in Ioc t₀ S, (s - t₀) ^ (2 * m - 1) *
            iteratedDeriv (2 * m) (fun r ↦ ⟪f (WithLp.toLp 2 (r, x')), w⟫_ℝ) s * Ψ s x' := by
        dsimp only [term_j]
        rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
          intervalIntegral.integral_of_le htS]; rfl
      simp_rw [hterm2m_eq]
      have hcont_2m : Continuous (fun p : ℝ × H ↦ (p.1 - t₀) ^ (2 * m - 1) *
          iteratedDeriv (2 * m) (fun r ↦ ⟪f (WithLp.toLp 2 (r, p.2)), w⟫_ℝ) p.1 * Ψ p.1 p.2) :=
        (((continuous_fst.sub continuous_const).pow _).mul
          (contDiff_iteratedDeriv_fst_withLp
            ((innerSLFlip ℝ w).contDiff.comp hf_cd) (2 * m)).continuous).mul
          (hΨ₀_cd.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
      have hint_prod1 := integrable_restrict_Ioc_prod hcont_2m t₀ S (max R₀ 0 + 1)
        fun s x' hx' ↦ by
          rw [show (fun r ↦ ⟪f (WithLp.toLp 2 (r, x')), w⟫_ℝ) =
            fun r ↦ innerSLFlip ℝ w (f (WithLp.toLp 2 (r, x'))) from rfl,
            hL_zero_x (innerSLFlip ℝ w) (2 * m) s hx']; ring
      rw [← integral_prod_symm _ hint_prod1, integral_prod _ hint_prod1]
      let piece (k : Fin (2 * m)) (β : Fin n → ℕ) (s : ℝ) (x' : H) : ℝ :=
        iteratedCoordDerivFun β
          (fun y' ↦ iteratedDeriv k.val (fun t ↦ R_op k β (f (WithLp.toLp 2 (t, y')))) s) x'
      have hfk_cd_x (k : Fin (2 * m)) (β : Fin n → ℕ) (s : ℝ) :
          ContDiff ℝ ∞ (fun y' : H ↦
            iteratedDeriv k.val (fun t ↦ R_op k β (f (WithLp.toLp 2 (t, y')))) s) :=
        (contDiff_iteratedDeriv_fst_withLp ((R_op k β).contDiff.comp hf_cd) k.val).comp
          (contDiff_const.prodMk contDiff_id)
      have hfk_cs_x (k : Fin (2 * m)) (β : Fin n → ℕ) (s : ℝ) :
          HasCompactSupport (fun y' : H ↦
            iteratedDeriv k.val (fun t ↦ R_op k β (f (WithLp.toLp 2 (t, y')))) s) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : H) (max R₀ 0 + 1)) fun y' hy' ↦ ?_
        rw [mem_closedBall_zero_iff]; by_contra! hgt
        exact Function.mem_support.mp hy' (hL_zero_x (R_op k β) k.val s hgt)
      have hslice_ibp (s : ℝ) :
          ∫ x' : H, (s - t₀) ^ (2 * m - 1) *
              iteratedDeriv (2 * m) (fun r ↦ ⟪f (WithLp.toLp 2 (r, x')), w⟫_ℝ) s * Ψ s x' =
            ∑ k : Fin (2 * m), ∑ β ∈ multiIndicesEq n (2 * m - k.val),
              (-1 : ℝ) ^ (∑ i, β i) * ∫ x' : H,
                (s - t₀) ^ (2 * m - 1) *
                  iteratedDeriv k.val (fun t ↦ R_op k β (f (WithLp.toLp 2 (t, x')))) s *
                  iteratedCoordDerivFun β (Ψ s) x' := by
        have hpde_pt (x' : H) :
            (s - t₀) ^ (2 * m - 1) *
                iteratedDeriv (2 * m) (fun r ↦ ⟪f (WithLp.toLp 2 (r, x')), w⟫_ℝ) s * Ψ s x' =
              ∑ k : Fin (2 * m), ∑ β ∈ multiIndicesEq n (2 * m - k.val),
                (s - t₀) ^ (2 * m - 1) * (piece k β s x' * Ψ s x') := by
          rw [hR_pde (u : E₀ → V) u.contDiff s x', Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun β _ ↦ by dsimp [piece]; ring
        simp_rw [hpde_pt]
        have hint_p (k : Fin (2 * m)) (β : Fin n → ℕ) :
            Integrable (fun x' : H ↦
              (s - t₀) ^ (2 * m - 1) * (piece k β s x' * Ψ s x')) volume :=
          (continuous_const.mul
            (((contDiff_iteratedCoordDerivFun β (hfk_cd_x k β s)).continuous).mul
              (hΨ_cd_x s).continuous)).integrable_of_hasCompactSupport
            ((hasCompactSupport_iteratedCoordDerivFun β
              (hfk_cd_x k β s) (hfk_cs_x k β s)).mul_right.mul_left)
        rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun β _ ↦ hint_p k β]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_finsetSum _ fun β _ ↦ hint_p k β]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [integral_const_mul,
          iteratedCoordDerivFun_ibp_right β (hfk_cd_x k β s) (hfk_cs_x k β s) (hΨ_cd_x s),
          ← mul_assoc, mul_comm ((s - t₀) ^ (2 * m - 1)), mul_assoc, ← integral_const_mul]
        exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun x' ↦ by ring))
      simp_rw [hslice_ibp]
      have hΨβ_prod_cont (β : Fin n → ℕ) :
          Continuous (fun p : ℝ × H ↦ iteratedCoordDerivFun β (Ψ p.1) p.2) := by
        have h1 (p : ℝ × H) : iteratedCoordDerivFun β (Ψ p.1) p.2 =
            ∫ z', ρ.normed volume z' *
              iteratedCoordDerivFun β g (p.2 - (p.1 + (τ - t₀)) • z') :=
          iteratedCoordDerivFun_integral_compact_kernel β
            ρ.contDiff_normed (ρ.hasCompactSupport_normed (μ := volume)) hg_cd (p.1 + (τ - t₀)) p.2
        simp_rw [h1]
        set k := tsupport (ρ.normed (volume : Measure H))
        have hset (p : ℝ × H) : ∫ z' in k, ρ.normed volume z' *
              iteratedCoordDerivFun β g (p.2 - (p.1 + (τ - t₀)) • z') =
            ∫ z', ρ.normed volume z' *
              iteratedCoordDerivFun β g (p.2 - (p.1 + (τ - t₀)) • z') :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun z' hz' ↦ by
            simp [image_eq_zero_of_notMem_tsupport hz']
        have hcd_u : ContDiff ℝ ∞ (Function.uncurry fun (p : ℝ × H) (z' : H) ↦
            ρ.normed volume z' *
              iteratedCoordDerivFun β g (p.2 - (p.1 + (τ - t₀)) • z')) :=
          (ρ.contDiff_normed.comp contDiff_snd).mul
            ((contDiff_iteratedCoordDerivFun β hg_cd).comp
              (contDiff_fst.snd.sub
                ((contDiff_fst.fst.add contDiff_const).smul contDiff_snd)))
        have hp := (hcd_u.parametric_integral (μ := volume)
          (ρ.hasCompactSupport_normed (μ := volume)).isCompact Subset.rfl
          ((ρ.hasCompactSupport_normed (μ := volume)).isCompact.measure_lt_top
            (μ := volume)).ne).continuous
        rwa [funext hset] at hp
      have hint_prod2 (k : Fin (2 * m)) (β : Fin n → ℕ) :
          Integrable (fun p : ℝ × H ↦ (p.1 - t₀) ^ (2 * m - 1) *
              iteratedDeriv k.val (fun t ↦ R_op k β (f (WithLp.toLp 2 (t, p.2)))) p.1 *
              iteratedCoordDerivFun β (Ψ p.1) p.2)
            ((volume.restrict (Ioc t₀ S)).prod volume) := by
        have hc : Continuous (fun p : ℝ × H ↦ (p.1 - t₀) ^ (2 * m - 1) *
            iteratedDeriv k.val (fun t ↦ R_op k β (f (WithLp.toLp 2 (t, p.2)))) p.1 *
            iteratedCoordDerivFun β (Ψ p.1) p.2) :=
          (((continuous_fst.sub continuous_const).pow _).mul
            (contDiff_iteratedDeriv_fst_withLp
              ((R_op k β).contDiff.comp hf_cd) k.val).continuous).mul (hΨβ_prod_cont β)
        exact integrable_restrict_Ioc_prod hc t₀ S (max R₀ 0 + 1)
          fun s x' hx' ↦ by rw [hL_zero_x (R_op k β) k.val s hx']; ring
      have hint_s_kβ (k : Fin (2 * m)) (β : Fin n → ℕ) :
          Integrable (fun s : ℝ ↦ (-1 : ℝ) ^ (∑ i, β i) * ∫ x' : H,
              (s - t₀) ^ (2 * m - 1) *
                iteratedDeriv k.val (fun t ↦ R_op k β (f (WithLp.toLp 2 (t, x')))) s *
                iteratedCoordDerivFun β (Ψ s) x')
            (volume.restrict (Ioc t₀ S)) :=
        (hint_prod2 k β).integral_prod_left.const_mul _
      rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun β _ ↦ hint_s_kβ k β]
      refine (eNorm_sum_le _ _).trans ?_
      have hk_bd (k : Fin (2 * m)) (_ : k ∈ Finset.univ) :
          ‖∫ s in Ioc t₀ S, ∑ β ∈ multiIndicesEq n (2 * m - k.val),
              (-1 : ℝ) ^ (∑ i, β i) * ∫ x' : H,
                (s - t₀) ^ (2 * m - 1) *
                  iteratedDeriv k.val (fun t ↦ R_op k β (f (WithLp.toLp 2 (t, x')))) s *
                  iteratedCoordDerivFun β (Ψ s) x'‖ₑ ≤
            ENNReal.ofReal (∑ β ∈ multiIndicesEq n (2 * m - k.val),
                ‖R_op k β‖ * ∑ q ∈ Finset.range (k.val + 1),
                  ((k.val.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)) *
              eLpNorm f 1 volume *
              ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g := by
        rw [integral_finsetSum _ fun β _ ↦ hint_s_kβ k β]
        refine (eNorm_sum_le _ _).trans ?_
        have hβ_bd (β : Fin n → ℕ) (hβ : β ∈ multiIndicesEq n (2 * m - k.val)) :
            ‖∫ s in Ioc t₀ S, (-1 : ℝ) ^ (∑ i, β i) * ∫ x' : H,
                (s - t₀) ^ (2 * m - 1) *
                  iteratedDeriv k.val (fun t ↦ R_op k β (f (WithLp.toLp 2 (t, x')))) s *
                  iteratedCoordDerivFun β (Ψ s) x'‖ₑ ≤
              ENNReal.ofReal (‖R_op k β‖ * ∑ q ∈ Finset.range (k.val + 1),
                  ((k.val.choose q : ℝ) * ((2 * m - 1).descFactorial q : ℝ) * B_D)) *
                 eLpNorm f 1 volume *
                 ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g := by
          rw [integral_const_mul, eNorm_mul, show ‖(-1 : ℝ) ^ (∑ i, β i)‖ₑ = 1 by simp, one_mul,
            ← integral_prod _ (hint_prod2 k β), integral_prod_symm _ (hint_prod2 k β)]
          simp_rw [← intervalIntegral.integral_of_le htS]
          have hsum_β : ∑ i, β i = 2 * m - k.val := mem_multiIndicesEq.mp hβ
          have hk_le : k.val ≤ 2 * m - 1 := by omega
          simpa only [iteratedDeriv_zero] using
            hclm_mixed_bd (R_op k β) k.val 0 β hk_le (by omega)
        refine (Finset.sum_le_sum hβ_bd).trans_eq ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
          ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      refine (Finset.sum_le_sum hk_bd).trans_eq ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    have hmoll_bd :
        ‖∫ x' : H, ⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ * Ψ t₀ x'‖ₑ ≤
          ENNReal.ofReal C₂ * eLpNorm f 1 volume *
            ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g := by
      simp_rw [htaylor_pt]
      rw [integral_const_mul]
      simp_rw [hleib_pt]
      rw [integral_add
        (integrable_finsetSum _ fun j _ ↦
          (hterm_j_cont j).integrable_of_hasCompactSupport (hterm_j_supp j))
        ((hterm_j_cont (2 * m)).integrable_of_hasCompactSupport (hterm_j_supp (2 * m))),
        integral_finsetSum _ fun j _ ↦
          (hterm_j_cont j).integrable_of_hasCompactSupport (hterm_j_supp j),
        eNorm_mul, Real.eNorm_of_nonneg (by positivity)]
      calc ENNReal.ofReal (1 / (Nat.factorial (2 * m - 1) : ℝ)) *
            ‖(∑ j ∈ Finset.range (2 * m), ∫ x' : H, term_j j x') +
              ∫ x' : H, term_j (2 * m) x'‖ₑ
          ≤ ENNReal.ofReal (1 / (Nat.factorial (2 * m - 1) : ℝ)) *
              (‖∑ j ∈ Finset.range (2 * m), ∫ x' : H, term_j j x'‖ₑ +
                ‖∫ x' : H, term_j (2 * m) x'‖ₑ) := by
            gcongr; exact eNorm_add_le _ _
        _ ≤ ENNReal.ofReal (1 / (Nat.factorial (2 * m - 1) : ℝ)) *
              (ENNReal.ofReal C₂_low * eLpNorm f 1 volume *
                  ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g +
                ENNReal.ofReal C₂_top * eLpNorm f 1 volume *
                  ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g) := by
            gcongr
        _ = (ENNReal.ofReal (1 / (Nat.factorial (2 * m - 1) : ℝ)) *
              (ENNReal.ofReal C₂_low + ENNReal.ofReal C₂_top)) *
              eLpNorm f 1 volume *
              ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g := by ring
        _ ≤ ENNReal.ofReal C₂ * eLpNorm f 1 volume *
              ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_g := by
            gcongr
            rw [← ENNReal.ofReal_add hC₂_low_nn hC₂_top_nn, ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by dsimp [C₂]; ring_nf; linarith)
    rw [hsplit_int]
    exact (eNorm_add_le _ _).trans (add_le_add hnear_bd hmoll_bd)
  set F_tot : ℝ≥0∞ := eLpNorm f 1 volume
  have hF_ne_top : F_tot ≠ ⊤ :=
    (hf_cd.continuous.memLp_of_hasCompactSupport hf_cs (μ := volume) (p := 1)).eLpNorm_ne_top
  let S_slice (t₀ : ℝ) : ℝ≥0∞ := ∫⁻ x' : H, ‖f (WithLp.toLp 2 (t₀, x'))‖ₑ
  let D_upper (t₀ : ℝ) : ℝ≥0∞ :=
    (∫⁻ x' : H, ‖fderiv ℝ (φ : E₀ → ℝ) (WithLp.toLp 2 (t₀, x'))‖ₑ ^ (d : ℝ)) ^
      (1 / (d : ℝ))
  have hD_slice_le_upper (t₀ : ℝ) :
      eLpNorm (fderiv ℝ (fun x' : H ↦ φ (WithLp.toLp 2 (t₀, x')))) (d : ℝ≥0∞) volume ≤
        D_upper t₀ := by
    have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hd_top : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
    have hg_cd_t : ContDiff ℝ ∞ (fun x' : H ↦ φ (WithLp.toLp 2 (t₀, x'))) :=
      (φ.smooth ⊤).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.contDiff.comp
        (contDiff_const.prodMk contDiff_id))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hd0 hd_top
      (hg_cd_t.continuous_fderiv (by simp)).aestronglyMeasurable, ENNReal.toReal_natCast]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun x' ↦ ENNReal.rpow_le_rpow ?_ (by positivity))
      (by positivity)
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp1 : HasFDerivAt (fun y' : H ↦ WithLp.toLp 2 (t₀, y'))
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ ℝ H)) x' :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.hasFDerivAt).comp x'
        ((hasFDerivAt_const t₀ x').prodMk (hasFDerivAt_id x'))
    have hfd_g : HasFDerivAt (fun y' : H ↦ φ (WithLp.toLp 2 (t₀, y')))
        ((fderiv ℝ (φ : E₀ → ℝ) (WithLp.toLp 2 (t₀, x'))).comp
          (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.toContinuousLinearMap).comp
            (ContinuousLinearMap.inr ℝ ℝ H))) x' :=
      (((φ.smooth ⊤).differentiable (by simp) _).hasFDerivAt).comp x' hp1
    rw [hfd_g.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have hv_norm : ‖WithLp.toLp 2 ((0 : ℝ), v)‖ = ‖v‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    simpa [hv_norm] using
      (fderiv ℝ (φ : E₀ → ℝ) (WithLp.toLp 2 (t₀, x'))).le_opNorm (WithLp.toLp 2 ((0 : ℝ), v))
  have hslice_opt (t₀ : ℝ) :
      ‖∫ x' : H, ⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ * φ (WithLp.toLp 2 (t₀, x'))‖ₑ ≤
        ENNReal.ofReal (C₁ + C₂) * F_tot ^ ((1 : ℝ) / (d : ℝ)) *
          ((S_slice t₀) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * D_upper t₀) := by
    by_cases hS0 : S_slice t₀ = 0
    · have hae0 : (fun x' : H ↦ ‖f (WithLp.toLp 2 (t₀, x'))‖ₑ) =ᵐ[volume] 0 :=
        (lintegral_eq_zero_iff (continuous_measurable_eNorm
          (hf_cd.continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.continuous.comp
            (continuous_const.prodMk continuous_id))))).mp hS0
      have hint0 :
          ∫ x' : H, ⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ * φ (WithLp.toLp 2 (t₀, x')) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae0] with x' hx'
        simp [eNorm_eq_zero.mp hx']
      rw [hint0, eNorm_zero]; exact bot_le
    · by_cases hF0 : F_tot = 0
      · have hae_f : f =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff one_ne_zero).mp hF0
        have hf_eq0 : f = 0 := hf_cd.continuous.ae_eq_iff_eq volume continuous_const |>.mp hae_f
        simp [hf_eq0]
      · have hS_ne_top : S_slice t₀ ≠ ⊤ := by
          have hcs_t₀ : HasCompactSupport (fun x' : H ↦ f (WithLp.toLp 2 (t₀, x'))) := by
            refine HasCompactSupport.of_support_subset_isCompact
              (isCompact_closedBall (0 : H) (max R₀ 0 + 1)) fun x' hx' ↦ ?_
            rw [mem_closedBall_zero_iff]; by_contra! hgt
            exact Function.mem_support.mp hx' (hf_zero_of_norm_ge (.inr (by linarith)))
          have hcd_t₀ : Continuous (fun x' : H ↦ f (WithLp.toLp 2 (t₀, x'))) :=
            hf_cd.continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.continuous.comp
              (continuous_const.prodMk continuous_id))
          dsimp only [S_slice]
          rw [← eLpNorm_one_eq_lintegral_eNorm hcd_t₀.aestronglyMeasurable]
          exact (hcd_t₀.memLp_of_hasCompactSupport hcs_t₀ (μ := volume) (p := 1)).eLpNorm_ne_top
        set a_r : ℝ := F_tot.toReal
        set b_r : ℝ := (S_slice t₀).toReal
        have ha_pos : 0 < a_r := ENNReal.toReal_pos hF0 hF_ne_top
        have hb_pos : 0 < b_r := ENNReal.toReal_pos hS0 hS_ne_top
        have hτ_pos : 0 < a_r / b_r := div_pos ha_pos hb_pos
        have hF_eq : F_tot = ENNReal.ofReal a_r := (ENNReal.ofReal_toReal hF_ne_top).symm
        have hS_eq : S_slice t₀ = ENNReal.ofReal b_r := (ENNReal.ofReal_toReal hS_ne_top).symm
        have hd_pos : (0 : ℝ) < d := by positivity
        have hexp1 : 1 - (1 : ℝ) / (d : ℝ) = ((d - 1 : ℕ) : ℝ) / (d : ℝ) := by
          have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            exact_mod_cast (Nat.cast_sub (by omega : 1 ≤ d))
          rw [h1]; field_simp
        have halg1 : b_r * (a_r / b_r) ^ ((1 : ℝ) / (d : ℝ)) =
            a_r ^ ((1 : ℝ) / (d : ℝ)) * b_r ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
          have hle_half : (1 : ℝ) / (d : ℝ) ≤ 1 / 2 :=
            div_le_div_of_nonneg_left zero_le_one zero_lt_two (by exact_mod_cast hd2)
          rw [Real.div_rpow ha_pos.le hb_pos.le, div_eq_mul_inv, ← Real.rpow_neg hb_pos.le,
            mul_left_comm, ← Real.rpow_one_add' hb_pos.le (by linarith),
            show 1 + -((1 : ℝ) / (d : ℝ)) = ((d - 1 : ℕ) : ℝ) / (d : ℝ) by linarith [hexp1],
            mul_comm]
        have halg2 : a_r * (a_r / b_r) ^ ((1 : ℝ) / (d : ℝ) - 1) =
            a_r ^ ((1 : ℝ) / (d : ℝ)) * b_r ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
          have hexp2 : (1 : ℝ) / (d : ℝ) - 1 = -(((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by linarith [hexp1]
          have hd_inv_pos : (0 : ℝ) < 1 / (d : ℝ) := by positivity
          rw [hexp2, Real.rpow_neg (div_nonneg ha_pos.le hb_pos.le),
            ← Real.inv_rpow (div_nonneg ha_pos.le hb_pos.le), inv_div,
            Real.div_rpow hb_pos.le ha_pos.le, div_eq_mul_inv, ← Real.rpow_neg ha_pos.le,
            mul_left_comm a_r, mul_comm (b_r ^ _),
            ← Real.rpow_one_add' ha_pos.le (by linarith [hexp1, hd_inv_pos])]
          congr 2; linarith [hexp1]
        refine (hslice_tau t₀ hτ_pos).trans ?_
        have hle_D := hD_slice_le_upper t₀
        have ht1 : ENNReal.ofReal C₁ * S_slice t₀ *
              ENNReal.ofReal ((a_r / b_r) ^ ((1 : ℝ) / (d : ℝ))) =
            ENNReal.ofReal C₁ * F_tot ^ ((1 : ℝ) / (d : ℝ)) *
              (S_slice t₀) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
          rw [hF_eq, hS_eq, ENNReal.ofReal_rpow_of_pos ha_pos, ENNReal.ofReal_rpow_of_pos hb_pos,
            mul_assoc (ENNReal.ofReal C₁), ← ENNReal.ofReal_mul hb_pos.le, halg1,
            ENNReal.ofReal_mul (by positivity), ← mul_assoc]
        have ht2 : ENNReal.ofReal C₂ * F_tot *
              ENNReal.ofReal ((a_r / b_r) ^ ((1 : ℝ) / (d : ℝ) - 1)) =
            ENNReal.ofReal C₂ * F_tot ^ ((1 : ℝ) / (d : ℝ)) *
              (S_slice t₀) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
          rw [hF_eq, hS_eq, ENNReal.ofReal_rpow_of_pos ha_pos, ENNReal.ofReal_rpow_of_pos hb_pos,
            mul_assoc (ENNReal.ofReal C₂), ← ENNReal.ofReal_mul ha_pos.le, halg2,
            ENNReal.ofReal_mul (by positivity), ← mul_assoc]
        calc _ ≤ ENNReal.ofReal C₁ * S_slice t₀ *
                  ENNReal.ofReal ((a_r / b_r) ^ ((1 : ℝ) / (d : ℝ))) * D_upper t₀ +
                ENNReal.ofReal C₂ * F_tot *
                  ENNReal.ofReal ((a_r / b_r) ^ ((1 : ℝ) / (d : ℝ) - 1)) * D_upper t₀ := by
              gcongr
          _ = _ := by
              rw [ht1, ht2, ENNReal.ofReal_add hC₁_pos.le hC₂_pos.le]
              ring
  have hint_E₀ : Integrable (fun z : E₀ ↦ ⟪f z, w⟫_ℝ * φ z) volume :=
    ((hf_cd.continuous.inner continuous_const).mul φ.continuous).integrable_of_hasCompactSupport
      ((hf_cs.comp_left (g := fun y ↦ ⟪y, w⟫_ℝ) (inner_zero_left w)).mul_right)
  have hint_prod_E₀ :
      Integrable (fun p : ℝ × H ↦ ⟪f (WithLp.toLp 2 p), w⟫_ℝ * φ (WithLp.toLp 2 p))
        (volume.prod volume) :=
    (WithLp.volume_preserving_toLp ℝ H).integrable_comp hint_E₀.aestronglyMeasurable |>.mpr hint_E₀
  have hfub_eq : ∫ z : E₀, ⟪f z, w⟫_ℝ * φ z =
      ∫ t₀ : ℝ, ∫ x' : H, ⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ * φ (WithLp.toLp 2 (t₀, x')) := by
    rw [← (WithLp.volume_preserving_toLp ℝ H).integral_comp
      (MeasurableEquiv.toLp 2 (ℝ × H)).measurableEmbedding (fun z ↦ ⟪f z, w⟫_ℝ * φ z)]
    exact integral_prod _ hint_prod_E₀
  have hmeas_fp : Measurable fun p : ℝ × H ↦ ‖f (WithLp.toLp 2 p)‖ₑ :=
    continuous_measurable_eNorm
      (hf_cd.continuous.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.continuous)
  have hmeas_S : Measurable S_slice := hmeas_fp.lintegral_prod_right'
  have hmeas_dp : Measurable fun p : ℝ × H ↦
      ‖fderiv ℝ (φ : E₀ → ℝ) (WithLp.toLp 2 p)‖ₑ ^ (d : ℝ) := by
    have hcont_dp : Continuous fun p : ℝ × H ↦ fderiv ℝ (φ : E₀ → ℝ) (WithLp.toLp 2 p) :=
      ((φ.smooth ⊤).continuous_fderiv (by simp)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.continuous
    exact ENNReal.continuous_rpow_const.measurable.comp (continuous_measurable_eNorm hcont_dp)
  have hmeas_D : Measurable D_upper :=
    ENNReal.continuous_rpow_const.measurable.comp hmeas_dp.lintegral_prod_right'
  have hlint_S_eq : ∫⁻ t₀ : ℝ,
      ((S_slice t₀) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ))) ^ ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) = F_tot := by
    have hd_pos : (0 : ℝ) < d := by positivity
    have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
    have hmul1 : (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) = 1 := by field_simp
    have hpt (t₀ : ℝ) :
        ((S_slice t₀) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ))) ^ ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) =
          S_slice t₀ := by rw [← ENNReal.rpow_mul, hmul1, ENNReal.rpow_one]
    simp_rw [hpt, S_slice]
    rw [← lintegral_prod _ hmeas_fp.aemeasurable]
    change ∫⁻ p : ℝ × H, ‖f (WithLp.toLp 2 p)‖ₑ ∂volume = F_tot
    rw [(WithLp.volume_preserving_toLp ℝ H).lintegral_comp
      (continuous_measurable_eNorm hf_cd.continuous)]
    exact (eLpNorm_one_eq_lintegral_eNorm hf_cd.continuous.aestronglyMeasurable).symm
  have hlint_D_eq : (∫⁻ t₀ : ℝ, (D_upper t₀) ^ (d : ℝ)) ^ (1 / (d : ℝ)) =
      eLpNorm (fderiv ℝ (φ : E₀ → ℝ)) (d : ℝ≥0∞) volume := by
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hd_top : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
    have hpt (t₀ : ℝ) : (D_upper t₀) ^ (d : ℝ) =
        ∫⁻ x' : H, ‖fderiv ℝ (φ : E₀ → ℝ) (WithLp.toLp 2 (t₀, x'))‖ₑ ^ (d : ℝ) := by
      dsimp only [D_upper]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hd_ne, ENNReal.rpow_one]
    simp_rw [hpt]
    rw [← lintegral_prod _ hmeas_dp.aemeasurable]
    change (∫⁻ p : ℝ × H, ‖fderiv ℝ (φ : E₀ → ℝ) (WithLp.toLp 2 p)‖ₑ ^ (d : ℝ) ∂volume) ^
      (1 / (d : ℝ)) = _
    have hm_d : Measurable (fun z : E₀ ↦ ‖fderiv ℝ (φ : E₀ → ℝ) z‖ₑ ^ (d : ℝ)) :=
      ENNReal.continuous_rpow_const.measurable.comp
        (continuous_measurable_eNorm ((φ.smooth ⊤).continuous_fderiv (by simp)))
    rw [(WithLp.volume_preserving_toLp ℝ H).lintegral_comp hm_d,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hd0 hd_top
        ((φ.smooth ⊤).continuous_fderiv (by simp)).aestronglyMeasurable,
      ENNReal.toReal_natCast]
  have hmeas_S_pow : Measurable (fun t₀ ↦ (S_slice t₀) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ))) :=
    ENNReal.continuous_rpow_const.measurable.comp hmeas_S
  have hholder_t := ENNReal.lintegral_mul_le_Lp_mul_Lq volume
    (real_holderConjugate_finrank_succ d hd2) hmeas_S_pow.aemeasurable hmeas_D.aemeasurable
  have hexp_inv : 1 / ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) = ((d - 1 : ℕ) : ℝ) / (d : ℝ) := one_div_div _ _
  rw [hlint_S_eq, hexp_inv, hlint_D_eq] at hholder_t
  have hF_rpow_comb :
      F_tot ^ ((1 : ℝ) / (d : ℝ)) * F_tot ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) = F_tot := by
    have hd_pos : (0 : ℝ) < d := by positivity
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    have hsum1 : (1 : ℝ) / (d : ℝ) + ((d - 1 : ℕ) : ℝ) / (d : ℝ) = 1 := by
      have h1 : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast (show (d - 1) + 1 = d by omega)
      field_simp; linarith
    rw [hsum1, ENNReal.rpow_one]
  change ‖∫ z : E₀, ⟪f z, w⟫_ℝ * φ z‖ₑ ≤ _; rw [hfub_eq]
  calc ‖∫ t₀ : ℝ, ∫ x' : H, ⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ * φ (WithLp.toLp 2 (t₀, x'))‖ₑ
      ≤ ∫⁻ t₀ : ℝ, ‖∫ x' : H, ⟪f (WithLp.toLp 2 (t₀, x')), w⟫_ℝ * φ (WithLp.toLp 2 (t₀, x'))‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ t₀ : ℝ, ENNReal.ofReal (C₁ + C₂) * F_tot ^ ((1 : ℝ) / (d : ℝ)) *
          ((S_slice t₀) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * D_upper t₀) := lintegral_mono hslice_opt
    _ = (ENNReal.ofReal (C₁ + C₂) * F_tot ^ ((1 : ℝ) / (d : ℝ))) *
          ∫⁻ t₀ : ℝ, (S_slice t₀) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * D_upper t₀ :=
        lintegral_const_mul _ (hmeas_S_pow.mul hmeas_D)
    _ ≤ (ENNReal.ofReal (C₁ + C₂) * F_tot ^ ((1 : ℝ) / (d : ℝ))) *
          (F_tot ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) *
            eLpNorm (fderiv ℝ (φ : E₀ → ℝ)) (d : ℝ≥0∞) volume) := by gcongr; exact hholder_t
    _ = ENNReal.ofReal (C₁ + C₂) * F_tot *
          eLpNorm (fderiv ℝ (φ : E₀ → ℝ)) (d : ℝ≥0∞) volume := by
        rw [← mul_assoc, mul_assoc (ENNReal.ofReal (C₁ + C₂)), hF_rpow_comb]

end ModelHyperplaneSlice

/-! ### Section 3: Global Cancelling Pairing Estimate Against Schwartz Fields -/

section GlobalSchwartz

/-- **Global cancelling pairing estimate against Schwartz fields.**
For `dim_ℝ E ≥ 2` and any `ℝ`-elliptic, cancelling symbol `A : E →L[ℝ] (V →L[ℝ] W)`, there exists
`C > 0` such that `‖∫ ⟪A(D)u x, Φ x⟫_ℝ dx‖ₑ ≤ C * ‖A(D)u‖_{L¹(E)} * ‖DΦ‖_{L^d(E)}` for all
`u ∈ 𝓓(⊤, V)` and `Φ ∈ 𝓢(E, W)`. -/
theorem exists_enorm_integral_inner_firstOrderApply_schwartz_le {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hE : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA_ell : IsEllipticSymbol A) (hA_canc : IsCancellingSymbol A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : 𝓓((⊤ : Opens E), V)) (Φ : 𝓢(E, W)),
      ‖∫ x, ⟪firstOrderApply A (u : E → V) x, Φ x⟫_ℝ‖ₑ ≤
        ENNReal.ofReal C *
          eLpNorm (firstOrderApply A (u : E → V)) 1 volume *
          eLpNorm (fderiv ℝ (Φ : E → W)) (Module.finrank ℝ E : ℝ≥0∞) volume := by
  classical
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with hV0 | hV_pos
  · refine ⟨1, one_pos, fun u Φ ↦ ?_⟩
    have hSub : Subsingleton V := (Module.finrank_eq_zero_iff_of_free ℝ V).mp hV0
    have hu0 : (u : E → V) = 0 := funext fun x ↦ @Subsingleton.elim V hSub _ 0
    simp [hu0]
  · obtain ⟨L, ν, w, θ, hν, hw, hdecomp⟩ := exists_cancelling_adjoint_decomp hA_canc
    set d := Module.finrank ℝ E
    set H := EuclideanSpace ℝ (Fin (d - 1))
    set E₀ := WithLp 2 (ℝ × H)
    have hH : 1 ≤ Module.finrank ℝ H := by simp [H]; omega
    have hd_eq : Module.finrank ℝ H + 1 = d := by simp [H]; omega
    have hiso_each (l : Fin L) := exists_hyperplane_linearIsometryEquiv hE (hν l)
    choose iso hiso using hiso_each
    let A_l (l : Fin L) : E₀ →L[ℝ] (V →L[ℝ] W) := A.comp (iso l).toContinuousLinearMap
    have hAl_ell (l : Fin L) : IsEllipticSymbol (A_l l) :=
      (isEllipticSymbol_iff (A_l l)).mpr fun z hz ↦
        (isEllipticSymbol_iff A).mp hA_ell (iso l z)
          ((iso l).injective.ne_iff' (map_zero _) |>.mpr hz)
    have hw_l (l : Fin L) : adjointSymbol (A_l l) (WithLp.toLp 2 (1, 0)) (w l) = 0 := by
      have hA_eq : A_l l (WithLp.toLp 2 (1, 0)) = A (ν l) := by simp [A_l, hiso l]
      rw [adjointSymbol_def, hA_eq, ← adjointSymbol_def, hw l]
    have hmod_each (l : Fin L) :=
      exists_integral_inner_firstOrderApply_model_le hH hV_pos (hAl_ell l) (hw_l l)
    choose C_l hCl_pos hCl_bd using hmod_each
    let C_tot : ℝ := (∑ l : Fin L, C_l l * ‖θ l‖) + 1
    have hC_pos : 0 < C_tot := add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hCl_pos l).le (norm_nonneg _)) one_pos
    refine ⟨C_tot, hC_pos, fun u Φ ↦ ?_⟩
    let f : E → W := firstOrderApply A (u : E → V)
    have hf_cd : ContDiff ℝ ∞ f := contDiff_firstOrderApply A u.contDiff
    have hf_cs : HasCompactSupport f := hasCompactSupport_firstOrderApply A u.hasCompactSupport
    have hpt_decomp (x : E) : ⟪f x, Φ x⟫_ℝ = ∑ l : Fin L, ⟪f x, w l⟫_ℝ * θ l (Φ x) := by
      conv_lhs => rw [← hdecomp (Φ x)]
      rw [inner_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [real_inner_smul_right, mul_comm]
    change ‖∫ x, ⟪f x, Φ x⟫_ℝ‖ₑ ≤ _
    simp_rw [hpt_decomp]
    have hint_l (l : Fin L) : Integrable (fun x : E ↦ ⟪f x, w l⟫_ℝ * θ l (Φ x)) volume :=
      (((hf_cd.continuous.inner continuous_const).mul
        ((θ l).continuous.comp Φ.continuous))).integrable_of_hasCompactSupport
        ((hf_cs.comp_left (g := fun y ↦ ⟪y, w l⟫_ℝ) (inner_zero_left _)).mul_right)
    rw [integral_finsetSum _ fun l _ ↦ hint_l l]
    refine (eNorm_sum_le _ _).trans ?_
    have hl_bd (l : Fin L) (_ : l ∈ Finset.univ) :
        ‖∫ x : E, ⟪f x, w l⟫_ℝ * θ l (Φ x)‖ₑ ≤
          ENNReal.ofReal (C_l l * ‖θ l‖) * eLpNorm f 1 volume *
            eLpNorm (fderiv ℝ (Φ : E → W)) (d : ℝ≥0∞) volume := by
      let u_l : 𝓓((⊤ : Opens E₀), V) :=
        ⟨fun z ↦ (u : E → V) (iso l z), u.contDiff.comp (iso l).contDiff,
          u.hasCompactSupport.comp_homeomorph (iso l).toHomeomorph, fun _ _ ↦ Opens.mem_top _⟩
      let φ_l : 𝓢(E₀, ℝ) :=
        SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (iso l).toContinuousLinearEquiv
          (SchwartzMap.postcompCLM (𝕜 := ℝ) (θ l) Φ)
      have hφ_l_apply (z : E₀) : φ_l z = θ l (Φ (iso l z)) := rfl
      have hf_pull (z : E₀) : firstOrderApply (A_l l) (u_l : E₀ → V) z = f (iso l z) := by
        let b₀ := stdOrthonormalBasis ℝ E₀
        have hfd (z' : E₀) : fderiv ℝ (u_l : E₀ → V) z' =
            (fderiv ℝ (u : E → V) (iso l z')).comp (iso l).toContinuousLinearMap :=
          ((u.contDiff.differentiable (by simp) (iso l z')).hasFDerivAt.comp z'
            (iso l).toContinuousLinearMap.hasFDerivAt).fderiv
        dsimp only [f]
        rw [firstOrderApply_eq_sum b₀, firstOrderApply_eq_sum (b₀.map (iso l)), hfd z]
        rfl
      have hmp : MeasurePreserving (iso l) volume volume := (iso l).measurePreserving
      have hint_eq : ∫ x : E, ⟪f x, w l⟫_ℝ * θ l (Φ x) =
          ∫ z : E₀, ⟪firstOrderApply (A_l l) (u_l : E₀ → V) z, w l⟫_ℝ * φ_l z := by
        rw [← hmp.integral_comp (iso l).toHomeomorph.measurableEmbedding
          (fun x : E ↦ ⟪f x, w l⟫_ℝ * θ l (Φ x))]
        exact integral_congr_ae (.of_forall fun z ↦ by simp [hf_pull, hφ_l_apply])
      have hf_lp_eq :
          eLpNorm (firstOrderApply (A_l l) (u_l : E₀ → V)) 1 volume = eLpNorm f 1 volume := by
        simp_rw [funext hf_pull]
        exact eLpNorm_comp_measurePreserving hf_cd.continuous.aestronglyMeasurable hmp
      have hd_cast : ((Module.finrank ℝ H + 1 : ℕ) : ℝ≥0∞) = (d : ℝ≥0∞) := by exact_mod_cast hd_eq
      have hDφ_le : eLpNorm (fderiv ℝ (φ_l : E₀ → ℝ)) (d : ℝ≥0∞) volume ≤
          ENNReal.ofReal ‖θ l‖ * eLpNorm (fderiv ℝ (Φ : E → W)) (d : ℝ≥0∞) volume := by
        have hpt (z : E₀) :
            ‖fderiv ℝ (φ_l : E₀ → ℝ) z‖ ≤ ‖θ l‖ * ‖fderiv ℝ (Φ : E → W) (iso l z)‖ := by
          have hfd_φ : HasFDerivAt (φ_l : E₀ → ℝ) ((θ l).comp ((fderiv ℝ (Φ : E → W)
              (iso l z)).comp (iso l).toContinuousLinearMap)) z := by
            rw [funext hφ_l_apply]
            exact (θ l).hasFDerivAt.comp z
              ((((Φ.smooth ⊤).differentiable (by simp) (iso l z)).hasFDerivAt).comp z
                (iso l).toContinuousLinearMap.hasFDerivAt)
          rw [hfd_φ.fderiv]
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
          simp only [ContinuousLinearMap.comp_apply]
          calc ‖θ l (fderiv ℝ (Φ : E → W) (iso l z) (iso l v))‖
              ≤ ‖θ l‖ * ‖fderiv ℝ (Φ : E → W) (iso l z) (iso l v)‖ := (θ l).le_opNorm _
            _ ≤ ‖θ l‖ * (‖fderiv ℝ (Φ : E → W) (iso l z)‖ * ‖iso l v‖) := by
                gcongr; exact (fderiv ℝ (Φ : E → W) (iso l z)).le_opNorm _
            _ = ‖θ l‖ * ‖fderiv ℝ (Φ : E → W) (iso l z)‖ * ‖v‖ := by
                rw [(iso l).norm_map]; ring
        have hcomp_eq : eLpNorm (fun z : E₀ ↦ fderiv ℝ (Φ : E → W) (iso l z)) (d : ℝ≥0∞) volume =
            eLpNorm (fderiv ℝ (Φ : E → W)) (d : ℝ≥0∞) volume :=
          eLpNorm_comp_measurePreserving
            ((Φ.smooth ⊤).continuous_fderiv (by simp)).aestronglyMeasurable hmp
        calc eLpNorm (fderiv ℝ (φ_l : E₀ → ℝ)) (d : ℝ≥0∞) volume
            ≤ ENNReal.ofReal ‖θ l‖ *
                eLpNorm (fun z : E₀ ↦ fderiv ℝ (Φ : E → W) (iso l z)) (d : ℝ≥0∞) volume :=
              eLpNorm_le_mul_eLpNorm_of_ae_le_mul
                ((φ_l.smooth ⊤).continuous_fderiv (by simp)).aestronglyMeasurable
                (.of_forall hpt) (d : ℝ≥0∞)
          _ = ENNReal.ofReal ‖θ l‖ * eLpNorm (fderiv ℝ (Φ : E → W)) (d : ℝ≥0∞) volume := by
              rw [hcomp_eq]
      have hbd_m := hCl_bd l u_l φ_l
      rw [← hint_eq, hf_lp_eq, hd_cast] at hbd_m
      calc ‖∫ x : E, ⟪f x, w l⟫_ℝ * θ l (Φ x)‖ₑ
          ≤ ENNReal.ofReal (C_l l) * eLpNorm f 1 volume *
              (ENNReal.ofReal ‖θ l‖ * eLpNorm (fderiv ℝ (Φ : E → W)) (d : ℝ≥0∞) volume) :=
            hbd_m.trans (by gcongr)
        _ = ENNReal.ofReal (C_l l * ‖θ l‖) * eLpNorm f 1 volume *
              eLpNorm (fderiv ℝ (Φ : E → W)) (d : ℝ≥0∞) volume := by
            rw [ENNReal.ofReal_mul (hCl_pos l).le]; ring
    calc ∑ l : Fin L, ‖∫ x : E, ⟪f x, w l⟫_ℝ * θ l (Φ x)‖ₑ
        ≤ ∑ l : Fin L, ENNReal.ofReal (C_l l * ‖θ l‖) * eLpNorm f 1 volume *
            eLpNorm (fderiv ℝ (Φ : E → W)) (d : ℝ≥0∞) volume :=
          Finset.sum_le_sum hl_bd
      _ = (∑ l : Fin L, ENNReal.ofReal (C_l l * ‖θ l‖)) * eLpNorm f 1 volume *
            eLpNorm (fderiv ℝ (Φ : E → W)) (d : ℝ≥0∞) volume := by
          simp_rw [← Finset.sum_mul]
      _ ≤ ENNReal.ofReal C_tot * eLpNorm f 1 volume *
            eLpNorm (fderiv ℝ (Φ : E → W)) (d : ℝ≥0∞) volume := by
          gcongr
          rw [← ENNReal.ofReal_sum_of_nonneg fun l _ ↦ mul_nonneg (hCl_pos l).le (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by dsimp [C_tot]; linarith)

end GlobalSchwartz

end PaperLib.OperatorBV
