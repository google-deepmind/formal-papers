/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.SeparablePi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Subdifferentials of One-Dimensional Nonconvex Power Compositions

This module develops exact first-order Fréchet (`VariationalAnalysis.frechetSubdiff`) and
Mordukhovich limiting (`VariationalAnalysis.limitingSubdiff`) subdifferential formulas for the
one-dimensional nonconvex power penalty `concavePowerPenalty lam p ψ t := lam * ψ (|t| ^ p)`
together with scaled first-order stationarity characterizations:

1. **One-dimensional nonconvex power compositions**: continuity, nonzero `C¹` derivative and
   singleton subdifferentials, zero-multiplier collapse (`lam = 0`), upward cusp at the origin
   (`0 < p < 1`, full dual subdifferential), and V-shaped kink at the origin (`p = 1`, closed
   interval subdifferential).
2. **Scaled stationarity equations**: necessary and sufficient scaled stationarity equations
   `t * g + lam * ψ'(|t| ^ p) * p * |t| ^ p = 0` for `0 < p < 1` and `p = 1`, sharpness at
   `lam = 0`, and explicit stationary/non-stationary examples in inner product and separable
   Euclidean spaces.

## Main declarations

- `VariationalAnalysis.concavePowerPenalty`,
  `VariationalAnalysis.hasDerivAt_concavePowerPenalty_of_ne_zero`,
  `VariationalAnalysis.contDiffAt_one_concavePowerPenalty_of_ne_zero`,
  `VariationalAnalysis.frechetSubdiff_concavePowerPenalty_of_ne_zero`,
  `VariationalAnalysis.limitingSubdiff_concavePowerPenalty_of_ne_zero`.
- `VariationalAnalysis.frechetSubdiff_concavePowerPenalty_zero_left`,
  `VariationalAnalysis.limitingSubdiff_concavePowerPenalty_zero_left`,
  `VariationalAnalysis.frechetSubdiff_concavePowerPenalty_zero_of_lt_one`,
  `VariationalAnalysis.limitingSubdiff_concavePowerPenalty_zero_of_lt_one`,
  `VariationalAnalysis.mem_frechetSubdiff_concavePowerPenalty_one_zero_iff`,
  `VariationalAnalysis.mem_limitingSubdiff_concavePowerPenalty_one_zero_iff`.
- `VariationalAnalysis.scaled_stationarity_of_neg_mem_limitingSubdiff`,
  `VariationalAnalysis.neg_mem_limitingSubdiff_concavePowerPenalty_iff_scaled_of_lt_one`,
  `VariationalAnalysis.neg_mem_limitingSubdiff_concavePowerPenalty_one_iff_scaled`,
  `VariationalAnalysis.neg_mem_limitingSubdiff_concavePowerPenalty_iff_of_lt_one`,
  `VariationalAnalysis.neg_mem_limitingSubdiff_concavePowerPenalty_one_iff`.

## References

* Jan Harold Alcantara, Chieu Thanh Nguyen, Takayuki Okuno, Akiko Takeda, Jein-Shan Chen,
  *Unified Smoothing Approach for Best Hyperparameter Selection Problem Using a Bilevel
  Optimization Strategy*, arXiv:2110.12630 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology NNReal Gradient InnerProductSpace

namespace VariationalAnalysis

/-- The one-dimensional nonconvex power penalty `t ↦ lam * ψ (|t| ^ p)`. -/
@[expose] def concavePowerPenalty (lam p : ℝ) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam * ψ (|t| ^ p)

/-- Definitional unfolding of `VariationalAnalysis.concavePowerPenalty`. -/
theorem concavePowerPenalty_def (lam p : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    concavePowerPenalty lam p ψ t = lam * ψ (|t| ^ p) := rfl

@[simp, grind =]
theorem concavePowerPenalty_apply (lam p : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    concavePowerPenalty lam p ψ t = lam * ψ (|t| ^ p) := rfl

/-! ### 1. One-Dimensional Nonconvex Power Compositions -/

section ConcavePower1D

/-- When `lam = 0`, the penalty `concavePowerPenalty 0 p ψ t` vanishes identically. -/
theorem concavePowerPenalty_zero_left (p : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    concavePowerPenalty 0 p ψ t = 0 := by simp

/-- Symmetry `concavePowerPenalty lam p ψ (-t) = concavePowerPenalty lam p ψ t`. -/
theorem concavePowerPenalty_neg (lam p : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    concavePowerPenalty lam p ψ (-t) = concavePowerPenalty lam p ψ t := by simp [abs_neg]

/-- Continuity of `concavePowerPenalty lam p ψ` when `0 ≤ p` and `ψ` is continuous on `[0, ∞)`. -/
theorem continuous_concavePowerPenalty {lam p : ℝ} (hp : 0 ≤ p) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Ici 0)) :
    Continuous (concavePowerPenalty lam p ψ) := by
  refine continuous_const.mul (hψ.comp_continuous ?_ fun t ↦ Real.rpow_nonneg (abs_nonneg t) p)
  exact continuous_abs.rpow_const fun _ ↦ Or.inr hp

/-- Exact derivative of `concavePowerPenalty lam p ψ` at any nonzero `t : ℝ` when `ψ` has
derivative `ψ'` at `|t| ^ p`. -/
theorem hasDerivAt_concavePowerPenalty_of_ne_zero {lam p : ℝ} {ψ : ℝ → ℝ} {ψ' t : ℝ}
    (ht : t ≠ 0) (hψ : HasDerivAt ψ ψ' (|t| ^ p)) :
    HasDerivAt (concavePowerPenalty lam p ψ)
      (lam * ψ' * p * |t| ^ (p - 1) * Real.sign t) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * |t| ^ (p - 1) * Real.sign t) t := by
    have hpow0 : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * |t| ^ (p - 1)) |t| :=
      Real.hasDerivAt_rpow_const (Or.inl (abs_ne_zero.2 ht))
    rcases ht.lt_or_gt with ht_neg | ht_pos
    · have habs : HasDerivAt (|·| : ℝ → ℝ) (-1) t := hasDerivAt_abs_neg ht_neg
      have hc : HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * |t| ^ (p - 1) * (-1)) t :=
        hpow0.comp t habs
      simpa only [Real.sign_of_neg ht_neg] using hc
    · have habs : HasDerivAt (|·| : ℝ → ℝ) 1 t := hasDerivAt_abs_pos ht_pos
      have hc : HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * |t| ^ (p - 1) * 1) t :=
        hpow0.comp t habs
      simpa only [Real.sign_of_pos ht_pos] using hc
  have hcomp : HasDerivAt (fun s : ℝ ↦ ψ (|s| ^ p))
      (ψ' * (p * |t| ^ (p - 1) * Real.sign t)) t := hψ.comp t hpow
  exact (hcomp.const_mul lam).congr_deriv (by ring)

/-- `C¹` regularity of `concavePowerPenalty lam p ψ` at any nonzero `t : ℝ` when `ψ` is `C¹` at
`|t| ^ p`. -/
theorem contDiffAt_one_concavePowerPenalty_of_ne_zero {lam p : ℝ} {ψ : ℝ → ℝ} {t : ℝ}
    (ht : t ≠ 0) (hψ : ContDiffAt ℝ 1 ψ (|t| ^ p)) :
    ContDiffAt ℝ 1 (concavePowerPenalty lam p ψ) t := by
  have habs_ne : |t| ≠ 0 := abs_ne_zero.2 ht
  have habs_c1 : ContDiffAt ℝ 1 (|·| : ℝ → ℝ) t := ContDiffAt.abs contDiffAt_id ht
  have hrpow_c1 : ContDiffAt ℝ 1 (fun u : ℝ ↦ u ^ p) |t| :=
    Real.contDiffAt_rpow_const_of_ne habs_ne
  exact contDiffAt_const.mul (hψ.comp t (hrpow_c1.comp t habs_c1))

private lemma hasDerivAt_of_contDiffOn_Ici {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0))
    {u : ℝ} (hu : 0 < u) :
    HasDerivAt ψ (deriv ψ u) u :=
  ((hψ.contDiffAt (Ici_mem_nhds hu)).differentiableAt one_ne_zero).hasDerivAt

private lemma contDiffAt_of_contDiffOn_Ici {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0))
    {u : ℝ} (hu : 0 < u) :
    ContDiffAt ℝ 1 ψ u :=
  hψ.contDiffAt (Ici_mem_nhds hu)

private lemma frechetSubdiff_coe_eq_singleton_smul_of_hasDerivAt {g : ℝ → ℝ} {g' t : ℝ}
    (hg : HasDerivAt g g' t) :
    frechetSubdiff (fun s : ℝ ↦ (g s : EReal)) t = {g' • ContinuousLinearMap.id ℝ ℝ} := by
  have heq : frechetSubdiff (fun s : ℝ ↦ (g s : EReal)) t =
      {ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g'} := by
    ext ξ
    have hfun : (fun s : ℝ ↦ (g s : EReal)) =
        fun s : ℝ ↦ charIndicator (Set.univ : Set ℝ) s + (g s : EReal) := funext fun s ↦ by simp
    rw [hfun, mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg.hasFDerivAt,
      mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone,
      frechetNormalCone_eq_singleton_zero_of_mem_nhds Filter.univ_mem,
      Set.mem_singleton_iff, Set.mem_singleton_iff, sub_eq_zero]
    exact Iff.rfl
  rw [heq]; congr 1; apply ContinuousLinearMap.ext_ring; simp

private lemma limitingSubdiff_coe_eq_singleton_smul_of_contDiffAt {g : ℝ → ℝ} {g' t : ℝ}
    (hg : ContDiffAt ℝ 1 g t) (hd : HasDerivAt g g' t) :
    limitingSubdiff (fun s : ℝ ↦ (g s : EReal)) t = {g' • ContinuousLinearMap.id ℝ ℝ} := by
  rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt hg]; congr 1
  apply ContinuousLinearMap.ext_ring; simp [hd.deriv]

/-- Fréchet subdifferential of `concavePowerPenalty lam p ψ` at a nonzero point `t ≠ 0` given an
explicit derivative `HasDerivAt ψ ψ' (|t| ^ p)`. -/
theorem frechetSubdiff_concavePowerPenalty_of_ne_zero {lam p : ℝ} {ψ : ℝ → ℝ} {ψ' t : ℝ}
    (ht : t ≠ 0) (hψ : HasDerivAt ψ ψ' (|t| ^ p)) :
    frechetSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam p ψ s : EReal)) t =
      {(lam * ψ' * p * |t| ^ (p - 1) * Real.sign t) • ContinuousLinearMap.id ℝ ℝ} :=
  frechetSubdiff_coe_eq_singleton_smul_of_hasDerivAt
    (hasDerivAt_concavePowerPenalty_of_ne_zero ht hψ)

/-- Limiting subdifferential of `concavePowerPenalty lam p ψ` at a nonzero point `t ≠ 0` given
`ContDiffAt ℝ 1 ψ (|t| ^ p)` and `HasDerivAt ψ ψ' (|t| ^ p)`. -/
theorem limitingSubdiff_concavePowerPenalty_of_ne_zero {lam p : ℝ} {ψ : ℝ → ℝ} {ψ' t : ℝ}
    (ht : t ≠ 0) (hψc : ContDiffAt ℝ 1 ψ (|t| ^ p)) (hψd : HasDerivAt ψ ψ' (|t| ^ p)) :
    limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam p ψ s : EReal)) t =
      {(lam * ψ' * p * |t| ^ (p - 1) * Real.sign t) • ContinuousLinearMap.id ℝ ℝ} :=
  limitingSubdiff_coe_eq_singleton_smul_of_contDiffAt
    (contDiffAt_one_concavePowerPenalty_of_ne_zero ht hψc)
    (hasDerivAt_concavePowerPenalty_of_ne_zero ht hψd)

/-- Fréchet subdifferential of `concavePowerPenalty lam p ψ` at `t ≠ 0` for `ψ` that is `C¹` on
`[0, ∞)`. -/
theorem frechetSubdiff_concavePowerPenalty_of_ne_zero_of_contDiffOn {lam p : ℝ} {ψ : ℝ → ℝ}
    {t : ℝ} (ht : t ≠ 0) (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0)) :
    frechetSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam p ψ s : EReal)) t =
      {(lam * deriv ψ (|t| ^ p) * p * |t| ^ (p - 1) * Real.sign t) •
        ContinuousLinearMap.id ℝ ℝ} :=
  frechetSubdiff_concavePowerPenalty_of_ne_zero ht
    (hasDerivAt_of_contDiffOn_Ici hψ (Real.rpow_pos_of_pos (abs_pos.2 ht) p))

/-- Limiting subdifferential of `concavePowerPenalty lam p ψ` at `t ≠ 0` for `ψ` that is `C¹` on
`[0, ∞)`. -/
theorem limitingSubdiff_concavePowerPenalty_of_ne_zero_of_contDiffOn {lam p : ℝ} {ψ : ℝ → ℝ}
    {t : ℝ} (ht : t ≠ 0) (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0)) :
    limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam p ψ s : EReal)) t =
      {(lam * deriv ψ (|t| ^ p) * p * |t| ^ (p - 1) * Real.sign t) •
        ContinuousLinearMap.id ℝ ℝ} :=
  limitingSubdiff_concavePowerPenalty_of_ne_zero ht
    (contDiffAt_of_contDiffOn_Ici hψ (Real.rpow_pos_of_pos (abs_pos.2 ht) p))
    (hasDerivAt_of_contDiffOn_Ici hψ (Real.rpow_pos_of_pos (abs_pos.2 ht) p))

/-- Fréchet subdifferential of `concavePowerPenalty lam p ψ` at `t ≠ 0` when `ψ` is `C¹` at
`|t| ^ p`. -/
theorem frechetSubdiff_concavePowerPenalty_of_ne_zero_of_contDiffAt {lam p : ℝ} {ψ : ℝ → ℝ}
    {t : ℝ} (ht : t ≠ 0) (hψ : ContDiffAt ℝ 1 ψ (|t| ^ p)) :
    frechetSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam p ψ s : EReal)) t =
      {(lam * deriv ψ (|t| ^ p) * p * |t| ^ (p - 1) * Real.sign t) •
        ContinuousLinearMap.id ℝ ℝ} :=
  frechetSubdiff_concavePowerPenalty_of_ne_zero ht
    (hψ.differentiableAt one_ne_zero).hasDerivAt

/-- Limiting subdifferential of `concavePowerPenalty lam p ψ` at `t ≠ 0` when `ψ` is `C¹` at
`|t| ^ p`. -/
theorem limitingSubdiff_concavePowerPenalty_of_ne_zero_of_contDiffAt {lam p : ℝ} {ψ : ℝ → ℝ}
    {t : ℝ} (ht : t ≠ 0) (hψ : ContDiffAt ℝ 1 ψ (|t| ^ p)) :
    limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam p ψ s : EReal)) t =
      {(lam * deriv ψ (|t| ^ p) * p * |t| ^ (p - 1) * Real.sign t) •
        ContinuousLinearMap.id ℝ ℝ} :=
  limitingSubdiff_concavePowerPenalty_of_ne_zero ht hψ
    (hψ.differentiableAt one_ne_zero).hasDerivAt

/-- When `lam = 0`, the Fréchet subdifferential of `concavePowerPenalty 0 p ψ` is `{0}`
everywhere. -/
theorem frechetSubdiff_concavePowerPenalty_zero_left (p : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    frechetSubdiff (fun s : ℝ ↦ (concavePowerPenalty 0 p ψ s : EReal)) t = {0} := by
  have hfun : (fun s ↦ (concavePowerPenalty 0 p ψ s : EReal)) = fun _ ↦ ((0 : ℝ) : EReal) :=
    funext fun s ↦ by simp
  rw [hfun, frechetSubdiff_coe_eq_singleton_smul_of_hasDerivAt (hasDerivAt_const t (0 : ℝ)),
    zero_smul]

/-- When `lam = 0`, the limiting subdifferential of `concavePowerPenalty 0 p ψ` is `{0}`
everywhere. -/
theorem limitingSubdiff_concavePowerPenalty_zero_left (p : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    limitingSubdiff (fun s ↦ (concavePowerPenalty 0 p ψ s : EReal)) t = {0} := by
  have hfun : (fun s ↦ (concavePowerPenalty 0 p ψ s : EReal)) = fun _ ↦ ((0 : ℝ) : EReal) :=
    funext fun s ↦ by simp
  rw [hfun, limitingSubdiff_coe_eq_singleton_smul_of_contDiffAt (contDiffAt_const (c := (0 : ℝ)))
    (hasDerivAt_const t (0 : ℝ)), zero_smul]

private lemma frechetSubdiff_1d_eq_univ_of_cusp_right_and_left {g : ℝ → ℝ} {t0 : ℝ}
    (hright : Tendsto (fun t ↦ (g t - g t0) / (t - t0)) (𝓝[>] t0) atTop)
    (hleft : Tendsto (fun t ↦ (g t - g t0) / (t - t0)) (𝓝[<] t0) atBot) :
    frechetSubdiff (fun s : ℝ ↦ (g s : EReal)) t0 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro ξ
  let c : ℝ := ξ 1
  have hξ_eq : ∀ s : ℝ, ξ s = c * s := fun s ↦ by
    calc ξ s = ξ (s • (1 : ℝ)) := by simp
      _ = s • ξ 1 := ξ.map_smul s 1
      _ = c * s := by simp [c, mul_comm]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  have hr : ∀ᶠ t in 𝓝[>] t0, c + ε ≤ (g t - g t0) / (t - t0) :=
    hright.eventually (eventually_ge_atTop (c + ε))
  have hl : ∀ᶠ t in 𝓝[<] t0, (g t - g t0) / (t - t0) ≤ c - ε :=
    hleft.eventually (eventually_le_atBot (c - ε))
  obtain ⟨r1, hr1_pos, hr1⟩ := Metric.mem_nhdsWithin_iff.1 hr
  obtain ⟨r2, hr2_pos, hr2⟩ := Metric.mem_nhdsWithin_iff.1 hl
  refine Metric.eventually_nhds_iff.2 ⟨min r1 r2, lt_min hr1_pos hr2_pos, fun t ht ↦ ?_⟩
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
  rcases lt_trichotomy t t0 with hlt | rfl | hgt
  · have hmem : t ∈ Metric.ball t0 r2 ∩ Set.Iio t0 :=
      ⟨Metric.mem_ball.2 (ht.trans_le (min_le_right _ _)), hlt⟩
    have hq : (g t - g t0) / (t - t0) ≤ c - ε := hr2 hmem
    have hneg : t - t0 < 0 := sub_neg.2 hlt
    have hmul : (c - ε) * (t - t0) ≤ g t - g t0 := by
      have h1 := mul_le_mul_of_nonpos_right hq hneg.le
      rwa [div_mul_cancel₀ _ hneg.ne] at h1
    rw [hξ_eq (t - t0), Real.norm_eq_abs, abs_of_neg hneg]
    nlinarith
  · simp
  · have hmem : t ∈ Metric.ball t0 r1 ∩ Set.Ioi t0 :=
      ⟨Metric.mem_ball.2 (ht.trans_le (min_le_left _ _)), hgt⟩
    have hq : c + ε ≤ (g t - g t0) / (t - t0) := hr1 hmem
    have hpos : 0 < t - t0 := sub_pos.2 hgt
    have hmul : (c + ε) * (t - t0) ≤ g t - g t0 := by
      have h1 := mul_le_mul_of_nonneg_right hq hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at h1
    rw [hξ_eq (t - t0), Real.norm_eq_abs, abs_of_pos hpos]
    nlinarith

/-- **Upward cusp at `0` for `0 < p < 1` (Fréchet subdifferential)**: if `0 < lam`, `0 < p < 1`,
and `ψ` has right derivative `ψ'_0 > 0` at `0` within `[0, ∞)`, then
`frechetSubdiff (concavePowerPenalty lam p ψ) 0 = Set.univ`. -/
theorem frechetSubdiff_concavePowerPenalty_zero_of_lt_one {lam p : ℝ} {ψ : ℝ → ℝ} {ψ'_0 : ℝ}
    (hlam : 0 < lam) (hp0 : 0 < p) (hp1 : p < 1) (hψ0 : HasDerivWithinAt ψ ψ'_0 (Set.Ici 0) 0)
    (hψ'_pos : 0 < ψ'_0) :
    frechetSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam p ψ s : EReal)) 0 = Set.univ := by
  have hr : Tendsto (fun t : ℝ ↦
      (concavePowerPenalty lam p ψ t - concavePowerPenalty lam p ψ 0) / t) (𝓝[>] 0) atTop := by
    have hpow_tendsto : Tendsto (fun t : ℝ ↦ t ^ p) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun t : ℝ ↦ t ^ p) 0 :=
          continuousAt_id.rpow_const (Or.inr hp0.le)
        simpa [Real.zero_rpow hp0.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ Real.rpow_pos_of_pos ht p
    have hslope_ψ : Tendsto (fun u : ℝ ↦ (ψ u - ψ 0) / u) (𝓝[>] 0) (𝓝 ψ'_0) := by
      have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ici (0 : ℝ) \ {0} := fun u hu ↦
        ⟨hu.le, ne_of_gt hu⟩
      have hs := (hasDerivWithinAt_iff_tendsto_slope.1 hψ0).mono_left (nhdsWithin_mono 0 hsub)
      refine hs.congr fun u ↦ ?_
      simp [slope_def_field, sub_zero]
    have hcomp : Tendsto (fun t : ℝ ↦ (ψ (t ^ p) - ψ 0) / (t ^ p)) (𝓝[>] 0) (𝓝 ψ'_0) :=
      hslope_ψ.comp hpow_tendsto
    have hneg_exp : Tendsto (fun t : ℝ ↦ t ^ (p - 1)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (sub_neg.2 hp1)
    have hprod : Tendsto (fun t : ℝ ↦ (lam * ((ψ (t ^ p) - ψ 0) / (t ^ p))) * t ^ (p - 1))
        (𝓝[>] 0) atTop :=
      ((tendsto_const_nhds.mul hcomp).pos_mul_atTop (mul_pos hlam hψ'_pos) hneg_exp)
    refine hprod.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
    have ht_ne : t ≠ 0 := ht.ne'
    have hpow_ne : t ^ p ≠ 0 := (Real.rpow_pos_of_pos ht p).ne'
    have hsub1 : t ^ (p - 1) = t ^ p / t := by
      rw [Real.rpow_sub ht, Real.rpow_one]
    simp only [concavePowerPenalty_def, abs_zero, Real.zero_rpow hp0.ne', abs_of_pos ht, hsub1]
    field_simp [ht_ne, hpow_ne]
  have hright : Tendsto (fun t : ℝ ↦
      (concavePowerPenalty lam p ψ t - concavePowerPenalty lam p ψ 0) / (t - 0))
      (𝓝[>] 0) atTop := by
    simpa only [sub_zero] using hr
  have hleft : Tendsto (fun t : ℝ ↦
      (concavePowerPenalty lam p ψ t - concavePowerPenalty lam p ψ 0) / (t - 0))
      (𝓝[<] 0) atBot := by
    have hneg_cont : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hneg_map : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hneg_cont
        (eventually_mem_nhdsWithin.mono fun t (ht : t < 0) ↦ neg_pos.2 ht)
    have hbot : Tendsto (fun t : ℝ ↦ -((concavePowerPenalty lam p ψ (-t) -
        concavePowerPenalty lam p ψ 0) / (-t))) (𝓝[<] 0) atBot :=
      tendsto_neg_atTop_atBot.comp (hr.comp hneg_map)
    refine hbot.congr fun t ↦ ?_
    rw [concavePowerPenalty_neg, sub_zero, div_neg]
    ring
  exact frechetSubdiff_1d_eq_univ_of_cusp_right_and_left hright hleft

/-- **Upward cusp at `0` for `0 < p < 1` (limiting subdifferential)**: under the same hypotheses as
`frechetSubdiff_concavePowerPenalty_zero_of_lt_one`,
`limitingSubdiff (concavePowerPenalty lam p ψ) 0 = Set.univ`. -/
theorem limitingSubdiff_concavePowerPenalty_zero_of_lt_one {lam p : ℝ} {ψ : ℝ → ℝ} {ψ'_0 : ℝ}
    (hlam : 0 < lam) (hp0 : 0 < p) (hp1 : p < 1) (hψ0 : HasDerivWithinAt ψ ψ'_0 (Set.Ici 0) 0)
    (hψ'_pos : 0 < ψ'_0) :
    limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam p ψ s : EReal)) 0 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro ξ
  refine frechetSubdiff_subset_limitingSubdiff _ (0 : ℝ) ?_
  rw [frechetSubdiff_concavePowerPenalty_zero_of_lt_one hlam hp0 hp1 hψ0 hψ'_pos]
  trivial

/-- `ContDiffOn` specialization of `frechetSubdiff_concavePowerPenalty_zero_of_lt_one`. -/
theorem frechetSubdiff_concavePowerPenalty_zero_of_lt_one_of_contDiffOn {lam p : ℝ} {ψ : ℝ → ℝ}
    (hlam : 0 < lam) (hp0 : 0 < p) (hp1 : p < 1) (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0))
    (hψ'_pos : 0 < derivWithin ψ (Set.Ici 0) 0) :
    frechetSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam p ψ s : EReal)) 0 = Set.univ :=
  frechetSubdiff_concavePowerPenalty_zero_of_lt_one hlam hp0 hp1
    ((hψ.differentiableOn one_ne_zero 0 Set.self_mem_Ici).hasDerivWithinAt) hψ'_pos

/-- `ContDiffOn` specialization of `limitingSubdiff_concavePowerPenalty_zero_of_lt_one`. -/
theorem limitingSubdiff_concavePowerPenalty_zero_of_lt_one_of_contDiffOn {lam p : ℝ} {ψ : ℝ → ℝ}
    (hlam : 0 < lam) (hp0 : 0 < p) (hp1 : p < 1) (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0))
    (hψ'_pos : 0 < derivWithin ψ (Set.Ici 0) 0) :
    limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam p ψ s : EReal)) 0 = Set.univ :=
  limitingSubdiff_concavePowerPenalty_zero_of_lt_one hlam hp0 hp1
    ((hψ.differentiableOn one_ne_zero 0 Set.self_mem_Ici).hasDerivWithinAt) hψ'_pos

/-- `ContDiffAt` specialization of `frechetSubdiff_concavePowerPenalty_zero_of_lt_one`. -/
theorem frechetSubdiff_concavePowerPenalty_zero_of_lt_one_of_contDiffAt {lam p : ℝ} {ψ : ℝ → ℝ}
    (hlam : 0 < lam) (hp0 : 0 < p) (hp1 : p < 1) (hψ : ContDiffAt ℝ 1 ψ 0)
    (hψ'_pos : 0 < deriv ψ 0) :
    frechetSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam p ψ s : EReal)) 0 = Set.univ :=
  frechetSubdiff_concavePowerPenalty_zero_of_lt_one hlam hp0 hp1
    ((hψ.differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt) hψ'_pos

/-- `ContDiffAt` specialization of `limitingSubdiff_concavePowerPenalty_zero_of_lt_one`. -/
theorem limitingSubdiff_concavePowerPenalty_zero_of_lt_one_of_contDiffAt {lam p : ℝ} {ψ : ℝ → ℝ}
    (hlam : 0 < lam) (hp0 : 0 < p) (hp1 : p < 1) (hψ : ContDiffAt ℝ 1 ψ 0)
    (hψ'_pos : 0 < deriv ψ 0) :
    limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam p ψ s : EReal)) 0 = Set.univ :=
  limitingSubdiff_concavePowerPenalty_zero_of_lt_one hlam hp0 hp1
    ((hψ.differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt) hψ'_pos

private lemma clm_one_mul_eq (ξ : ℝ →L[ℝ] ℝ) (s : ℝ) : ξ s = ξ 1 * s := by
  calc ξ s = ξ (s • (1 : ℝ)) := by simp
    _ = s • ξ 1 := ξ.map_smul s 1
    _ = ξ 1 * s := by simp [mul_comm]

private lemma mem_frechetSubdiff_1d_abs_kink_iff {g : ℝ → ℝ} {a : ℝ}
    (hright : HasDerivWithinAt g a (Set.Ici 0) 0)
    (hleft : HasDerivWithinAt g (-a) (Set.Iic 0) 0)
    {ξ : ℝ →L[ℝ] ℝ} :
    ξ ∈ frechetSubdiff (fun s : ℝ ↦ (g s : EReal)) 0 ↔ |ξ 1| ≤ a := by
  let c : ℝ := ξ 1
  have hξ_eq : ∀ s : ℝ, ξ s = c * s := clm_one_mul_eq ξ
  constructor
  · intro hξ
    have ha_ge : c ≤ a := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1r : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          ((g 0 : EReal)).toReal + ξ (t - 0) - (ε / 2) * ‖t - 0‖ ≤ g t :=
        ((hξ.2.2 (ε / 2) (half_pos hε)).filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ by
          simpa only [EReal.toReal_coe, EReal.coe_le_coe_iff] using ht
      have h2r : ∀ᶠ t in 𝓝[>] (0 : ℝ), (g t - g 0) / t < a + ε / 2 := by
        have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ici (0 : ℝ) \ {0} := fun u hu ↦ ⟨hu.le, ne_of_gt hu⟩
        refine (((hasDerivWithinAt_iff_tendsto_slope.1 hright).eventually
          (Metric.ball_mem_nhds a (half_pos hε))).filter_mono
            (nhdsWithin_mono 0 hsub)).mono fun t ht ↦ ?_
        rw [Real.dist_eq, slope_def_field, sub_zero] at ht; linarith [(abs_lt.1 ht).2]
      obtain ⟨t, ht0 : 0 < t, hlt, hgt⟩ := (eventually_mem_nhdsWithin.and (h1r.and h2r)).exists
      rw [EReal.toReal_coe, sub_zero, hξ_eq t, Real.norm_eq_abs, abs_of_pos ht0] at hlt
      have hmul2 : g t - g 0 < (a + ε / 2) * t := by
        have h := mul_lt_mul_of_pos_right hgt ht0; rwa [div_mul_cancel₀ _ ht0.ne'] at h
      have hle := lt_of_mul_lt_mul_right (by linarith : (c - ε / 2) * t < (a + ε / 2) * t) ht0.le
      linarith
    have ha_le : -a ≤ c := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1l : ∀ᶠ t in 𝓝[<] (0 : ℝ),
          ((g 0 : EReal)).toReal + ξ (t - 0) - (ε / 2) * ‖t - 0‖ ≤ g t :=
        ((hξ.2.2 (ε / 2) (half_pos hε)).filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ by
          simpa only [EReal.toReal_coe, EReal.coe_le_coe_iff] using ht
      have h2l : ∀ᶠ t in 𝓝[<] (0 : ℝ), -a - ε / 2 < (g t - g 0) / t := by
        have hsub : Set.Iio (0 : ℝ) ⊆ Set.Iic (0 : ℝ) \ {0} := fun u hu ↦ ⟨hu.le, ne_of_lt hu⟩
        refine (((hasDerivWithinAt_iff_tendsto_slope.1 hleft).eventually
          (Metric.ball_mem_nhds (-a) (half_pos hε))).filter_mono
            (nhdsWithin_mono 0 hsub)).mono fun t ht ↦ ?_
        rw [Real.dist_eq, slope_def_field, sub_zero] at ht; linarith [(abs_lt.1 ht).1]
      obtain ⟨t, ht0 : t < 0, hlt, hgt⟩ := (eventually_mem_nhdsWithin.and (h1l.and h2l)).exists
      rw [EReal.toReal_coe, sub_zero, hξ_eq t, Real.norm_eq_abs, abs_of_neg ht0] at hlt
      have hmul2 : g t - g 0 < (-a - ε / 2) * t := by
        have h := mul_lt_mul_of_neg_right hgt ht0; rwa [div_mul_cancel₀ _ ht0.ne] at h
      have hgt_c : -a - ε / 2 < c + ε / 2 := by
        by_contra hnot
        exact absurd (mul_le_mul_of_nonpos_right (not_lt.1 hnot) ht0.le)
          (not_le.2 (by linarith : (c + ε / 2) * t < (-a - ε / 2) * t))
      linarith
    exact abs_le.2 ⟨ha_le, ha_ge⟩
  · intro hc
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
    obtain ⟨hc1, hc2⟩ := abs_le.1 hc
    obtain ⟨r1, hr1_pos, hr1⟩ := Metric.mem_nhdsWithin_iff.1
      ((hasDerivWithinAt_iff_tendsto_slope.1 hright).eventually (Metric.ball_mem_nhds a hε))
    obtain ⟨r2, hr2_pos, hr2⟩ := Metric.mem_nhdsWithin_iff.1
      ((hasDerivWithinAt_iff_tendsto_slope.1 hleft).eventually (Metric.ball_mem_nhds (-a) hε))
    refine Metric.eventually_nhds_iff.2 ⟨min r1 r2, lt_min hr1_pos hr2_pos, fun t ht ↦ ?_⟩
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hq : dist (slope g 0 t) (-a) < ε :=
        hr2 ⟨Metric.mem_ball.2 (ht.trans_le (min_le_right _ _)), hlt.le, hlt.ne⟩
      rw [Real.dist_eq, slope_def_field, sub_zero] at hq
      have hmul : (-a + ε) * t ≤ g t - g 0 := by
        have h1 := mul_le_mul_of_nonpos_right (show (g t - g 0) / t ≤ -a + ε by
          linarith [(abs_lt.1 hq).2]) hlt.le
        rwa [div_mul_cancel₀ _ hlt.ne] at h1
      rw [sub_zero, hξ_eq t, Real.norm_eq_abs, abs_of_neg hlt]; nlinarith
    · simp
    · have hq : dist (slope g 0 t) a < ε :=
        hr1 ⟨Metric.mem_ball.2 (ht.trans_le (min_le_left _ _)), hgt.le, hgt.ne'⟩
      rw [Real.dist_eq, slope_def_field, sub_zero] at hq
      have hmul : (a - ε) * t ≤ g t - g 0 := by
        have h1 := mul_le_mul_of_nonneg_right (show a - ε ≤ (g t - g 0) / t by
          linarith [(abs_lt.1 hq).1]) hgt.le
        rwa [div_mul_cancel₀ _ hgt.ne'] at h1
      rw [sub_zero, hξ_eq t, Real.norm_eq_abs, abs_of_pos hgt]; nlinarith

private lemma hasDerivWithinAt_concavePowerPenalty_one_right {lam : ℝ} {ψ : ℝ → ℝ} {ψ'_0 : ℝ}
    (hψ0 : HasDerivWithinAt ψ ψ'_0 (Set.Ici 0) 0) :
    HasDerivWithinAt (concavePowerPenalty lam 1 ψ) (lam * ψ'_0) (Set.Ici 0) 0 := by
  have hpow : HasDerivWithinAt (fun t : ℝ ↦ |t| ^ (1 : ℝ)) 1 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).congr_of_eventuallyEq_of_mem
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 ≤ t) ↦ by
        simp [Real.rpow_one, abs_of_nonneg ht]) Set.self_mem_Ici
  have hcomp : HasDerivWithinAt (fun t : ℝ ↦ ψ (|t| ^ (1 : ℝ))) (ψ'_0 * 1) (Set.Ici 0) 0 :=
    HasDerivWithinAt.comp (0 : ℝ) (by simpa using hψ0) hpow fun t (ht : 0 ≤ t) ↦ by
      simp [Real.rpow_one, abs_of_nonneg ht, ht]
  exact (hcomp.const_mul lam).congr_deriv (by ring)

private lemma hasDerivWithinAt_concavePowerPenalty_one_left {lam : ℝ} {ψ : ℝ → ℝ} {ψ'_0 : ℝ}
    (hψ0 : HasDerivWithinAt ψ ψ'_0 (Set.Ici 0) 0) :
    HasDerivWithinAt (concavePowerPenalty lam 1 ψ) (-(lam * ψ'_0)) (Set.Iic 0) 0 := by
  have hpow : HasDerivWithinAt (fun t : ℝ ↦ |t| ^ (1 : ℝ)) (-1) (Set.Iic 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Set.Iic 0)).neg.congr_of_eventuallyEq_of_mem
      (eventually_mem_nhdsWithin.mono fun t (ht : t ≤ 0) ↦ by
        simp [Real.rpow_one, abs_of_nonpos ht]) Set.self_mem_Iic
  have hcomp : HasDerivWithinAt (fun t : ℝ ↦ ψ (|t| ^ (1 : ℝ))) (ψ'_0 * (-1)) (Set.Iic 0) 0 :=
    HasDerivWithinAt.comp (0 : ℝ) (by simpa using hψ0) hpow fun t (ht : t ≤ 0) ↦ by
      simp [Real.rpow_one, abs_of_nonpos ht, neg_nonneg.2 ht]
  exact (hcomp.const_mul lam).congr_deriv (by ring)

/-- **V-shaped kink at `0` for `p = 1` (Fréchet subdifferential)**: when `ψ` has right derivative
`ψ'_0` at `0` within `[0, ∞)`, `ξ ∈ frechetSubdiff (concavePowerPenalty lam 1 ψ) 0` if and only
if `|ξ 1| ≤ lam * ψ'_0`. (When `lam * ψ'_0 < 0`, this is empty.) -/
theorem mem_frechetSubdiff_concavePowerPenalty_one_zero_iff {lam : ℝ} {ψ : ℝ → ℝ} {ψ'_0 : ℝ}
    (hψ0 : HasDerivWithinAt ψ ψ'_0 (Set.Ici 0) 0) {ξ : ℝ →L[ℝ] ℝ} :
    ξ ∈ frechetSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam 1 ψ s : EReal)) 0 ↔
      |ξ 1| ≤ lam * ψ'_0 :=
  mem_frechetSubdiff_1d_abs_kink_iff
    (hasDerivWithinAt_concavePowerPenalty_one_right hψ0)
    (hasDerivWithinAt_concavePowerPenalty_one_left hψ0)

private lemma mem_limitingSubdiff_concavePowerPenalty_one_zero_iff_local {lam : ℝ} {ψ : ℝ → ℝ}
    {ψ'_0 : ℝ} (hψ0 : HasDerivWithinAt ψ ψ'_0 (Set.Ici 0) 0)
    (hψ_c1 : ∀ᶠ u in 𝓝[>] 0, ContDiffAt ℝ 1 ψ u)
    (hderiv_tendsto : Tendsto (deriv ψ) (𝓝[>] 0) (𝓝 ψ'_0))
    (hψ_cont : ContinuousWithinAt ψ (Set.Ici 0) 0) {ξ : ℝ →L[ℝ] ℝ} :
    ξ ∈ limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam 1 ψ s : EReal)) 0 ↔
      |ξ 1| ≤ lam * ψ'_0 ∨ |ξ 1| = |lam * ψ'_0| := by
  have hpen_cont : ContinuousAt (concavePowerPenalty lam 1 ψ) 0 := by
    refine continuousAt_const.mul ?_
    simpa [continuousWithinAt_univ, Real.rpow_one, Function.comp_def] using ContinuousWithinAt.comp
      (s := (Set.univ : Set ℝ)) (t := Set.Ici (0 : ℝ)) (by simpa using hψ_cont)
      continuous_abs.continuousWithinAt (fun t _ ↦ abs_nonneg t)
  constructor
  · rintro ⟨_, _, u, η, hmem, hu, _, hη⟩
    have hη1 : Tendsto (fun n ↦ η n 1) atTop (𝓝 (ξ 1)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto _).comp hη
    by_cases hsub : ∃ᶠ n in atTop, u n = 0
    · obtain ⟨φ, hφ_mono, hφ0⟩ := extraction_of_frequently_atTop hsub
      exact Or.inl (le_of_tendsto (hη1.comp hφ_mono.tendsto_atTop).abs
        (Eventually.of_forall fun k ↦ by
          have hk := hmem (φ k); rw [hφ0 k] at hk
          exact (mem_frechetSubdiff_concavePowerPenalty_one_zero_iff hψ0).1 hk))
    · rw [not_frequently, eventually_atTop] at hsub
      obtain ⟨N0, hN0⟩ := hsub
      have hu_abs : Tendsto (fun n ↦ |u n|) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [Function.comp_def] using continuous_abs.continuousAt.tendsto.comp hu)
          (eventually_atTop.2 ⟨N0, fun n hn ↦ abs_pos.2 (hN0 n hn)⟩)
      obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hu_abs.eventually hψ_c1)
      let N : ℕ := max N0 N1
      have hseq : ∀ n ≥ N, η n 1 = lam * deriv ψ |u n| * Real.sign (u n) := fun n hn ↦ by
        have hmem_n := hmem n
        have hu_ne : u n ≠ 0 := hN0 n (le_trans (le_max_left _ _) hn)
        have hdiff_u : HasDerivAt ψ (deriv ψ |u n|) (|u n| ^ (1 : ℝ)) := by
          rw [Real.rpow_one]
          exact ((hN1 n (le_trans (le_max_right _ _) hn)).differentiableAt one_ne_zero).hasDerivAt
        rw [frechetSubdiff_concavePowerPenalty_of_ne_zero hu_ne hdiff_u,
          Set.mem_singleton_iff] at hmem_n
        simpa [smul_apply, smul_eq_mul, mul_one, sub_self, Real.rpow_zero] using
          congrArg (· (1 : ℝ)) hmem_n
      have hev_eq : ∀ᶠ n in atTop, |η n 1| = |lam * deriv ψ (|u n|)| := by
        refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
        rw [hseq n hn, abs_mul]
        rcases Real.sign_apply_eq_of_ne_zero (u n) (hN0 n (le_trans (le_max_left _ _) hn)) with
          hs | hs <;> simp [hs]
      right
      exact tendsto_nhds_unique hη1.abs
        (((tendsto_const_nhds.mul (hderiv_tendsto.comp hu_abs)).abs).congr'
          (hev_eq.mono fun _ h ↦ h.symm))
  · rintro (hle | heq)
    · exact frechetSubdiff_subset_limitingSubdiff _ (0 : ℝ)
        ((mem_frechetSubdiff_concavePowerPenalty_one_zero_iff hψ0).2 hle)
    · have hinv_pos : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_one_div_add_atTop_nhds_zero_nat
          (Eventually.of_forall fun n ↦ Set.mem_Ioi.2 (by positivity))
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hinv_pos.eventually hψ_c1)
      let xseq : ℕ → ℝ := fun n ↦ 1 / (((n + N : ℕ) : ℝ) + 1)
      have hxseq_pos : ∀ n : ℕ, 0 < xseq n := fun n ↦ by positivity
      have hxseq_tendsto : Tendsto xseq atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N)
      have hxseq_gt : Tendsto xseq atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxseq_tendsto
          (Eventually.of_forall fun n ↦ Set.mem_Ioi.2 (hxseq_pos n))
      have hclm_cont : Continuous (fun c : ℝ ↦ c • ContinuousLinearMap.id ℝ ℝ) :=
        continuous_id.smul continuous_const
      rcases abs_eq_abs.1 heq with hpos_val | hneg_val
      · refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, xseq,
          fun n ↦ (lam * deriv ψ (xseq n)) • ContinuousLinearMap.id ℝ ℝ, fun n ↦ ?_,
          hxseq_tendsto, by
            simpa only [EReal.toReal_coe, Function.comp_def] using
              hpen_cont.tendsto.comp hxseq_tendsto, ?_⟩
        · have hd : HasDerivAt ψ (deriv ψ (xseq n)) (|(xseq n)| ^ (1 : ℝ)) := by
            rw [Real.rpow_one, abs_of_pos (hxseq_pos n)]
            exact ((hN (n + N) (Nat.le_add_left N n)).differentiableAt one_ne_zero).hasDerivAt
          rw [frechetSubdiff_concavePowerPenalty_of_ne_zero (hxseq_pos n).ne' hd,
            Set.mem_singleton_iff]
          simp [abs_of_pos (hxseq_pos n), Real.sign_of_pos (hxseq_pos n)]
        · rw [show ξ = (lam * ψ'_0) • ContinuousLinearMap.id ℝ ℝ from
            ContinuousLinearMap.ext_ring (by simp [hpos_val])]
          exact (hclm_cont.tendsto _).comp (tendsto_const_nhds.mul (hderiv_tendsto.comp hxseq_gt))
      · refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun n ↦ -xseq n,
          fun n ↦ (-(lam * deriv ψ (xseq n))) • ContinuousLinearMap.id ℝ ℝ, fun n ↦ ?_,
          by simpa using hxseq_tendsto.neg, ?_, ?_⟩
        · have hn_neg : -xseq n < 0 := neg_lt_zero.2 (hxseq_pos n)
          have hd : HasDerivAt ψ (deriv ψ (xseq n)) (|(-xseq n)| ^ (1 : ℝ)) := by
            rw [Real.rpow_one, abs_neg, abs_of_pos (hxseq_pos n)]
            exact ((hN (n + N) (Nat.le_add_left N n)).differentiableAt one_ne_zero).hasDerivAt
          rw [frechetSubdiff_concavePowerPenalty_of_ne_zero hn_neg.ne hd, Set.mem_singleton_iff]
          simp [abs_of_neg hn_neg, Real.sign_of_neg hn_neg]
        · simpa only [EReal.toReal_coe, Function.comp_def] using
            hpen_cont.tendsto.comp (by simpa using hxseq_tendsto.neg)
        · rw [show ξ = (-(lam * ψ'_0)) • ContinuousLinearMap.id ℝ ℝ from
            ContinuousLinearMap.ext_ring (by simp [hneg_val])]
          exact (hclm_cont.tendsto _).comp
            ((tendsto_const_nhds.mul (hderiv_tendsto.comp hxseq_gt)).neg)

/-- **V-shaped kink at `0` for `p = 1` (limiting subdifferential)**: when `ψ` is `C¹` on `[0, ∞)`,
`ξ ∈ limitingSubdiff (concavePowerPenalty lam 1 ψ) 0` if and only if either `|ξ 1| ≤ lam * ψ'_0`
or `|ξ 1| = |lam * ψ'_0|` (which collapses to `|ξ 1| ≤ lam * ψ'_0` when `0 ≤ lam * ψ'_0` and to
`{±(lam * ψ'_0)}` when `lam * ψ'_0 < 0`). -/
theorem mem_limitingSubdiff_concavePowerPenalty_one_zero_iff {lam : ℝ} {ψ : ℝ → ℝ} {ψ'_0 : ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0)) (hψ0 : HasDerivWithinAt ψ ψ'_0 (Set.Ici 0) 0)
    {ξ : ℝ →L[ℝ] ℝ} :
    ξ ∈ limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam 1 ψ s : EReal)) 0 ↔
      |ξ 1| ≤ lam * ψ'_0 ∨ |ξ 1| = |lam * ψ'_0| := by
  have hψ'_eq : derivWithin ψ (Set.Ici 0) 0 = ψ'_0 :=
    hψ0.derivWithin (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici)
  have hderiv_tendsto : Tendsto (deriv ψ) (𝓝[>] 0) (𝓝 ψ'_0) := by
    have hc : ContinuousWithinAt (derivWithin ψ (Set.Ici 0)) (Set.Ici 0) 0 :=
      (hψ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl) 0 Set.self_mem_Ici
    have hc' : Tendsto (derivWithin ψ (Set.Ici 0)) (𝓝[>] 0) (𝓝 ψ'_0) := by
      rw [← hψ'_eq]
      exact hc.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    refine hc'.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with u (hu : 0 < u)
    exact derivWithin_of_mem_nhds (f := ψ) (Ici_mem_nhds hu)
  have hψ_c1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 1 ψ u :=
    eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ hψ.contDiffAt (Ici_mem_nhds hu)
  exact mem_limitingSubdiff_concavePowerPenalty_one_zero_iff_local hψ0 hψ_c1 hderiv_tendsto
    (hψ.continuousOn 0 Set.self_mem_Ici)

/-- `ContDiffOn` specialization of `mem_frechetSubdiff_concavePowerPenalty_one_zero_iff`. -/
theorem mem_frechetSubdiff_concavePowerPenalty_one_zero_iff_of_contDiffOn {lam : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0)) {ξ : ℝ →L[ℝ] ℝ} :
    ξ ∈ frechetSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam 1 ψ s : EReal)) 0 ↔
      |ξ 1| ≤ lam * derivWithin ψ (Set.Ici 0) 0 :=
  mem_frechetSubdiff_concavePowerPenalty_one_zero_iff
    (hψ.differentiableOn one_ne_zero 0 Set.self_mem_Ici).hasDerivWithinAt

/-- `ContDiffOn` specialization of `mem_limitingSubdiff_concavePowerPenalty_one_zero_iff`. -/
theorem mem_limitingSubdiff_concavePowerPenalty_one_zero_iff_of_contDiffOn {lam : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0)) {ξ : ℝ →L[ℝ] ℝ} :
    ξ ∈ limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam 1 ψ s : EReal)) 0 ↔
      |ξ 1| ≤ lam * derivWithin ψ (Set.Ici 0) 0 ∨
        |ξ 1| = |lam * derivWithin ψ (Set.Ici 0) 0| :=
  mem_limitingSubdiff_concavePowerPenalty_one_zero_iff hψ
    (hψ.differentiableOn one_ne_zero 0 Set.self_mem_Ici).hasDerivWithinAt

/-- `ContDiffAt` specialization of `mem_frechetSubdiff_concavePowerPenalty_one_zero_iff`. -/
theorem mem_frechetSubdiff_concavePowerPenalty_one_zero_iff_of_contDiffAt {lam : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiffAt ℝ 1 ψ 0) {ξ : ℝ →L[ℝ] ℝ} :
    ξ ∈ frechetSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam 1 ψ s : EReal)) 0 ↔
      |ξ 1| ≤ lam * deriv ψ 0 :=
  mem_frechetSubdiff_concavePowerPenalty_one_zero_iff
    (hψ.differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt

/-- `ContDiffAt` specialization of `mem_limitingSubdiff_concavePowerPenalty_one_zero_iff`. -/
theorem mem_limitingSubdiff_concavePowerPenalty_one_zero_iff_of_contDiffAt {lam : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiffAt ℝ 1 ψ 0) {ξ : ℝ →L[ℝ] ℝ} :
    ξ ∈ limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam 1 ψ s : EReal)) 0 ↔
      |ξ 1| ≤ lam * deriv ψ 0 ∨ |ξ 1| = |lam * deriv ψ 0| := by
  have hd : HasDerivWithinAt ψ (deriv ψ 0) (Set.Ici 0) 0 :=
    (hψ.differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt
  have hψ_c1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 1 ψ u :=
    (hψ.eventually (by decide)).filter_mono nhdsWithin_le_nhds
  have hderiv_tendsto : Tendsto (deriv ψ) (𝓝[>] 0) (𝓝 (deriv ψ 0)) := by
    have hfd : ContinuousAt (fderiv ℝ ψ) 0 := hψ.continuousAt_fderiv one_ne_zero
    have hcont : ContinuousAt (fun x : ℝ ↦ fderiv ℝ ψ x 1) 0 :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto _).comp hfd.tendsto
    exact (hcont : ContinuousAt (deriv ψ) 0).tendsto.mono_left nhdsWithin_le_nhds
  exact mem_limitingSubdiff_concavePowerPenalty_one_zero_iff_local hd hψ_c1 hderiv_tendsto
    hψ.continuousAt.continuousWithinAt

end ConcavePower1D

/-! ### 2. Scaled Stationarity Equations -/

section ScaledStationarity

private lemma abs_eq_mul_sign {t : ℝ} (ht : t ≠ 0) : |t| = t * Real.sign t := by
  rcases Ne.lt_or_gt ht with hlt | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring

private lemma abs_rpow_eq_abs_mul_sub_one {t p : ℝ} (ht : t ≠ 0) :
    |t| ^ p = |t| * |t| ^ (p - 1) := by
  conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add (abs_pos.2 ht), Real.rpow_one]

/-- **Scaled first-order stationarity equation (nonzero coordinates)**: if `(-g) • id` belongs to
the limiting subdifferential of `concavePowerPenalty lam p ψ` at `t ≠ 0`, then
`t * g + lam * ψ' * p * |t| ^ p = 0`. -/
theorem scaled_stationarity_of_neg_mem_limitingSubdiff {lam p ψ' t g : ℝ} {ψ : ℝ → ℝ}
    (ht : t ≠ 0) (hψc : ContDiffAt ℝ 1 ψ (|t| ^ p)) (hψd : HasDerivAt ψ ψ' (|t| ^ p))
    (hmem : (-g) • ContinuousLinearMap.id ℝ ℝ ∈
      limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam p ψ s : EReal)) t) :
    t * g + lam * ψ' * p * |t| ^ p = 0 := by
  rw [limitingSubdiff_concavePowerPenalty_of_ne_zero ht hψc hψd, Set.mem_singleton_iff] at hmem
  have h1 := congrArg (· (1 : ℝ)) hmem
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at h1
  calc t * g + lam * ψ' * p * |t| ^ p
      = -((-g) * t) + lam * ψ' * p * (|t| * |t| ^ (p - 1)) := by
          rw [abs_rpow_eq_abs_mul_sub_one ht]; ring
    _ = -((lam * ψ' * p * |t| ^ (p - 1) * Real.sign t) * t) +
          lam * ψ' * p * (|t| * |t| ^ (p - 1)) := by rw [h1]
    _ = lam * ψ' * p * |t| ^ (p - 1) * (|t| - t * Real.sign t) := by ring
    _ = 0 := by rw [← abs_eq_mul_sign ht, sub_self, mul_zero]

/-- **Scaled first-order stationarity equation (all coordinates `t : ℝ`)**: for `0 < p` and `ψ`
`C¹` on `[0, ∞)`, if `(-g) • id` lies in `limitingSubdiff (concavePowerPenalty lam p ψ) t`, then
`t * g + lam * deriv ψ (|t| ^ p) * p * |t| ^ p = 0`. -/
theorem scaled_stationarity_of_neg_mem_limitingSubdiff_of_contDiffOn {lam p t g : ℝ} {ψ : ℝ → ℝ}
    (hp0 : 0 < p) (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0))
    (hmem : (-g) • ContinuousLinearMap.id ℝ ℝ ∈
      limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam p ψ s : EReal)) t) :
    t * g + lam * deriv ψ (|t| ^ p) * p * |t| ^ p = 0 := by
  by_cases ht : t = 0
  · subst ht; simp [Real.zero_rpow hp0.ne']
  · have hpos : 0 < |t| ^ p := Real.rpow_pos_of_pos (abs_pos.2 ht) p
    have hc1 : ContDiffAt ℝ 1 ψ (|t| ^ p) := hψ.contDiffAt (Ici_mem_nhds hpos)
    exact scaled_stationarity_of_neg_mem_limitingSubdiff ht hc1
      (hc1.differentiableAt one_ne_zero).hasDerivAt hmem

/-- **Scaled stationarity equivalence for `0 < p < 1`**: when `0 < lam`, `0 < p < 1`, and `ψ` is
`C¹` on `[0, ∞)` with positive derivative at `0`, `(-g) • id ∈ limitingSubdiff ... t` holds if and
only if `t * g + lam * deriv ψ (|t| ^ p) * p * |t| ^ p = 0`. -/
theorem neg_mem_limitingSubdiff_concavePowerPenalty_iff_scaled_of_lt_one {lam p t g : ℝ}
    {ψ : ℝ → ℝ} (hlam : 0 < lam) (hp0 : 0 < p) (hp1 : p < 1)
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0)) (hψ'_pos : 0 < derivWithin ψ (Set.Ici 0) 0) :
    (-g) • ContinuousLinearMap.id ℝ ℝ ∈
        limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam p ψ s : EReal)) t ↔
      t * g + lam * deriv ψ (|t| ^ p) * p * |t| ^ p = 0 := by
  constructor
  · exact scaled_stationarity_of_neg_mem_limitingSubdiff_of_contDiffOn hp0 hψ
  · intro hscaled
    by_cases ht : t = 0
    · subst ht
      rw [limitingSubdiff_concavePowerPenalty_zero_of_lt_one_of_contDiffOn hlam hp0 hp1 hψ hψ'_pos]
      trivial
    · rw [limitingSubdiff_concavePowerPenalty_of_ne_zero_of_contDiffOn ht hψ, Set.mem_singleton_iff]
      apply ContinuousLinearMap.ext_ring
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
      have hmul_t : t * ((-g) - lam * deriv ψ (|t| ^ p) * p * |t| ^ (p - 1) * Real.sign t) = 0 := by
        calc t * ((-g) - lam * deriv ψ (|t| ^ p) * p * |t| ^ (p - 1) * Real.sign t)
            = -(t * g + lam * deriv ψ (|t| ^ p) * p * ((t * Real.sign t) * |t| ^ (p - 1))) := by
              ring
          _ = -(t * g + lam * deriv ψ (|t| ^ p) * p * |t| ^ p) := by
              rw [← abs_eq_mul_sign ht, ← abs_rpow_eq_abs_mul_sub_one ht]
          _ = 0 := by rw [hscaled, neg_zero]
      exact sub_eq_zero.1 ((mul_eq_zero.1 hmul_t).resolve_left ht)

private lemma neg_smul_mem_singleton_iff {a g : ℝ} :
    (-g) • ContinuousLinearMap.id ℝ ℝ ∈ ({a • ContinuousLinearMap.id ℝ ℝ} : Set (ℝ →L[ℝ] ℝ)) ↔
      g = -a := by
  rw [Set.mem_singleton_iff]
  constructor
  · intro h
    have h1 := congrArg (· (1 : ℝ)) h
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at h1
    linarith
  · intro hg; subst hg; congr 1; ring

private lemma neg_smul_mem_kink_zero_iff {a g : ℝ} (ha : 0 ≤ a) :
    (|((-g) • ContinuousLinearMap.id ℝ ℝ) 1| ≤ a ∨
        |((-g) • ContinuousLinearMap.id ℝ ℝ) 1| = |a|) ↔
      |g| ≤ a := by
  have h1 : |((-g) • ContinuousLinearMap.id ℝ ℝ) 1| = |g| := by simp [abs_neg]
  rw [h1, abs_of_nonneg ha]
  exact ⟨fun h ↦ h.elim id (fun heq ↦ heq.le), fun hle ↦ Or.inl hle⟩

/-- **Scaled stationarity equivalence for `p = 1`**: when `0 ≤ lam`, `ψ` is `C¹` on `[0, ∞)`, and
`0 ≤ derivWithin ψ (Set.Ici 0) 0`, `(-g) • id ∈ limitingSubdiff ... t` holds if and only if
`t * g + lam * deriv ψ |t| * |t| = 0 ∧ (t = 0 → |g| ≤ lam * derivWithin ψ (Set.Ici 0) 0)`. -/
theorem neg_mem_limitingSubdiff_concavePowerPenalty_one_iff_scaled {lam t g : ℝ} {ψ : ℝ → ℝ}
    (hlam : 0 ≤ lam) (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0))
    (hψ'_nonneg : 0 ≤ derivWithin ψ (Set.Ici 0) 0) :
    (-g) • ContinuousLinearMap.id ℝ ℝ ∈
        limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam 1 ψ s : EReal)) t ↔
      t * g + lam * deriv ψ |t| * |t| = 0 ∧
        (t = 0 → |g| ≤ lam * derivWithin ψ (Set.Ici 0) 0) := by
  by_cases ht : t = 0
  · subst ht
    rw [mem_limitingSubdiff_concavePowerPenalty_one_zero_iff_of_contDiffOn hψ,
      neg_smul_mem_kink_zero_iff (mul_nonneg hlam hψ'_nonneg)]
    simp only [zero_mul, abs_zero, mul_zero, add_zero, true_and, forall_const]
  · rw [limitingSubdiff_concavePowerPenalty_of_ne_zero_of_contDiffOn ht hψ, Set.mem_singleton_iff]
    constructor
    · intro hmem
      refine ⟨?_, fun h0 ↦ False.elim (ht h0)⟩
      have h1 := congrArg (· (1 : ℝ)) hmem
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
        Real.rpow_one, sub_self, Real.rpow_zero] at h1
      calc t * g + lam * deriv ψ |t| * |t|
          = -((-g) * t) + lam * deriv ψ |t| * (t * Real.sign t) := by
              rw [← abs_eq_mul_sign ht]; ring
        _ = 0 := by rw [h1]; ring
    · rintro ⟨hscaled, _⟩
      apply ContinuousLinearMap.ext_ring
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
        Real.rpow_one, sub_self, Real.rpow_zero]
      have hmul_t : t * ((-g) - lam * deriv ψ |t| * Real.sign t) = 0 := by
        calc t * ((-g) - lam * deriv ψ |t| * Real.sign t)
            = -(t * g + lam * deriv ψ |t| * (t * Real.sign t)) := by ring
          _ = -(t * g + lam * deriv ψ |t| * |t|) := by rw [← abs_eq_mul_sign ht]
          _ = 0 := by rw [hscaled, neg_zero]
      exact sub_eq_zero.1 ((mul_eq_zero.1 hmul_t).resolve_left ht)

/-- **Characterization of `-g ∈ ∂(lam · ψ(|·|^p))(t)` for `0 < p < 1`**: when `0 < lam`,
`0 < p < 1`, and `ψ` is `C¹` on `[0, ∞)` with positive derivative at `0`, `-g • id` lies in the
limiting subdifferential at `t` if and only if either `t = 0`, or
`t ≠ 0 ∧ g = -(lam * deriv ψ (|t| ^ p) * p * |t| ^ (p - 1) * Real.sign t)`. -/
theorem neg_mem_limitingSubdiff_concavePowerPenalty_iff_of_lt_one {lam p t g : ℝ} {ψ : ℝ → ℝ}
    (hlam : 0 < lam) (hp0 : 0 < p) (hp1 : p < 1) (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0))
    (hψ'_pos : 0 < derivWithin ψ (Set.Ici 0) 0) :
    (-g) • ContinuousLinearMap.id ℝ ℝ ∈
        limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam p ψ s : EReal)) t ↔
      t = 0 ∨ (t ≠ 0 ∧ g = -(lam * deriv ψ (|t| ^ p) * p * |t| ^ (p - 1) * Real.sign t)) := by
  by_cases ht : t = 0
  · subst ht; simp only [iff_true, ne_eq, not_true_eq_false, false_and, or_false]
    rw [limitingSubdiff_concavePowerPenalty_zero_of_lt_one_of_contDiffOn hlam hp0 hp1 hψ hψ'_pos]
    trivial
  · rw [limitingSubdiff_concavePowerPenalty_of_ne_zero_of_contDiffOn ht hψ,
      neg_smul_mem_singleton_iff]
    exact ⟨fun h ↦ Or.inr ⟨ht, h⟩, fun h ↦ h.elim (False.elim ∘ ht) (·.2)⟩

/-- **Characterization of `-g ∈ ∂(lam · ψ(|·|))(t)` for `p = 1`**: when `0 ≤ lam`, `ψ` is `C¹` on
`[0, ∞)`, and `0 ≤ derivWithin ψ (Set.Ici 0) 0`, `-g • id` lies in the limiting subdifferential
at `t` if and only if either `t = 0 ∧ |g| ≤ lam * derivWithin ψ (Set.Ici 0) 0`, or
`t ≠ 0 ∧ g = -(lam * deriv ψ |t| * Real.sign t)`. -/
theorem neg_mem_limitingSubdiff_concavePowerPenalty_one_iff {lam t g : ℝ} {ψ : ℝ → ℝ}
    (hlam : 0 ≤ lam) (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0))
    (hψ'_nonneg : 0 ≤ derivWithin ψ (Set.Ici 0) 0) :
    (-g) • ContinuousLinearMap.id ℝ ℝ ∈
        limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam 1 ψ s : EReal)) t ↔
      (t = 0 ∧ |g| ≤ lam * derivWithin ψ (Set.Ici 0) 0) ∨
        (t ≠ 0 ∧ g = -(lam * deriv ψ |t| * Real.sign t)) := by
  by_cases ht : t = 0
  · subst ht
    rw [mem_limitingSubdiff_concavePowerPenalty_one_zero_iff_of_contDiffOn hψ,
      neg_smul_mem_kink_zero_iff (mul_nonneg hlam hψ'_nonneg)]
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
  · rw [limitingSubdiff_concavePowerPenalty_of_ne_zero_of_contDiffOn ht hψ,
      neg_smul_mem_singleton_iff]
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
    exact ⟨fun h ↦ Or.inr ⟨ht, h⟩, fun h ↦ h.elim (fun h0 ↦ False.elim (ht h0.1)) (·.2)⟩

/-- `ContDiffAt` variant of `neg_mem_limitingSubdiff_concavePowerPenalty_iff_of_lt_one`. -/
theorem neg_mem_limitingSubdiff_concavePowerPenalty_iff_of_lt_one_of_contDiffAt {lam p t g : ℝ}
    {ψ : ℝ → ℝ} (hlam : 0 < lam) (hp0 : 0 < p) (hp1 : p < 1)
    (hψ0 : ContDiffAt ℝ 1 ψ 0) (hψt : ContDiffAt ℝ 1 ψ (|t| ^ p))
    (hψ'_pos : 0 < deriv ψ 0) :
    (-g) • ContinuousLinearMap.id ℝ ℝ ∈
        limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam p ψ s : EReal)) t ↔
      t = 0 ∨ (t ≠ 0 ∧ g = -(lam * deriv ψ (|t| ^ p) * p * |t| ^ (p - 1) * Real.sign t)) := by
  by_cases ht : t = 0
  · subst ht; simp only [iff_true, ne_eq, not_true_eq_false, false_and, or_false]
    rw [limitingSubdiff_concavePowerPenalty_zero_of_lt_one_of_contDiffAt hlam hp0 hp1 hψ0 hψ'_pos]
    trivial
  · rw [limitingSubdiff_concavePowerPenalty_of_ne_zero_of_contDiffAt ht hψt,
      neg_smul_mem_singleton_iff]
    exact ⟨fun h ↦ Or.inr ⟨ht, h⟩, fun h ↦ h.elim (False.elim ∘ ht) (·.2)⟩

/-- `ContDiffAt` variant of `neg_mem_limitingSubdiff_concavePowerPenalty_one_iff`. -/
theorem neg_mem_limitingSubdiff_concavePowerPenalty_one_iff_of_contDiffAt {lam t g : ℝ}
    {ψ : ℝ → ℝ} (hlam : 0 ≤ lam) (hψ0 : ContDiffAt ℝ 1 ψ 0) (hψt : ContDiffAt ℝ 1 ψ |t|)
    (hψ'_nonneg : 0 ≤ deriv ψ 0) :
    (-g) • ContinuousLinearMap.id ℝ ℝ ∈
        limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty lam 1 ψ s : EReal)) t ↔
      (t = 0 ∧ |g| ≤ lam * deriv ψ 0) ∨
        (t ≠ 0 ∧ g = -(lam * deriv ψ |t| * Real.sign t)) := by
  by_cases ht : t = 0
  · subst ht
    rw [mem_limitingSubdiff_concavePowerPenalty_one_zero_iff_of_contDiffAt hψ0,
      neg_smul_mem_kink_zero_iff (mul_nonneg hlam hψ'_nonneg)]
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
  · have hψt' : ContDiffAt ℝ 1 ψ (|t| ^ (1 : ℝ)) := by rwa [Real.rpow_one]
    rw [limitingSubdiff_concavePowerPenalty_of_ne_zero_of_contDiffAt ht hψt',
      neg_smul_mem_singleton_iff]
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
    exact ⟨fun h ↦ Or.inr ⟨ht, h⟩, fun h ↦ h.elim (fun h0 ↦ False.elim (ht h0.1)) (·.2)⟩

/-- **Hypothesis sharpness (`lam = 0`)**: the positivity condition `0 < lam` in
`limitingSubdiff_concavePowerPenalty_zero_of_lt_one` cannot be weakened to `0 ≤ lam`: when
`lam = 0`, `(-1) • id` is not in the limiting subdifferential at `0` even for `p = 1 / 2` and
`ψ = id`. -/
theorem sharpness_neg_mem_limitingSubdiff_concavePowerPenalty_zero_lam :
    (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∉
      limitingSubdiff (fun s : ℝ ↦ (concavePowerPenalty 0 (1 / 2 : ℝ) id s : EReal)) 0 := by
  rw [limitingSubdiff_concavePowerPenalty_zero_left, Set.mem_singleton_iff]
  intro h
  have h1 := congrArg (· (1 : ℝ)) h
  simp at h1

private lemma frechetSubdiff_congr_of_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f₁ f₂ : E → EReal} {x₀ : E} (h : f₁ =ᶠ[𝓝 x₀] f₂) :
    frechetSubdiff f₁ x₀ = frechetSubdiff f₂ x₀ := by
  have hx₀ : f₁ x₀ = f₂ x₀ := h.self_of_nhds
  ext ξ
  constructor
  · rintro ⟨hb, ht, hlim⟩
    refine ⟨hx₀ ▸ hb, hx₀ ▸ ht, fun ε hε ↦ ?_⟩
    filter_upwards [h, hlim ε hε] with y hy hle
    rwa [← hx₀, ← hy]
  · rintro ⟨hb, ht, hlim⟩
    refine ⟨hx₀.symm ▸ hb, hx₀.symm ▸ ht, fun ε hε ↦ ?_⟩
    filter_upwards [h, hlim ε hε] with y hy hle
    rwa [hx₀, hy]

private lemma limitingSubdiff_congr_of_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f₁ f₂ : E → EReal} {x₀ : E} (h : f₁ =ᶠ[𝓝 x₀] f₂) :
    limitingSubdiff f₁ x₀ = limitingSubdiff f₂ x₀ := by
  obtain ⟨U, hU_sub, hU_open, hx₀_U⟩ := eventually_nhds_iff.1 h
  have hsub : ∀ {g₁ g₂ : E → EReal}, (∀ y ∈ U, g₁ y = g₂ y) →
      limitingSubdiff g₁ x₀ ⊆ limitingSubdiff g₂ x₀ := by
    intro g₁ g₂ hU ξ ⟨hb, ht, u, η, hmem, hu, hgu, hη⟩
    have hg0 : g₁ x₀ = g₂ x₀ := hU x₀ hx₀_U
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (hU_open.mem_nhds hx₀_U))
    have hgu' : Tendsto (fun k ↦ (g₁ (u (k + N))).toReal) atTop (𝓝 (g₂ x₀).toReal) := by
      rw [← hg0]
      exact hgu.comp (tendsto_add_atTop_nat N)
    refine ⟨hg0 ▸ hb, hg0 ▸ ht, fun k ↦ u (k + N), fun k ↦ η (k + N), fun k ↦ ?_,
      hu.comp (tendsto_add_atTop_nat N), ?_, hη.comp (tendsto_add_atTop_nat N)⟩
    · have hkU : u (k + N) ∈ U := hN (k + N) (Nat.le_add_left N k)
      have hev : g₁ =ᶠ[𝓝 (u (k + N))] g₂ :=
        eventually_nhds_iff.2 ⟨U, hU, hU_open, hkU⟩
      rw [← frechetSubdiff_congr_of_eventuallyEq hev]
      exact hmem (k + N)
    · refine hgu'.congr fun k ↦ ?_
      dsimp only
      rw [hU _ (hN (k + N) (Nat.le_add_left N k))]
  exact Set.Subset.antisymm (hsub hU_sub) (hsub fun y hy ↦ (hU_sub y hy).symm)

/-- On any nontrivial real inner product space `E`, choosing a unit vector `v : E` with `‖v‖ = 1`
and setting `G y = ‖y‖ ^ 2 / 2 - (3 / 2) * ⟪v, y⟫_ℝ`, the origin `0` is a stationary point
(`0 ∈ limitingSubdiff ... 0`) while `(2 : ℝ) • v` is strictly non-stationary
(`0 ∉ limitingSubdiff ... ((2 : ℝ) • v)`). -/
theorem exists_nontrivial_concavePowerPenalty_limitingSubdiff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ v : E, ‖v‖ = 1 ∧
      let G : E → ℝ := fun y ↦ ‖y‖ ^ 2 / 2 - (3 / 2 : ℝ) * ⟪v, y⟫_ℝ
      let pen : E → EReal :=
        fun y ↦ ((G y + concavePowerPenalty 1 (1 / 2 : ℝ) id ⟪v, y⟫_ℝ : ℝ) : EReal)
      (0 : StrongDual ℝ E) ∈ limitingSubdiff pen 0 ∧
        (0 : StrongDual ℝ E) ∉ limitingSubdiff pen ((2 : ℝ) • v) := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let v : E := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hw
  have hvv : ⟪v, v⟫_ℝ = 1 := by simp [hv]
  refine ⟨v, hv, ?_⟩
  intro G pen
  constructor
  · have hpen0 : pen 0 = (0 : EReal) := by
      simp [pen, G, Real.zero_rpow]
    have hmin : IsLocalMin pen 0 := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 4 / 9))
        fun y hy ↦ ?_
      rw [hpen0, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      have hynorm : ‖y‖ < 4 / 9 := by simpa [dist_zero_right] using hy
      let u : ℝ := |⟪v, y⟫_ℝ|
      have hu_nonneg : 0 ≤ u := abs_nonneg _
      have hu_le_norm : u ≤ ‖y‖ := by
        simpa [u, hv] using abs_real_inner_le_norm v y
      have hu_le : u ≤ 4 / 9 := hu_le_norm.trans hynorm.le
      have hlin_le : (3 / 2 : ℝ) * ⟪v, y⟫_ℝ ≤ (3 / 2 : ℝ) * u :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      have hsqrt_ge : (3 / 2 : ℝ) * u ≤ u ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le (by nlinarith)
      have hnorm_sq_nonneg : 0 ≤ ‖y‖ ^ 2 / 2 := by positivity
      have hpen_val : G y + concavePowerPenalty 1 (1 / 2 : ℝ) id ⟪v, y⟫_ℝ =
          ‖y‖ ^ 2 / 2 - (3 / 2 : ℝ) * ⟪v, y⟫_ℝ + u ^ (1 / 2 : ℝ) := by
        simp [G, u]
      linarith
    exact frechetSubdiff_subset_limitingSubdiff pen 0
      (zero_mem_frechetSubdiff_of_isLocalMin (by simp [hpen0]) (by simp [hpen0]) hmin)
  · let y₀ : E := (2 : ℝ) • v
    have hy₀_inner : ⟪v, y₀⟫_ℝ = 2 := by
      simp [y₀, inner_smul_right, hv]
    let f : E → ℝ := fun y ↦ G y + Real.sqrt ⟪v, y⟫_ℝ
    let f_ereal : E → EReal := fun y ↦ (f y : EReal)
    have hU_open : IsOpen {y : E | 0 < ⟪v, y⟫_ℝ} :=
      isOpen_lt continuous_const (innerSL ℝ v).continuous
    have hy₀_U : y₀ ∈ {y : E | 0 < ⟪v, y⟫_ℝ} := by
      change 0 < ⟪v, y₀⟫_ℝ
      linarith
    have hev : pen =ᶠ[𝓝 y₀] f_ereal := by
      refine Filter.eventually_of_mem (hU_open.mem_nhds hy₀_U) fun y (hy : 0 < ⟪v, y⟫_ℝ) ↦ ?_
      simp [pen, f_ereal, f, abs_of_pos hy, Real.sqrt_eq_rpow]
    have hG_c1 : ContDiffAt ℝ 1 G y₀ :=
      (((contDiff_id.norm_sq ℝ).div_const 2).sub
        (contDiff_const.mul (innerSL ℝ v).contDiff)).contDiffAt
    have hsqrt_c1 : ContDiffAt ℝ 1 (fun y : E ↦ Real.sqrt ⟪v, y⟫_ℝ) y₀ :=
      (Real.contDiffAt_sqrt (by rw [hy₀_inner]; norm_num)).comp y₀ (innerSL ℝ v).contDiff.contDiffAt
    have hf_c1 : ContDiffAt ℝ 1 f y₀ := hG_c1.add hsqrt_c1
    have hnorm_fd : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2 / 2) (innerSL ℝ y₀) y₀ := by
      have hcomp := (hasDerivAt_mul_const (2⁻¹ : ℝ)).hasFDerivAt.comp y₀
        (hasStrictFDerivAt_norm_sq y₀).hasFDerivAt
      refine (hcomp.congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp [div_eq_mul_inv])
      ext z
      simp [two_smul]
      ring
    have hlin_fd : HasFDerivAt (fun z : E ↦ (3 / 2 : ℝ) * ⟪v, z⟫_ℝ)
        ((3 / 2 : ℝ) • innerSL ℝ v) y₀ := ((3 / 2 : ℝ) • innerSL ℝ v).hasFDerivAt
    have hsqrt_fd : HasFDerivAt (fun z : E ↦ Real.sqrt ⟪v, z⟫_ℝ)
        ((1 / (2 * Real.sqrt 2)) • innerSL ℝ v) y₀ := by
      have hd := (Real.hasDerivAt_sqrt (by simp [hy₀_inner])).hasFDerivAt.comp y₀
        (innerSL ℝ v).hasFDerivAt
      refine hd.congr_fderiv ?_
      ext z
      simp [hy₀_inner, one_div, mul_comm]
    let c : ℝ := 1 / 2 + 1 / (2 * Real.sqrt 2)
    have hf_fd : HasFDerivAt f (innerSL ℝ (c • v)) y₀ := by
      refine ((hnorm_fd.sub hlin_fd).add hsqrt_fd).congr_fderiv ?_
      ext z
      simp only [add_apply, sub_apply, smul_apply, innerSL_apply_apply, y₀, inner_smul_left,
        RCLike.conj_to_real, smul_eq_mul, c]
      ring
    rw [limitingSubdiff_congr_of_eventuallyEq hev,
      limitingSubdiff_coe_eq_singleton_of_contDiffAt hf_c1,
      hf_fd.fderiv, Set.mem_singleton_iff]
    intro h0
    have h0v := congrArg (· v) h0
    simp only [zero_apply, innerSL_apply_apply, inner_smul_left,
      RCLike.conj_to_real, hvv, mul_one] at h0v
    have hc_pos : 0 < c := by positivity
    linarith

/-- **`[Nontrivial]` arbitrary finite-index separable Euclidean witnesses**: on `EuclideanSpace ℝ ι`
for any finite index type `ι` with a distinguished coordinate `i₁ : ι`, with `p = 1 / 2`, `lam = 1`,
`ψ = id`, and `G y = ‖y‖ ^ 2 / 2 - (3 / 2) * y.ofLp i₁`, the points `EuclideanSpace.single i₁ 1`
and `EuclideanSpace.single i₁ 2` exhibit both a stationary point (`0 ∈ limitingSubdiff ...`) and a
strictly non-stationary point (`0 ∉ limitingSubdiff ...`) under the separable stationarity rule. -/
theorem exists_nontrivial_separable_concavePowerPenalty_limitingSubdiff {ι : Type*}
    [Fintype ι] [DecidableEq ι] (i₁ : ι) :
    let G : EuclideanSpace ℝ ι → ℝ := fun y ↦ ‖y‖ ^ 2 / 2 - (3 / 2 : ℝ) * y.ofLp i₁
    let pen : EuclideanSpace ℝ ι → EReal :=
      fun y ↦ ((G y + ∑ i : ι, concavePowerPenalty 1 (1 / 2 : ℝ) id (y.ofLp i) : ℝ) : EReal)
    (0 : StrongDual ℝ (EuclideanSpace ℝ ι)) ∈
        limitingSubdiff pen (EuclideanSpace.single i₁ (1 : ℝ)) ∧
      (0 : StrongDual ℝ (EuclideanSpace ℝ ι)) ∉
        limitingSubdiff pen (EuclideanSpace.single i₁ (2 : ℝ)) := by
  intro G pen
  have hG_diff : ∀ y : EuclideanSpace ℝ ι,
      HasGradientAt G (y - (3 / 2 : ℝ) • EuclideanSpace.single i₁ (1 : ℝ)) y := by
    intro y
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2 / 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) y) y := by
      have hcomp := (hasDerivAt_mul_const (2⁻¹ : ℝ)).hasFDerivAt.comp y
        (hasStrictFDerivAt_norm_sq y).hasFDerivAt
      refine (hcomp.congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp [div_eq_mul_inv])
      ext v
      simp [two_smul]
      ring
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ (3 / 2 : ℝ) * z.ofLp i₁)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
          ((3 / 2 : ℝ) • EuclideanSpace.single i₁ (1 : ℝ))) y :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        ((3 / 2 : ℝ) • EuclideanSpace.single i₁ (1 : ℝ))).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, PiLp.ofLp_single,
            Pi.single_apply, mul_comm])
    exact hnorm.sub hproj
  have hG_c1 : ∀ y : EuclideanSpace ℝ ι, ContDiffAt ℝ 1 G y := fun y ↦
    (((contDiff_id.norm_sq ℝ).div_const 2).sub
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i₁).contDiff)).contDiffAt
  have hpen_cont : ∀ i : ι, Continuous (concavePowerPenalty 1 (1 / 2 : ℝ) id) := fun _ ↦
    continuous_concavePowerPenalty (by norm_num) continuousOn_id
  constructor
  · rw [zero_mem_limitingSubdiff_add_sum_euclidean_iff (hG_c1 _) hpen_cont]
    have hgrad : ∇ G (EuclideanSpace.single i₁ (1 : ℝ)) =
        (-1 / 2 : ℝ) • EuclideanSpace.single i₁ (1 : ℝ) := by
      rw [(hG_diff _).gradient]
      ext i
      rcases eq_or_ne i i₁ with hi | hi
      · rw [hi]
        simp
        norm_num
      · simp [hi]
    intro i
    rw [hgrad]
    rcases eq_or_ne i i₁ with hi | hi
    · rw [hi]
      have hcoord : (EuclideanSpace.single i₁ (1 : ℝ)).ofLp i₁ = 1 := by simp
      have hgcoord : (((-1 / 2 : ℝ) • EuclideanSpace.single i₁ (1 : ℝ)).ofLp i₁) = -1 / 2 := by
        simp
      rw [hcoord, hgcoord]
      rw [neg_mem_limitingSubdiff_concavePowerPenalty_iff_of_lt_one_of_contDiffAt
        (ψ := id) zero_lt_one (by norm_num) (by norm_num) contDiffAt_id contDiffAt_id (by simp)]
      exact Or.inr ⟨one_ne_zero, by simp; norm_num⟩
    · have hcoord : (EuclideanSpace.single i₁ (1 : ℝ)).ofLp i = 0 := by simp [hi]
      have hgcoord : (((-1 / 2 : ℝ) • EuclideanSpace.single i₁ (1 : ℝ)).ofLp i) = 0 := by simp [hi]
      rw [hcoord, hgcoord]
      rw [neg_mem_limitingSubdiff_concavePowerPenalty_iff_of_lt_one_of_contDiffAt
        (ψ := id) zero_lt_one (by norm_num) (by norm_num) contDiffAt_id contDiffAt_id (by simp)]
      exact Or.inl rfl
  · rw [zero_mem_limitingSubdiff_add_sum_euclidean_iff (hG_c1 _) hpen_cont]
    have hgrad : ∇ G (EuclideanSpace.single i₁ (2 : ℝ)) =
        (1 / 2 : ℝ) • EuclideanSpace.single i₁ (1 : ℝ) := by
      rw [(hG_diff _).gradient]
      ext i
      rcases eq_or_ne i i₁ with hi | hi
      · rw [hi]
        simp
        norm_num
      · simp [hi]
    intro h
    have hi₁ := h i₁
    rw [hgrad] at hi₁
    have hcoord : (EuclideanSpace.single i₁ (2 : ℝ)).ofLp i₁ = 2 := by simp
    have hgcoord : (((1 / 2 : ℝ) • EuclideanSpace.single i₁ (1 : ℝ)).ofLp i₁) = 1 / 2 := by simp
    rw [hcoord, hgcoord] at hi₁
    rw [neg_mem_limitingSubdiff_concavePowerPenalty_iff_of_lt_one_of_contDiffAt
      (ψ := id) zero_lt_one (by norm_num)
        (by norm_num) contDiffAt_id contDiffAt_id (by simp)] at hi₁
    rcases hi₁ with hzero | ⟨_, heq⟩
    · norm_num at hzero
    · have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) := Real.rpow_pos_of_pos (by norm_num) _
      have hder : deriv id (|(2 : ℝ)| ^ (1 / 2 : ℝ)) = 1 := by simp
      rw [hder, abs_of_pos (by norm_num), Real.sign_of_pos (by norm_num)] at heq
      linarith

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- **`[Nontrivial]` positive and negative Euclidean witnesses**: on `EuclideanSpace ℝ (Fin 2)`
with `p = 1 / 2`, `lam = 1`, `ψ = id`, and `G x = ‖x‖ ^ 2 / 2 - (3 / 2) * x.ofLp 1`, the points
`(0, 1)` and `(0, 2)` exhibit both a stationary point (`0 ∈ limitingSubdiff ...`) and a strictly
non-stationary point (`0 ∉ limitingSubdiff ...`) under the separable stationarity rule. -/
theorem exists_nontrivial_euclidean_concavePowerPenalty_limitingSubdiff :
    let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2 - (3 / 2 : ℝ) * y.ofLp 1
    let pen : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun y ↦ ((G y + ∑ i : Fin 2, concavePowerPenalty 1 (1 / 2 : ℝ) id (y.ofLp i) : ℝ) : EReal)
    (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) ∈
        limitingSubdiff pen (WithLp.toLp 2 ![0, 1]) ∧
      (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) ∉
        limitingSubdiff pen (WithLp.toLp 2 ![0, 2]) := by
  have h1 : WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ) = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  have h2 : WithLp.toLp 2 (![0, 2] : Fin 2 → ℝ) = EuclideanSpace.single (1 : Fin 2) (2 : ℝ) := by
    ext i
    fin_cases i <;> simp
  simpa only [h1, h2] using
    exists_nontrivial_separable_concavePowerPenalty_limitingSubdiff (1 : Fin 2)

end ScaledStationarity

end VariationalAnalysis
end
