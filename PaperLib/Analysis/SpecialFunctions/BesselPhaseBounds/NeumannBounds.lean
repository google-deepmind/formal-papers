/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselPhaseBounds.DirichletBounds
public import PaperLib.Analysis.SpecialFunctions.BesselPhaseBounds.Neumann

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Uniform Neumann Phase Upper Bounds, Olver Comparison Zeros, and Stationary-Point Counting

This module establishes uniform non-asymptotic Neumann phase upper bounds, asymptotic sharpness,
McMahon-type strict upper bounds for `j_{ν, m}` (`ν > 1 / 2`), Olver's Neumann phase-inversion
comparison sequence `Real.olverNeumannZero`, and stationary-point counting lower bounds across all
real orders `ν ≥ 0`:

1. **Positive-order Neumann phase upper bound and sharpness**
   (`Real.realBesselPhase_besselJDerivPosZero_lt`,
   `Real.realBesselPhase_besselJDerivPosZero_pred_lt`,
   `Real.tendsto_realBesselPhase_besselJDerivPosZero_sub`):
   for every `ν > 0` and `k : ℕ`,
   `Real.realBesselPhase ν (Real.besselJDerivPosZero ν k) < ((k : ℝ) + 1 / 4) * π`, with
   `((k : ℝ) + 1 / 4) * π - realBesselPhase ν (besselJDerivPosZero ν k) → 0` as `k → ∞`.
2. **Strict Sturm spacing and order-`0` Neumann phase bound**
   (`Real.pi_lt_besselJOrderZero_succ_sub`, `Real.tendsto_besselJOrderZero_sub_linear`,
   `Real.besselJOrderZero_lt_add_half_sub_quarter_mul_pi`,
   `Real.realBesselPhase_zero_besselJDerivPosZero_lt`,
   `Real.tendsto_realBesselPhase_zero_besselJDerivPosZero_sub`):
   for `ν > 1 / 2` and `m ≥ 1`, `j_{ν, m + 1} - j_{ν, m} > π` and
   `j_{ν, m} < (m + ν / 2 - 1 / 4) * π`; specializing to `ν = 1` via `J_0' = -J_1` yields
   `realBesselPhase 0 (besselJDerivPosZero 0 k) < ((k : ℝ) + 5 / 4) * π` with asymptotic error
   tending to `0`.
3. **Olver Neumann comparison sequence** (`Real.olverNeumannZero`):
   equal to the unique `x ≥ ν` with `realBesselPhase ν x = ((k : ℝ) + 1 / 4) * π` for `ν > 0`,
   `((k : ℝ) + 5 / 4) * π` for `ν = 0`, and `0` for `ν < 0`, satisfying the uniform upper bound
   `besselJDerivPosZero ν k < olverNeumannZero ν k` (`ν ≥ 0`), asymptotic convergence
   `olverNeumannZero ν k - besselJDerivPosZero ν k → 0`, and exact floor counting formulas.
4. **Stationary-point counting lower bounds and spherical `ν = 1 / 2` witnesses**.

## Main declarations

* `Real.realBesselPhase_besselJDerivPosZero_lt`,
  `Real.realBesselPhase_besselJDerivPosZero_pred_lt`,
  `Real.tendsto_realBesselPhase_besselJDerivPosZero_sub`.
* `Real.pi_lt_besselJOrderZero_succ_sub`, `Real.tendsto_besselJOrderZero_sub_linear`,
  `Real.besselJOrderZero_lt_add_half_sub_quarter_mul_pi`,
  `Real.besselJDerivPosZero_zero_lt`, `Real.realBesselPhase_zero_besselJDerivPosZero_lt`,
  `Real.tendsto_realBesselPhase_zero_besselJDerivPosZero_sub`.
* `Real.olverNeumannZero`, `Real.olverNeumannZero_def`, `Real.olverNeumannZero_of_lt_zero`,
  `Real.olverNeumannZero_zero_left`, `Real.le_olverNeumannZero`, `Real.lt_olverNeumannZero`,
  `Real.olverNeumannZero_pos`, `Real.realBesselPhase_olverNeumannZero`,
  `Real.realBesselPhase_zero_olverNeumannZero`, `Real.olverNeumannZero_eq_iff`,
  `Real.strictMono_olverNeumannZero`, `Real.besselJDerivPosZero_lt_olverNeumannZero`,
  `Real.tendsto_olverNeumannZero_atTop`,
  `Real.tendsto_olverNeumannZero_sub_besselJDerivPosZero`,
  `Real.ncard_olverNeumannZero_eq_floor`, `Real.ncard_olverNeumannZero_zero_eq_floor`.
* `Real.le_ncard_besselJDerivPosZero`, `Real.le_ncard_besselJDerivPosZero_zero`,
  `Real.le_ncard_besselJDerivPosZero_of_nonneg`,
  `Real.realBesselPhase_one_half_besselJDerivPosZero_zero_lt`,
  `Real.not_exists_lt_quarter_forall_ge_realBesselPhase_deriv`.

## References

* Nikolay Filonov, Michael Levitin, Iosif Polterovich, David A. Sher, *P\'olya's conjecture for
  Euclidean balls*, arXiv:2203.07696 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Nat Topology Real ContDiff

namespace Real

/-! ### Positive-order Neumann phase upper bound and asymptotic sharpness -/

/-- **Uniform Liouville–Olver Prüfer phase upper bound for positive-order Bessel derivative zeros**:
for every real order `ν > 0` and index `k : ℕ`,
`Real.realBesselPhase ν (Real.besselJDerivPosZero ν k) < ((k : ℝ) + 1 / 4) * π`. -/
theorem realBesselPhase_besselJDerivPosZero_lt {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    realBesselPhase ν (besselJDerivPosZero ν k) < ((k : ℝ) + 1 / 4) * π := by
  set a_k := besselJDerivPosZero ν k
  have ha_ge : besselJDerivPosZero ν 0 ≤ a_k :=
    (strictMono_besselJDerivPosZero hν.le).monotone (Nat.zero_le k)
  have hanti := strictAntiOn_neuPruferEta_sub_realBesselPhase hν
  have hge_lim : -π / 4 ≤ neuPruferEta ν (a_k + 1) - realBesselPhase ν (a_k + 1) :=
    le_of_tendsto (tendsto_neuPruferEta_sub_realBesselPhase hν) (by
      filter_upwards [eventually_ge_atTop (a_k + 1)] with x hx
      exact hanti.antitoneOn (ha_ge.trans (by linarith)) (ha_ge.trans (by linarith)) hx)
  have hgt : -π / 4 < neuPruferEta ν a_k - realBesselPhase ν a_k :=
    lt_of_le_of_lt hge_lim (hanti ha_ge (ha_ge.trans (by linarith)) (by linarith))
  rw [neuPruferEta_besselJDerivPosZero hν k] at hgt
  linarith

/-- One-indexed corollary: for every `ν > 0` and `1 ≤ m`,
`Real.realBesselPhase ν (Real.besselJDerivPosZero ν (m - 1)) < ((m : ℝ) - 3 / 4) * π`. -/
theorem realBesselPhase_besselJDerivPosZero_pred_lt {ν : ℝ} (hν : 0 < ν) {m : ℕ} (hm : 1 ≤ m) :
    realBesselPhase ν (besselJDerivPosZero ν (m - 1)) < ((m : ℝ) - 3 / 4) * π := by
  have h := realBesselPhase_besselJDerivPosZero_lt hν (m - 1)
  rw [Nat.cast_sub hm, Nat.cast_one] at h
  linarith

/-- **Asymptotic sharpness of the positive-order Neumann phase upper bound**: for every `ν > 0`,
`(((k : ℝ) + 1 / 4) * π - realBesselPhase ν (besselJDerivPosZero ν k)) → 0` as `k → ∞`. -/
theorem tendsto_realBesselPhase_besselJDerivPosZero_sub {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1 / 4) * π - realBesselPhase ν (besselJDerivPosZero ν k))
      atTop (𝓝 0) := by
  have hcomp : Tendsto (fun k : ℕ ↦ neuPruferEta ν (besselJDerivPosZero ν k) -
      realBesselPhase ν (besselJDerivPosZero ν k)) atTop (𝓝 (-π / 4)) :=
    ((tendsto_neuPruferEta_sub_realBesselPhase hν).comp
      (tendsto_besselJDerivPosZero_atTop hν.le)).congr fun _ ↦ rfl
  have hadd : Tendsto (fun k : ℕ ↦ (neuPruferEta ν (besselJDerivPosZero ν k) -
      realBesselPhase ν (besselJDerivPosZero ν k)) + π / 4) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -π / 4 + π / 4 by ring]
    exact hcomp.add_const (π / 4)
  refine hadd.congr' ?_
  filter_upwards with k
  rw [neuPruferEta_besselJDerivPosZero hν k]
  ring

/-! ### Strict Sturm spacing for `ν > 1 / 2` and order-`0` Neumann phase bound -/

private lemma hasDerivAt_deriv_besselJ_nb (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (besselJ ν)) (deriv (deriv (besselJ ν)) r) r := by
  have hev : deriv (besselJ ν) =ᶠ[𝓝 r] fun y ↦ (besselJ (ν - 1) y - besselJ (ν + 1) y) / 2 := by
    filter_upwards [eventually_gt_nhds hr] with y hy using deriv_besselJ_eq_sub_div ν hy
  exact ((((hasDerivAt_besselJ_div (ν - 1) hr).sub
    (hasDerivAt_besselJ_div (ν + 1) hr)).div_const 2).congr_of_eventuallyEq hev
    ).differentiableAt.hasDerivAt

/-- **Strict Sturm zero-spacing above order `1 / 2`**: for every real order `ν > 1 / 2` and
positive index `j ≥ 1`, consecutive zeros of `J_ν` satisfy
`π < besselJOrderZero ν (j + 1) - besselJOrderZero ν j`. -/
theorem pi_lt_besselJOrderZero_succ_sub {ν : ℝ} (hν : 1 / 2 < ν) {j : ℕ} (hj : 1 ≤ j) :
    π < besselJOrderZero ν (j + 1) - besselJOrderZero ν j := by
  set a := besselJOrderZero ν j
  set b := besselJOrderZero ν (j + 1)
  have hν_m1 : -1 < ν := by linarith
  have ha_pos : 0 < a := besselJOrderZero_pos hν_m1 hj
  have hab : a < b := strictMono_besselJOrderZero hν_m1 (Nat.lt_succ_self j)
  have hge_pi : π ≤ b - a := pi_le_besselJOrderZero_succ_sub hν.le hj
  refine lt_of_le_of_ne hge_pi fun heq ↦ ?_
  have hb_eq : b = a + π := by linarith
  have hno_zero : ∀ r ∈ Ioo a b, besselJ ν r ≠ 0 := fun r hr hJr ↦ by
    have hle : b ≤ r := by
      dsimp only [b]; rw [besselJOrderZero_succ]
      exact csInf_le ⟨a, fun _ hy ↦ hy.1.le⟩ ⟨hr.1, hJr⟩
    linarith [hr.2]
  set mid := (a + b) / 2
  have hmid_mem : mid ∈ Ioo a b := ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
  let σ : ℝ := if 0 < besselJ ν mid then 1 else -1
  have hσ_ne : σ ≠ 0 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_mid : 0 < σ * besselJ ν mid := by
    dsimp only [σ]; split_ifs with hp
    · linarith
    · have hneg : besselJ ν mid < 0 := lt_of_le_of_ne (not_lt.mp hp) (hno_zero mid hmid_mem)
      linarith
  have hσJ_pos : ∀ r ∈ Ioo a b, 0 < σ * besselJ ν r := fun r hr ↦ by
    by_contra! hle
    have hcont : ContinuousOn (fun x : ℝ ↦ σ * besselJ ν x) (Ioo a b) :=
      continuousOn_const.mul ((contDiffOn_besselJ ν).continuousOn.mono fun x hx ↦
        ha_pos.trans hx.1)
    obtain ⟨c, hc, hfc⟩ := isPreconnected_Ioo.intermediate_value hr hmid_mem hcont ⟨hle, hσ_mid.le⟩
    exact hno_zero c hc ((mul_eq_zero.mp hfc).resolve_left hσ_ne)
  let u : ℝ → ℝ := fun r ↦ √r * besselJ ν r
  let du : ℝ → ℝ := fun r ↦ (2 * √r)⁻¹ * besselJ ν r + √r * deriv (besselJ ν) r
  let W : ℝ → ℝ := fun r ↦ σ * (du r * sin (r - a) - u r * cos (r - a))
  have hW_deriv : ∀ r > 0, HasDerivAt W
      (((4 * ν ^ 2 - 1) / (4 * r ^ 2)) * √r * (σ * besselJ ν r) * sin (r - a)) r := fun r hr ↦ by
    have hs_ne : √r ≠ 0 := (sqrt_pos.mpr hr).ne'
    have hJd : HasDerivAt (besselJ ν) (deriv (besselJ ν) r) r :=
      (hasDerivAt_besselJ ν hr).differentiableAt.hasDerivAt
    have hdJd := hasDerivAt_deriv_besselJ_nb ν hr
    have hu_d : HasDerivAt u (du r) r := by
      refine ((hasDerivAt_sqrt hr.ne').fun_mul hJd).congr_deriv ?_
      dsimp only [du]; rw [one_div]
    have hinv_d : HasDerivAt (fun y : ℝ ↦ (2 * √y)⁻¹) (-(1 / (4 * r * √r))) r := by
      refine (((hasDerivAt_sqrt hr.ne').const_mul 2).inv (by positivity)).congr_deriv ?_
      field_simp [hr.ne', hs_ne]; rw [sq_sqrt hr.le]; ring
    have hdu_d : HasDerivAt du (((4 * ν ^ 2 - 1) / (4 * r ^ 2) - 1) * u r) r := by
      refine ((hinv_d.fun_mul hJd).fun_add ((hasDerivAt_sqrt hr.ne').fun_mul hdJd)).congr_deriv ?_
      dsimp only [u]
      have ho := sq_mul_deriv_deriv_besselJ_add ν hr
      field_simp [hr.ne', hs_ne]; rw [sq_sqrt hr.le]
      nlinarith [ho]
    have hsh : HasDerivAt (fun y : ℝ ↦ y - a) 1 r := (hasDerivAt_id' r).sub_const a
    have hsc : HasDerivAt (fun y : ℝ ↦ sin (y - a)) (cos (r - a)) r :=
      (hsh.sin).congr_deriv (mul_one _)
    have hcc : HasDerivAt (fun y : ℝ ↦ cos (y - a)) (-sin (r - a)) r :=
      (hsh.cos).congr_deriv (mul_one _)
    refine (((hdu_d.fun_mul hsc).fun_sub (hu_d.fun_mul hcc)).const_mul σ).congr_deriv ?_
    dsimp only [u]; ring
  have hstrict : StrictMonoOn W (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun r hr ↦ (hW_deriv r (ha_pos.trans_le hr.1)).continuousAt.continuousWithinAt)
      fun r hr ↦ ?_
    rw [interior_Icc] at hr
    have hr0 : 0 < r := ha_pos.trans hr.1
    rw [(hW_deriv r hr0).deriv]
    have hcoef : 0 < (4 * ν ^ 2 - 1) / (4 * r ^ 2) := div_pos (by nlinarith) (by positivity)
    have hsin : 0 < sin (r - a) :=
      sin_pos_of_pos_of_lt_pi (sub_pos.mpr hr.1) (by linarith [hb_eq, hr.2])
    exact mul_pos (mul_pos (mul_pos hcoef (sqrt_pos.mpr hr0)) (hσJ_pos r hr)) hsin
  have hWa : W a = 0 := by
    dsimp only [W, u]; rw [sub_self, sin_zero, besselJ_besselJOrderZero hν_m1 hj]; ring
  have hWb : W b = 0 := by
    dsimp only [W, u]
    rw [besselJ_besselJOrderZero hν_m1 (by omega), hb_eq, add_sub_cancel_left, sin_pi]; ring
  have hlt := hstrict (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  linarith

/-- McMahon leading linear asymptotics for positive Bessel zeros (`ν ≥ 0`):
`besselJOrderZero ν k - ((k : ℝ) + ν / 2 - 1 / 4) * π → 0` as `k → ∞`. -/
theorem tendsto_besselJOrderZero_sub_linear {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (fun k : ℕ ↦ besselJOrderZero ν k - ((k : ℝ) + ν / 2 - 1 / 4) * π) atTop (𝓝 0) := by
  have h1 := tendsto_realBesselPhase_besselJOrderZero_sub hν
  have h2 := (tendsto_realBesselPhase_sub_linear hν).comp
    (tendsto_besselJOrderZero_atTop (by linarith))
  refine (by simpa using h1.sub h2 : Tendsto (fun k : ℕ ↦
    (realBesselPhase ν (besselJOrderZero ν k) - ((k : ℝ) - 1 / 4) * π) -
      (realBesselPhase ν (besselJOrderZero ν k) -
        (besselJOrderZero ν k - ν * π / 2))) atTop (𝓝 0)).congr' ?_
  filter_upwards with k; ring

/-- **McMahon strict upper bound above order `1 / 2`**: for every real order `ν > 1 / 2` and
positive index `m ≥ 1`, `besselJOrderZero ν m < ((m : ℝ) + ν / 2 - 1 / 4) * π`. -/
theorem besselJOrderZero_lt_add_half_sub_quarter_mul_pi {ν : ℝ} (hν : 1 / 2 < ν)
    {m : ℕ} (hm : 1 ≤ m) :
    besselJOrderZero ν m < ((m : ℝ) + ν / 2 - 1 / 4) * π := by
  set ε := besselJOrderZero ν (m + 1) - besselJOrderZero ν m - π
  have hε : 0 < ε := sub_pos.mpr (pi_lt_besselJOrderZero_succ_sub hν hm)
  have hstep : ∀ K : ℕ,
      besselJOrderZero ν (m + 1) + (K : ℝ) * π ≤ besselJOrderZero ν (K + (m + 1)) := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      have hge := pi_le_besselJOrderZero_succ_sub hν.le (m := K + (m + 1)) (by omega)
      rw [show K + 1 + (m + 1) = K + (m + 1) + 1 by omega]
      push_cast; linarith
  by_contra! hge
  have hshift : Tendsto (fun K : ℕ ↦ besselJOrderZero ν (K + (m + 1)) -
      (((K + (m + 1) : ℕ) : ℝ) + ν / 2 - 1 / 4) * π) atTop (𝓝 0) :=
    ((tendsto_besselJOrderZero_sub_linear (by linarith)).comp
      (tendsto_add_atTop_nat (m + 1))).congr fun _ ↦ rfl
  have hle0 : ε ≤ 0 := ge_of_tendsto hshift (Eventually.of_forall fun K ↦ by
    have hk := hstep K
    dsimp only [ε]
    push_cast; linarith)
  linarith

/-- Strict upper bound `besselJDerivPosZero 0 k < ((k : ℝ) + 5 / 4) * π` at order `0`. -/
theorem besselJDerivPosZero_zero_lt (k : ℕ) :
    besselJDerivPosZero 0 k < ((k : ℝ) + 5 / 4) * π := by
  rw [besselJDerivPosZero_zero_order]
  have h := besselJOrderZero_lt_add_half_sub_quarter_mul_pi (by norm_num : (1 / 2 : ℝ) < 1)
    (Nat.succ_pos k)
  push_cast at h; linarith

/-- **Order-`0` Neumann phase upper bound**: for every `k : ℕ`,
`Real.realBesselPhase 0 (Real.besselJDerivPosZero 0 k) < ((k : ℝ) + 5 / 4) * π`. -/
theorem realBesselPhase_zero_besselJDerivPosZero_lt (k : ℕ) :
    realBesselPhase 0 (besselJDerivPosZero 0 k) < ((k : ℝ) + 5 / 4) * π := by
  rw [realBesselPhase_zero_of_nonneg (besselJDerivPosZero_pos le_rfl k).le]
  exact besselJDerivPosZero_zero_lt k

/-- **Asymptotic sharpness of the order-`0` Neumann phase upper bound**:
`(((k : ℝ) + 5 / 4) * π - realBesselPhase 0 (besselJDerivPosZero 0 k)) → 0` as `k → ∞`. -/
theorem tendsto_realBesselPhase_zero_besselJDerivPosZero_sub :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 5 / 4) * π - realBesselPhase 0 (besselJDerivPosZero 0 k))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦
      -(besselJOrderZero 1 (k + 1) - (((k + 1 : ℕ) : ℝ) + 1 / 2 - 1 / 4) * π)) atTop (𝓝 0) := by
    rw [← neg_zero]
    exact (((tendsto_besselJOrderZero_sub_linear zero_le_one).comp
      (tendsto_add_atTop_nat 1)).neg).congr fun _ ↦ rfl
  refine h1.congr' ?_
  filter_upwards with k
  rw [realBesselPhase_zero_of_nonneg (besselJDerivPosZero_pos le_rfl k).le,
    besselJDerivPosZero_zero_order]
  push_cast; ring

/-! ### Olver Neumann comparison sequence and exact floor counting -/

/-- Olver's Neumann phase-comparison sequence: for `ν > 0`, `Real.olverNeumannZero ν k` is the
unique `x ≥ ν` solving `Real.realBesselPhase ν x = ((k : ℝ) + 1 / 4) * π`; at `ν = 0` it equals
`((k : ℝ) + 5 / 4) * π`; and for `ν < 0` it equals `0`. -/
def olverNeumannZero (ν : ℝ) (k : ℕ) : ℝ :=
  if 0 < ν then sInf {x : ℝ | ν ≤ x ∧ ((k : ℝ) + 1 / 4) * π ≤ realBesselPhase ν x}
  else if ν = 0 then ((k : ℝ) + 5 / 4) * π
  else 0

/-- Unfolding formula for `Real.olverNeumannZero`. -/
lemma olverNeumannZero_def (ν : ℝ) (k : ℕ) :
    olverNeumannZero ν k =
      if 0 < ν then sInf {x : ℝ | ν ≤ x ∧ ((k : ℝ) + 1 / 4) * π ≤ realBesselPhase ν x}
      else if ν = 0 then ((k : ℝ) + 5 / 4) * π
      else 0 := rfl

/-- Vanishing `Real.olverNeumannZero ν k = 0` for negative orders `ν < 0`. -/
@[simp, grind =]
theorem olverNeumannZero_of_lt_zero {ν : ℝ} (hν : ν < 0) (k : ℕ) :
    olverNeumannZero ν k = 0 := by
  simp [olverNeumannZero_def, hν.not_gt, hν.ne]

/-- Closed form at order `0`: `Real.olverNeumannZero 0 k = ((k : ℝ) + 5 / 4) * π`. -/
@[simp, grind =]
theorem olverNeumannZero_zero_left (k : ℕ) :
    olverNeumannZero 0 k = ((k : ℝ) + 5 / 4) * π := by
  simp [olverNeumannZero_def]

private lemma target_neumann_phase_pos (k : ℕ) : 0 < ((k : ℝ) + 1 / 4) * π :=
  mul_pos (by positivity) pi_pos

/-- Turning-point lower bound `ν ≤ Real.olverNeumannZero ν k` for `ν ≥ 0`. -/
theorem le_olverNeumannZero {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) : ν ≤ olverNeumannZero ν k := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · rw [olverNeumannZero_zero_left]; positivity
  · simp only [olverNeumannZero_def, hν_pos, ↓reduceIte]
    exact (sInf_realBesselPhase_ge_spec hν (target_neumann_phase_pos k).le).1

/-- Exact phase evaluation
`Real.realBesselPhase ν (Real.olverNeumannZero ν k) = ((k : ℝ) + 1 / 4) * π` for `ν > 0`. -/
@[simp, grind =]
theorem realBesselPhase_olverNeumannZero {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    realBesselPhase ν (olverNeumannZero ν k) = ((k : ℝ) + 1 / 4) * π := by
  simp only [olverNeumannZero_def, hν, ↓reduceIte]
  exact (sInf_realBesselPhase_ge_spec hν.le (target_neumann_phase_pos k).le).2

/-- Exact phase evaluation at order `0`:
`Real.realBesselPhase 0 (Real.olverNeumannZero 0 k) = ((k : ℝ) + 5 / 4) * π`. -/
@[grind =]
theorem realBesselPhase_zero_olverNeumannZero (k : ℕ) :
    realBesselPhase 0 (olverNeumannZero 0 k) = ((k : ℝ) + 5 / 4) * π := by
  rw [olverNeumannZero_zero_left, realBesselPhase_zero_of_nonneg (by positivity)]

/-- Strict turning-point lower bound `ν < Real.olverNeumannZero ν k` for `ν ≥ 0`. -/
theorem lt_olverNeumannZero {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) : ν < olverNeumannZero ν k := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · rw [olverNeumannZero_zero_left]; positivity
  · refine lt_of_le_of_ne (le_olverNeumannZero hν k) fun heq ↦ ?_
    have hph := realBesselPhase_olverNeumannZero hν_pos k
    rw [← heq, realBesselPhase_self] at hph
    exact (target_neumann_phase_pos k).ne hph

/-- Strict positivity `0 < Real.olverNeumannZero ν k` for `ν ≥ 0`. -/
theorem olverNeumannZero_pos {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) : 0 < olverNeumannZero ν k :=
  hν.trans_lt (lt_olverNeumannZero hν k)

/-- Unique characterization of `Real.olverNeumannZero ν k` (`ν > 0`) as the unique `x ≥ ν`
solving `Real.realBesselPhase ν x = ((k : ℝ) + 1 / 4) * π`. -/
theorem olverNeumannZero_eq_iff {ν : ℝ} (hν : 0 < ν) (k : ℕ) {x : ℝ} :
    olverNeumannZero ν k = x ↔ ν ≤ x ∧ realBesselPhase ν x = ((k : ℝ) + 1 / 4) * π := by
  refine ⟨fun h ↦ h ▸ ⟨le_olverNeumannZero hν.le k, realBesselPhase_olverNeumannZero hν k⟩,
    fun ⟨hx, hph⟩ ↦ (strictMonoOn_realBesselPhase hν.le).injOn (le_olverNeumannZero hν.le k) hx ?_⟩
  rw [realBesselPhase_olverNeumannZero hν k, hph]

/-- Strict monotonicity of `k ↦ Real.olverNeumannZero ν k` on `ℕ` for every `ν ≥ 0`. -/
theorem strictMono_olverNeumannZero {ν : ℝ} (hν : 0 ≤ ν) :
    StrictMono (olverNeumannZero ν) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases hν.eq_or_lt with rfl | hν_pos
  · rw [olverNeumannZero_zero_left, olverNeumannZero_zero_left]
    push_cast; nlinarith [pi_pos]
  · have hlt_ph : realBesselPhase ν (olverNeumannZero ν k) <
        realBesselPhase ν (olverNeumannZero ν (k + 1)) := by
      rw [realBesselPhase_olverNeumannZero hν_pos k,
        realBesselPhase_olverNeumannZero hν_pos (k + 1)]
      push_cast; nlinarith [pi_pos]
    by_contra! hle
    exact hlt_ph.not_ge (monotone_realBesselPhase ν hle)

/-- **Uniform strict Olver comparison upper bound**: for every real order `ν ≥ 0` and `k : ℕ`,
`Real.besselJDerivPosZero ν k < Real.olverNeumannZero ν k`. -/
theorem besselJDerivPosZero_lt_olverNeumannZero {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    besselJDerivPosZero ν k < olverNeumannZero ν k := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · rw [olverNeumannZero_zero_left]
    exact besselJDerivPosZero_zero_lt k
  · have hph : realBesselPhase ν (besselJDerivPosZero ν k) <
        realBesselPhase ν (olverNeumannZero ν k) := by
      rw [realBesselPhase_olverNeumannZero hν_pos k]
      exact realBesselPhase_besselJDerivPosZero_lt hν_pos k
    by_contra! hle
    exact hph.not_ge (monotone_realBesselPhase ν hle)

/-- Divergence `lim_{k → ∞} olverNeumannZero ν k = ∞` for every `ν ≥ 0`. -/
theorem tendsto_olverNeumannZero_atTop {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (olverNeumannZero ν) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ (besselJDerivPosZero_lt_olverNeumannZero hν k).le)
    (tendsto_besselJDerivPosZero_atTop hν)

/-- Asymptotic convergence `olverNeumannZero ν k - besselJDerivPosZero ν k → 0` as `k → ∞`
for every real order `ν ≥ 0`. -/
theorem tendsto_olverNeumannZero_sub_besselJDerivPosZero {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (fun k : ℕ ↦ olverNeumannZero ν k - besselJDerivPosZero ν k) atTop (𝓝 0) := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · refine tendsto_realBesselPhase_zero_besselJDerivPosZero_sub.congr' ?_
    filter_upwards with k
    rw [olverNeumannZero_zero_left,
      realBesselPhase_zero_of_nonneg (besselJDerivPosZero_pos le_rfl k).le]
  · have hph_diff := tendsto_realBesselPhase_besselJDerivPosZero_sub hν_pos
    have hlin_d := (tendsto_realBesselPhase_sub_linear hν).comp
      (tendsto_besselJDerivPosZero_atTop hν)
    have hlin_o := (tendsto_realBesselPhase_sub_linear hν).comp (tendsto_olverNeumannZero_atTop hν)
    have hcomb : Tendsto (fun k : ℕ ↦
        (((k : ℝ) + 1 / 4) * π - realBesselPhase ν (besselJDerivPosZero ν k)) +
          (realBesselPhase ν (besselJDerivPosZero ν k) -
            (besselJDerivPosZero ν k - ν * π / 2)) -
          (realBesselPhase ν (olverNeumannZero ν k) - (olverNeumannZero ν k - ν * π / 2)))
        atTop (𝓝 0) := by
      simpa using (hph_diff.add hlin_d).sub hlin_o
    refine hcomb.congr' ?_
    filter_upwards with k
    rw [realBesselPhase_olverNeumannZero hν_pos k]
    ring

/-- **Exact floor counting identity for Olver Neumann comparison zeros (`ν > 0`)**:
for every positive real order `ν > 0` and radius `x`,
`{k : ℕ | olverNeumannZero ν k ≤ x}.ncard = ⌊realBesselPhase ν x / π + 3 / 4⌋₊`. -/
theorem ncard_olverNeumannZero_eq_floor {ν x : ℝ} (hν : 0 < ν) :
    {k : ℕ | olverNeumannZero ν k ≤ x}.ncard =
      Nat.floor (realBesselPhase ν x / π + 3 / 4) := by
  set M := Nat.floor (realBesselPhase ν x / π + 3 / 4)
  have hset : {k : ℕ | olverNeumannZero ν k ≤ x} = ↑(Finset.range M) := by
    ext k
    simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_range]
    refine ⟨fun hkx ↦ ?_, fun hkM ↦ ?_⟩
    · have hph_le : ((k : ℝ) + 1 / 4) * π ≤ realBesselPhase ν x := by
        rw [← realBesselPhase_olverNeumannZero hν k]
        exact monotone_realBesselPhase ν hkx
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ realBesselPhase ν x / π + 3 / 4 := by
        push_cast; linarith [(le_div_iff₀ pi_pos).mpr hph_le]
      exact Nat.lt_of_succ_le (Nat.le_floor hk1_le)
    · have hnn : 0 ≤ realBesselPhase ν x / π + 3 / 4 := by
        have h := realBesselPhase_nonneg ν x; positivity
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ realBesselPhase ν x / π + 3 / 4 :=
        (Nat.le_floor_iff hnn).mp hkM
      have hph_le : realBesselPhase ν (olverNeumannZero ν k) ≤ realBesselPhase ν x := by
        rw [realBesselPhase_olverNeumannZero hν k]
        push_cast at hk1_le
        exact (le_div_iff₀ pi_pos).mp (by linarith)
      have hνx : ν ≤ x := by
        by_contra! hlt
        rw [realBesselPhase_of_le hlt.le, realBesselPhase_olverNeumannZero hν k] at hph_le
        exact (target_neumann_phase_pos k).not_ge hph_le
      exact ((strictMonoOn_realBesselPhase hν.le).le_iff_le (le_olverNeumannZero hν.le k) hνx).mp
        hph_le
  rw [hset, ncard_coe_finset, Finset.card_range]

/-- **Exact floor counting identity for Olver Neumann comparison zeros at order `0`**:
for every `x ≥ π / 4`,
`{k : ℕ | olverNeumannZero 0 k ≤ x}.ncard = ⌊x / π - 1 / 4⌋₊`. -/
theorem ncard_olverNeumannZero_zero_eq_floor {x : ℝ} (hx : π / 4 ≤ x) :
    {k : ℕ | olverNeumannZero 0 k ≤ x}.ncard = Nat.floor (x / π - 1 / 4) := by
  set M := Nat.floor (x / π - 1 / 4)
  have hnn : 0 ≤ x / π - 1 / 4 := by
    have hdiv : (1 : ℝ) / 4 ≤ x / π := by
      rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith
    linarith
  have hset : {k : ℕ | olverNeumannZero 0 k ≤ x} = ↑(Finset.range M) := by
    ext k
    simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, olverNeumannZero_zero_left]
    refine ⟨fun hkx ↦ ?_, fun hkM ↦ ?_⟩
    · have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ x / π - 1 / 4 := by
        push_cast; linarith [(le_div_iff₀ pi_pos).mpr hkx]
      exact Nat.lt_of_succ_le (Nat.le_floor hk1_le)
    · have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ x / π - 1 / 4 := (Nat.le_floor_iff hnn).mp hkM
      push_cast at hk1_le
      exact (le_div_iff₀ pi_pos).mp (by linarith)
  rw [hset, ncard_coe_finset, Finset.card_range]

/-! ### Stationary-point counting lower bounds and spherical witnesses -/

private lemma finite_besselJDerivPosZero_le {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) :
    {k : ℕ | besselJDerivPosZero ν k ≤ x}.Finite := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_besselJDerivPosZero_atTop hν)) (x + 1)
  exact (Finset.finite_toSet (Finset.range N)).subset fun k hk ↦
    Finset.mem_coe.mpr (Finset.mem_range.mpr (by
      rw [mem_ofPred_eq] at hk
      by_contra! hge; linarith [hk, hN k hge]))

/-- **Uniform stationary-point counting lower bound (`ν > 0`)**:
for every positive real order `ν > 0` and radius `x`,
`⌊realBesselPhase ν x / π + 3 / 4⌋₊ ≤ {k : ℕ | besselJDerivPosZero ν k ≤ x}.ncard`. -/
theorem le_ncard_besselJDerivPosZero {ν x : ℝ} (hν : 0 < ν) :
    Nat.floor (realBesselPhase ν x / π + 3 / 4) ≤
      {k : ℕ | besselJDerivPosZero ν k ≤ x}.ncard := by
  rw [← ncard_olverNeumannZero_eq_floor (x := x) hν]
  exact ncard_le_ncard
    (fun k hkx ↦ (besselJDerivPosZero_lt_olverNeumannZero hν.le k).le.trans hkx)
    (finite_besselJDerivPosZero_le hν.le x)

/-- **Order-`0` stationary-point counting lower bound**: for every `x ≥ π / 4`,
`⌊x / π - 1 / 4⌋₊ ≤ {k : ℕ | besselJDerivPosZero 0 k ≤ x}.ncard`. -/
theorem le_ncard_besselJDerivPosZero_zero {x : ℝ} (hx : π / 4 ≤ x) :
    Nat.floor (x / π - 1 / 4) ≤ {k : ℕ | besselJDerivPosZero 0 k ≤ x}.ncard := by
  rw [← ncard_olverNeumannZero_zero_eq_floor hx]
  exact ncard_le_ncard
    (fun k hkx ↦ (besselJDerivPosZero_lt_olverNeumannZero le_rfl k).le.trans hkx)
    (finite_besselJDerivPosZero_le le_rfl x)

/-- **Uniform stationary-point counting lower bound across all `ν ≥ 0`**:
for every `ν ≥ 0` and `x` with `π / 4 ≤ realBesselPhase ν x`,
`⌊realBesselPhase ν x / π - 1 / 4⌋₊ ≤ {k : ℕ | besselJDerivPosZero ν k ≤ x}.ncard`. -/
theorem le_ncard_besselJDerivPosZero_of_nonneg {ν x : ℝ} (hν : 0 ≤ ν)
    (hx : π / 4 ≤ realBesselPhase ν x) :
    Nat.floor (realBesselPhase ν x / π - 1 / 4) ≤
      {k : ℕ | besselJDerivPosZero ν k ≤ x}.ncard := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · have hx0 : 0 ≤ x := by
      by_contra! hlt
      rw [realBesselPhase_of_le hlt.le] at hx
      linarith [pi_pos]
    rw [realBesselPhase_zero_of_nonneg hx0] at hx ⊢
    exact le_ncard_besselJDerivPosZero_zero hx
  · exact (Nat.floor_mono (by linarith)).trans (le_ncard_besselJDerivPosZero hν_pos)

/-- Concrete positive witness at spherical order `ν = 1 / 2`, `k = 0`:
`Real.realBesselPhase (1 / 2) (Real.besselJDerivPosZero (1 / 2) 0) < π / 4`. -/
theorem realBesselPhase_one_half_besselJDerivPosZero_zero_lt :
    realBesselPhase (1 / 2) (besselJDerivPosZero (1 / 2) 0) < π / 4 := by
  have h := realBesselPhase_besselJDerivPosZero_lt (by norm_num : (0 : ℝ) < 1 / 2) 0
  linarith

/-- **Optimality of the `+ 1 / 4` Neumann phase constant** (negative witness): there does not exist
any constant `c < 1 / 4` such that
`realBesselPhase (1 / 2) (besselJDerivPosZero (1 / 2) k) ≤ ((k : ℝ) + c) * π` holds for all
`k : ℕ`. -/
theorem not_exists_lt_quarter_forall_ge_realBesselPhase_deriv :
    ¬∃ c : ℝ, c < 1 / 4 ∧ ∀ k : ℕ,
      realBesselPhase (1 / 2) (besselJDerivPosZero (1 / 2) k) ≤ ((k : ℝ) + c) * π := by
  rintro ⟨c, hc, hbound⟩
  have hpos : 0 < (1 / 4 - c) * π := mul_pos (by linarith) pi_pos
  have hlim := tendsto_realBesselPhase_besselJDerivPosZero_sub (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim) ((1 / 4 - c) * π) hpos
  have hk_dist := hK K le_rfl
  rw [Real.dist_eq, sub_zero] at hk_dist
  linarith [(abs_lt.mp hk_dist).2, hbound K]

end Real

end
