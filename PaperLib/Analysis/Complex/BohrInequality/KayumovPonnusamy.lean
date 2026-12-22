/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BohrInequality.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Classical Bohr Inequality and Sharp Kayumov–Ponnusamy Refinements

Establishes the weighted quadratic coefficient inequality, two-regime tail majorant bounds, the
classical Bohr–Riesz–Schur–Wiener theorem on `0 ≤ r ≤ 1 / 3` with sharpness and equality
characterization, and the five sharp Kayumov–Ponnusamy area-functional, quadratic-coefficient, and
function-value refinements on `Metric.ball (0 : ℂ) 1`.

## Main declarations

* `Complex.IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le`,
  `Complex.IsUnitDiscSelfMap.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le`,
  `Complex.IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_sq_mul_rpow_le`,
  `Complex.IsUnitDiscSelfMap.tsum_norm_taylorCoeffAtZero_succ_sq_mul_rpow_le`,
  `Complex.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_bohrExtremal`: weighted quadratic Maclaurin
  coefficient inequalities and sharpness on `Complex.bohrExtremal`.
* `Complex.IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_of_le_norm_zero`,
  `Complex.IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_sqrt`,
  `Complex.IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_ite`,
  `Complex.tsum_norm_taylorCoeffAtZero_succ_mul_pow_bohrExtremal`: two-regime tail majorant bounds
  and sharpness on `Complex.bohrExtremal`.
* `Complex.IsBoundedByOneOnDisc.bohrMajorant_le_one`,
  `Complex.IsUnitDiscSelfMap.bohrMajorant_lt_one`,
  `Complex.IsBoundedByOneOnDisc.bohrMajorant_eq_one_iff`,
  `Complex.one_lt_bohrMajorant_bohrExtremal`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant`: classical Bohr–Riesz–Schur–Wiener
  inequality up to radius `1 / 3`, unimodular-constant equality rigidity, and sharpness of `1 / 3`.
* `Complex.IsBoundedByOneOnDisc.bohrMajorant_add_sixteen_div_nine_pi_discSubdiskArea_le_one`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_area`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_mul_discSubdiskArea_of_gt`: first sharp
  subdisk-area Bohr refinement (`r ≤ 1 / 3`, weight `16 / (9 * π)`).
* `Complex.IsBoundedByOneOnDisc.norm_zero_sq_add_tail_add_nine_div_eight_pi_discSubdiskArea_le_one`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_norm_zero_sq_add_tail_add_area`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_norm_zero_sq_add_tail_add_mul_area_of_gt`: second sharp
  subdisk-area Bohr refinement with `‖f 0‖ ^ 2` (`r ≤ 1 / 2`, weight `9 / (8 * π)`).
* `Complex.IsBoundedByOneOnDisc.norm_zero_add_tsum_add_half_sq_le_one`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_norm_zero_add_tsum_add_half_sq`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_norm_zero_add_tsum_add_mul_sq_of_gt`: sharp quadratic
  Maclaurin-coefficient Bohr refinement (`r ≤ 1 / 3`, weight `1 / 2`).
* `Complex.IsBoundedByOneOnDisc.norm_sub_apply_zero_le`,
  `Complex.IsBoundedByOneOnDisc.norm_sub_zero_sq_add_bohrMajorant_le_one`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_norm_sub_zero_sq_add_bohrMajorant`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_mul_norm_sub_zero_sq_add_bohrMajorant_of_gt`: centered
  Schwarz–Pick distortion and sharp function-value Bohr refinement (`‖z‖ ≤ 1 / 3`).
* `Complex.IsBoundedByOneOnDisc.norm_sq_add_tsum_sq_le_one`,
  `Complex.one_lt_norm_bohrExtremal_neg_sq_add_tsum_sq`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_norm_sq_add_tsum_sq`: sharp powered/quadratic Bohr
  inequality up to radius `Real.sqrt (11 / 27)`.

## References

* Goutam Haldar, Rakesh Sarkar, Sujoy Majumder, Abhijit Banerjee, *Bohr type inequalities with
  one parameter for the class of self analytic maps on unit disc*, arXiv:2608.09172 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ComplexConjugate Real

namespace Complex

/-! ### Section 1: Kayumov–Ponnusamy Weighted Quadratic Coefficient Inequality -/

section WeightedQuadratic

private lemma taylorCoeffAtZero_eq_of_hasSum_ball {f : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * z ^ k) (f z)) (k : ℕ) :
    taylorCoeffAtZero f k = c k := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hp : HasFPowerSeriesAt f p 0 := hasFPowerSeriesAt_iff.mpr <|
    (eventually_of_mem (ball_mem_nhds 0 zero_lt_one) h).mono fun z hz ↦ by
      rw [zero_add]; exact hz.congr_fun fun n ↦ by simp [p, mul_comm]
  simpa [p, taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using congrArg
    (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff k)
    (hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp)

private lemma taylorCoeffAtZero_const_add_const_mul_succ {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (c₀ c₁ : ℂ) (j : ℕ) :
    taylorCoeffAtZero (fun z ↦ c₀ + c₁ * g z) (j + 1) = c₁ * taylorCoeffAtZero g (j + 1) := by
  refine (taylorCoeffAtZero_eq_of_hasSum_ball (c := fun k ↦
    (if k = 0 then c₀ else 0) + c₁ * taylorCoeffAtZero g k) (fun z hz ↦ ?_) (j + 1)).trans (by simp)
  refine ((hasSum_ite_eq 0 c₀).add ((hasSum_taylorCoeffAtZero_mul_pow hg hz).mul_left c₁)
    ).congr_fun fun k ↦ ?_
  split_ifs with hk <;> subst_vars <;> ring

/-- Summability of `∑' j, ‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * u ^ (j + 1)` for
`IsBoundedByOneOnDisc f` and `u ∈ [0, 1]`. -/
theorem IsBoundedByOneOnDisc.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Summable fun j : ℕ ↦ ‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * u ^ (j + 1) :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hu0 _))
    (fun _ ↦ mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hu0 hu1))
    ((summable_nat_add_iff 1).mpr hf.summable_norm_taylorCoeffAtZero_sq)

/-- Summability of `∑' j, ‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * u ^ (j + 1)` for `IsUnitDiscSelfMap f`
and `u ∈ [0, 1]`. -/
theorem IsUnitDiscSelfMap.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Summable fun j : ℕ ↦ ‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * u ^ (j + 1) :=
  hf.isBoundedByOneOnDisc.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow hu0 hu1

/-- **Kayumov–Ponnusamy weighted quadratic coefficient inequality** for `IsBoundedByOneOnDisc`:
for `‖f 0‖ < 1` and `0 ≤ u ≤ 1`, the weighted quadratic Maclaurin sum is bounded by
`u * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * u)`. -/
theorem IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) (ha0 : ‖f 0‖ < 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∑' j : ℕ, ‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * u ^ (j + 1) ≤
      u * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * u) := by
  have hself : IsUnitDiscSelfMap f :=
    hf.isUnitDiscSelfMap_or_eqOn_const.resolve_right fun h ↦ ha0.ne h.1
  rcases eq_or_lt_of_le hu0 with rfl | hu0_pos
  · simp
  rcases eq_or_lt_of_le hu1 with rfl | hu1_lt
  · have hpos : 0 < 1 - ‖f 0‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) ha0 two_ne_zero)
    simpa [sq, mul_div_cancel_left₀ _ hpos.ne'] using hf.tsum_norm_taylorCoeffAtZero_succ_sq_le
  set ρ : ℝ := Real.sqrt u
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hu0_pos
  have hρ1 : ρ < 1 := (Real.sqrt_lt_sqrt hu0 hu1_lt).trans_eq Real.sqrt_one
  have hρ_sq : ρ ^ 2 = u := Real.sq_sqrt hu0
  have hρ_cne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have hρ_cnorm : ‖(ρ : ℂ)‖ ≤ 1 := by rw [Complex.norm_of_nonneg hρ0.le]; exact hρ1.le
  set a₀ : ℂ := f 0
  let ω : ℂ → ℂ := fun z ↦ (f z - a₀) / (1 - conj a₀ * f z)
  have hω : IsUnitDiscSelfMap ω :=
    ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha0).comp hself.1 hself.2,
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha0).comp hself.2⟩
  have hω0 : ω 0 = 0 := by simp [ω, a₀]
  let H : ℂ → ℂ := fun z ↦ (ρ : ℂ)⁻¹ * ω ((ρ : ℂ) * z)
  have hH : IsUnitDiscSelfMap H := ⟨(hω.comp_mul hρ_cnorm).1.const_mul (ρ : ℂ)⁻¹, fun z hz ↦ by
    have hz' : (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) hρ1.le).trans_lt (mem_ball_zero_iff.mp hz)
    have hle : ‖ω ((ρ : ℂ) * z)‖ ≤ ρ * ‖z‖ := by
      simpa [hω0, norm_mul, Complex.norm_of_nonneg hρ0.le, abs_of_pos hρ0] using
        hω.norm_apply_le hz'
    rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_of_nonneg hρ0.le]
    exact ((inv_mul_le_iff₀ hρ0).mpr hle).trans_lt (mem_ball_zero_iff.mp hz)⟩
  set γ : ℂ := -((ρ : ℂ) * a₀)
  have hγ_lt : ‖γ‖ < 1 := by
    rw [norm_neg, norm_mul, Complex.norm_of_nonneg hρ0.le]
    exact (mul_le_of_le_one_right hρ0.le ha0.le).trans_lt hρ1
  let G : ℂ → ℂ := fun z ↦ (H z - γ) / (1 - conj γ * H z)
  have hG : IsUnitDiscSelfMap G :=
    ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hγ_lt).comp hH.1 hH.2,
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hγ_lt).comp hH.2⟩
  have hG0 : G 0 = (ρ : ℂ) * a₀ := by simp [G, H, hω0, γ]
  have hG0_sq : ‖G 0‖ ^ 2 = ‖a₀‖ ^ 2 * u := by
    rw [hG0, norm_mul, Complex.norm_of_nonneg hρ0.le, mul_pow, hρ_sq, mul_comm]
  set c₁ : ℝ := 1 - ‖a₀‖ ^ 2 * u
  set c₂ : ℝ := 1 - ‖a₀‖ ^ 2
  have hc₁_pos : 0 < c₁ := sub_pos.mpr <| (mul_le_of_le_one_right (sq_nonneg _) hu1_lt.le).trans_lt
    (pow_lt_one₀ (norm_nonneg _) ha0 two_ne_zero)
  have hc₂_pos : 0 < c₂ := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) ha0 two_ne_zero)
  have heq_ball : EqOn (fun z : ℂ ↦ (c₁ : ℂ) * f ((ρ : ℂ) * z))
      (fun z : ℂ ↦ ((c₁ : ℂ) * a₀ - (c₂ : ℂ) * (ρ : ℂ) * G 0) + ((c₂ : ℂ) * (ρ : ℂ)) * G z)
      (ball 0 1) := fun z hz ↦ by
    dsimp only
    have hz' : (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) hρ1.le).trans_lt (mem_ball_zero_iff.mp hz)
    have hρH : (ρ : ℂ) * H z = ω ((ρ : ℂ) * z) := mul_inv_cancel_left₀ hρ_cne _
    have hden_ne : 1 + conj a₀ * ω ((ρ : ℂ) * z) ≠ 0 := by
      simpa [map_neg, neg_mul, sub_neg_eq_add] using
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp (hω.2 hz')).le (w := -a₀) (by simpa using ha0)
    have hinv : (ω ((ρ : ℂ) * z) + a₀) / (1 + conj a₀ * ω ((ρ : ℂ) * z)) = f ((ρ : ℂ) * z) := by
      simpa [ω, map_neg, neg_mul, sub_neg_eq_add] using
        TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha0 (hself.2 hz')
    have hG_eq : G z = (H z + (ρ : ℂ) * a₀) / (1 + conj a₀ * ω ((ρ : ℂ) * z)) := by
      dsimp only [G]
      have hconj : 1 - conj γ * H z = 1 + conj a₀ * ω ((ρ : ℂ) * z) := by
        rw [← hρH]; simp [γ, mul_assoc, mul_left_comm]
      rw [show H z - γ = H z + (ρ : ℂ) * a₀ by simp [γ, sub_neg_eq_add], hconj]
    have haa : a₀ * conj a₀ = ((‖a₀‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj', Complex.ofReal_pow]
    have hc₁c : (c₁ : ℂ) = 1 - a₀ * conj a₀ * (ρ : ℂ) ^ 2 := by
      rw [haa, ← Complex.ofReal_pow, hρ_sq]; simp [c₁]
    have hc₂c : (c₂ : ℂ) = 1 - a₀ * conj a₀ := by rw [haa]; simp [c₂]
    have hf_sub : f ((ρ : ℂ) * z) - a₀ =
        (c₂ : ℂ) * (ω ((ρ : ℂ) * z) / (1 + conj a₀ * ω ((ρ : ℂ) * z))) := by
      calc f ((ρ : ℂ) * z) - a₀
          = (ω ((ρ : ℂ) * z) + a₀) / (1 + conj a₀ * ω ((ρ : ℂ) * z)) - a₀ := by rw [hinv]
        _ = (c₂ : ℂ) * (ω ((ρ : ℂ) * z) / (1 + conj a₀ * ω ((ρ : ℂ) * z))) := by
          rw [hc₂c]; apply mul_right_cancel₀ hden_ne
          rw [sub_mul, div_mul_cancel₀ _ hden_ne, mul_assoc, div_mul_cancel₀ _ hden_ne]; ring
    have hG_sub : (ρ : ℂ) * (G z - G 0) =
        (c₁ : ℂ) * (ω ((ρ : ℂ) * z) / (1 + conj a₀ * ω ((ρ : ℂ) * z))) := by
      rw [hG_eq, hG0, hc₁c]; apply mul_right_cancel₀ hden_ne
      rw [mul_sub, sub_mul, mul_div_assoc', div_mul_cancel₀ _ hden_ne,
        mul_assoc (1 - a₀ * conj a₀ * (ρ : ℂ) ^ 2), div_mul_cancel₀ _ hden_ne]
      linear_combination hρH
    linear_combination (c₁ : ℂ) * hf_sub - (c₂ : ℂ) * hG_sub
  have hcoeff_sq : ∀ j : ℕ, c₁ ^ 2 * (‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * u ^ (j + 1)) =
      (u * c₂ ^ 2) * ‖taylorCoeffAtZero G (j + 1)‖ ^ 2 := fun j ↦ by
    have hc := taylorCoeffAtZero_congr heq_ball (j + 1)
    have hlhs : taylorCoeffAtZero (fun z ↦ (c₁ : ℂ) * f ((ρ : ℂ) * z)) (j + 1) =
        (c₁ : ℂ) * ((ρ : ℂ) ^ (j + 1) * taylorCoeffAtZero f (j + 1)) := by
      simpa [taylorCoeffAtZero_comp_mul hself.1 hρ_cnorm (j + 1)] using
        taylorCoeffAtZero_const_add_const_mul_succ (hself.comp_mul hρ_cnorm).1 0 (c₁ : ℂ) j
    rw [hlhs, taylorCoeffAtZero_const_add_const_mul_succ hG.1 _ _ j] at hc
    have hnsq := congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) hc
    simp only [norm_mul, norm_pow, Complex.norm_of_nonneg hc₁_pos.le,
      Complex.norm_of_nonneg hc₂_pos.le, Complex.norm_of_nonneg hρ0.le, mul_pow] at hnsq
    rw [← pow_mul ρ, mul_comm (j + 1) 2, pow_mul ρ 2 (j + 1), hρ_sq] at hnsq; linarith
  have htsum_eq : c₁ ^ 2 * (∑' j : ℕ, ‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * u ^ (j + 1)) =
      (u * c₂ ^ 2) * ∑' j : ℕ, ‖taylorCoeffAtZero G (j + 1)‖ ^ 2 := by
    rw [← tsum_mul_left, ← tsum_mul_left]; exact tsum_congr hcoeff_sq
  have hG_bound := hG.tsum_norm_taylorCoeffAtZero_succ_sq_le
  rw [hG0_sq] at hG_bound
  have hmul_le : c₁ ^ 2 * (∑' j : ℕ, ‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * u ^ (j + 1)) ≤
      (u * c₂ ^ 2) * c₁ := htsum_eq.trans_le (mul_le_mul_of_nonneg_left hG_bound (by positivity))
  rw [le_div_iff₀ hc₁_pos]
  exact le_of_mul_le_mul_left (by simpa [sq, mul_assoc, mul_comm, mul_left_comm] using hmul_le)
    hc₁_pos

/-- **Kayumov–Ponnusamy weighted quadratic coefficient inequality** for `IsUnitDiscSelfMap` on
`0 ≤ u ≤ 1`. -/
theorem IsUnitDiscSelfMap.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∑' j : ℕ, ‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * u ^ (j + 1) ≤
      u * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * u) :=
  hf.isBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le
    hf.norm_apply_zero_lt_one hu0 hu1

/-- Real-exponent summability of `∑' j, ‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * r ^ (p * (j + 1))`
for `IsBoundedByOneOnDisc f`, `0 < r ≤ 1`, and `0 ≤ p`. -/
theorem IsBoundedByOneOnDisc.summable_norm_taylorCoeffAtZero_succ_sq_mul_rpow {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {r p : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hp : 0 ≤ p) :
    Summable fun j : ℕ ↦ ‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * r ^ (p * (j + 1 : ℝ)) :=
  (hf.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow (Real.rpow_nonneg hr0.le p)
    (Real.rpow_le_one hr0.le hr1 hp)).congr fun j ↦ by
      rw [Real.rpow_mul hr0.le, ← Nat.cast_add_one, Real.rpow_natCast]

/-- Real-exponent summability of `∑' j, ‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * r ^ (p * (j + 1))`
for `IsUnitDiscSelfMap f`, `0 < r ≤ 1`, and `0 ≤ p`. -/
theorem IsUnitDiscSelfMap.summable_norm_taylorCoeffAtZero_succ_sq_mul_rpow {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {r p : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hp : 0 ≤ p) :
    Summable fun j : ℕ ↦ ‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * r ^ (p * (j + 1 : ℝ)) :=
  hf.isBoundedByOneOnDisc.summable_norm_taylorCoeffAtZero_succ_sq_mul_rpow hr0 hr1 hp

/-- **Real-exponent Kayumov–Ponnusamy weighted quadratic inequality** for `IsBoundedByOneOnDisc`
with `‖f 0‖ < 1`, `0 < r ≤ 1`, and `0 ≤ p`. -/
theorem IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_sq_mul_rpow_le {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) (ha0 : ‖f 0‖ < 1) {r p : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hp : 0 ≤ p) :
    ∑' j : ℕ, ‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * r ^ (p * (j + 1 : ℝ)) ≤
      r ^ p * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * r ^ p) := by
  rw [show (fun j : ℕ ↦ ‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * r ^ (p * (j + 1 : ℝ))) =
      fun j : ℕ ↦ ‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * (r ^ p) ^ (j + 1) from
    funext fun j ↦ by rw [Real.rpow_mul hr0.le, ← Nat.cast_add_one, Real.rpow_natCast]]
  exact hf.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le ha0
    (Real.rpow_nonneg hr0.le p) (Real.rpow_le_one hr0.le hr1 hp)

/-- **Real-exponent Kayumov–Ponnusamy weighted quadratic inequality** for `IsUnitDiscSelfMap`
with `0 < r ≤ 1` and `0 ≤ p`. -/
theorem IsUnitDiscSelfMap.tsum_norm_taylorCoeffAtZero_succ_sq_mul_rpow_le {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {r p : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hp : 0 ≤ p) :
    ∑' j : ℕ, ‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * r ^ (p * (j + 1 : ℝ)) ≤
      r ^ p * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * r ^ p) :=
  hf.isBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_sq_mul_rpow_le
    hf.norm_apply_zero_lt_one hr0 hr1 hp

/-- Exact sharpness of the weighted quadratic coefficient inequality on `bohrExtremal a` for
`|a| < 1` and `u ∈ [0, 1]`. -/
theorem tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_bohrExtremal {a : ℝ} (ha : |a| < 1)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∑' j : ℕ, ‖taylorCoeffAtZero (bohrExtremal a) (j + 1)‖ ^ 2 * u ^ (j + 1) =
      u * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * u) := by
  have ha2_lt : a ^ 2 < 1 := by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg a) ha two_ne_zero
  have hau_lt : a ^ 2 * u < 1 := (mul_le_of_le_one_right (sq_nonneg a) hu1).trans_lt ha2_lt
  rw [show (fun j : ℕ ↦ ‖taylorCoeffAtZero (bohrExtremal a) (j + 1)‖ ^ 2 * u ^ (j + 1)) =
      fun j : ℕ ↦ (u * (1 - a ^ 2) ^ 2) * (a ^ 2 * u) ^ j from funext fun j ↦ by
        rw [taylorCoeffAtZero_bohrExtremal_succ ha j, norm_mul, norm_neg, norm_pow,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
          sq_abs, ← pow_mul |a|, mul_comm j 2, pow_mul |a| 2 j, sq_abs, mul_pow (a ^ 2), pow_succ]
        ring,
    tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg (sq_nonneg a) hu0) hau_lt, div_eq_mul_inv]

end WeightedQuadratic

/-! ### Section 2: Kayumov–Ponnusamy Tail Majorant Inequalities -/

section TailMajorant

private lemma tsum_mul_le_sqrt_tsum_sq_mul_sqrt_tsum_sq {a b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hsa : Summable fun k ↦ a k ^ 2) (hsb : Summable fun k ↦ b k ^ 2) :
    ∑' k : ℕ, a k * b k ≤ Real.sqrt (∑' k : ℕ, a k ^ 2) * Real.sqrt (∑' k : ℕ, b k ^ 2) := by
  have hfin : ∀ s : Finset ℕ,
      ∑ k ∈ s, a k * b k ≤ Real.sqrt (∑' k : ℕ, a k ^ 2) * Real.sqrt (∑' k : ℕ, b k ^ 2) :=
    fun s ↦ (Real.le_sqrt_of_sq_le <| (Finset.sum_mul_sq_le_sq_mul_sq s a b).trans <|
      mul_le_mul (hsa.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
        (hsb.sum_le_tsum s fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (tsum_nonneg fun _ ↦ sq_nonneg _)).trans_eq
      (Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _) _)
  exact (summable_of_sum_le (fun k ↦ mul_nonneg (ha k) (hb k)) hfin).tsum_le_of_sum_le hfin

/-- **Kayumov–Ponnusamy tail majorant inequality (`r ≤ ‖f 0‖` regime)** for `IsBoundedByOneOnDisc`
on `0 ≤ r < 1`. -/
theorem IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_of_le_norm_zero
    {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hrf : r ≤ ‖f 0‖) :
    ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1) ≤
      r * (1 - ‖f 0‖ ^ 2) / (1 - r * ‖f 0‖) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr0_pos
  · simp
  rcases eq_or_lt_of_le hf.norm_apply_zero_le_one with hf1 | ha0
  · simp [fun k : ℕ ↦ hf.taylorCoeffAtZero_eq_zero_of_norm_zero_eq_one hf1 (k := k + 1) (by omega),
      hf1]
  have ha0_pos : 0 < ‖f 0‖ := hr0_pos.trans_le hrf
  set u : ℝ := r / ‖f 0‖
  have hu0 : 0 ≤ u := div_nonneg hr0 ha0_pos.le
  have hu1 : u ≤ 1 := (div_le_one ha0_pos).mpr hrf
  set q : ℝ := r * ‖f 0‖
  have hq0 : 0 ≤ q := mul_nonneg hr0 ha0_pos.le
  have hq1 : q < 1 := (mul_le_of_le_one_right hr0 ha0.le).trans_lt hr1
  let a : ℕ → ℝ := fun k ↦ ‖taylorCoeffAtZero f (k + 1)‖ * (Real.sqrt u) ^ (k + 1)
  let b : ℕ → ℝ := fun k ↦ (Real.sqrt q) ^ (k + 1)
  have hab : (fun k : ℕ ↦ ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) = fun k ↦ a k * b k :=
    funext fun k ↦ by
      have h_uq : u * q = r ^ 2 := by have : ‖f 0‖ ≠ 0 := ha0_pos.ne'; dsimp [u, q]; field_simp
      dsimp [a, b]; rw [mul_assoc, ← mul_pow, ← Real.sqrt_mul hu0, h_uq, Real.sqrt_sq hr0]
  have hsa : Summable fun k ↦ a k ^ 2 :=
    (hf.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow hu0 hu1).congr fun k ↦ by
      dsimp [a]; rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul, Real.sq_sqrt hu0]
  have hsb_eq : (fun k : ℕ ↦ b k ^ 2) = fun k ↦ q * q ^ k := funext fun k ↦ by
    dsimp [b]; rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, Real.sq_sqrt hq0, pow_succ']
  have hsb : Summable fun k ↦ b k ^ 2 :=
    hsb_eq.symm ▸ (summable_geometric_of_lt_one hq0 hq1).mul_left q
  rw [hab]
  refine (tsum_mul_le_sqrt_tsum_sq_mul_sqrt_tsum_sq
    (fun k ↦ by dsimp [a]; positivity) (fun k ↦ by dsimp [b]; positivity) hsa hsb).trans ?_
  rw [← Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
  have ha_tsum : ∑' k : ℕ, a k ^ 2 ≤ u * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * u) := by
    refine (le_of_eq (tsum_congr fun k ↦ ?_)).trans
      (hf.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le ha0 hu0 hu1)
    dsimp [a]; rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul, Real.sq_sqrt hu0]
  have hprod_le : (∑' k : ℕ, a k ^ 2) * (∑' k : ℕ, b k ^ 2) ≤
      (r * (1 - ‖f 0‖ ^ 2) / (1 - q)) ^ 2 := by
    rw [hsb_eq, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, ← div_eq_mul_inv]
    have hden_pos : 0 < 1 - q := sub_pos.mpr hq1
    refine (mul_le_mul_of_nonneg_right ha_tsum (by positivity)).trans_eq ?_
    have hden_eq : 1 - ‖f 0‖ ^ 2 * u = 1 - q := by
      dsimp [u, q]; rw [sq, mul_assoc, mul_div_cancel₀ _ ha0_pos.ne', mul_comm]
    rw [hden_eq, div_mul_div_comm, div_pow, ← sq (1 - q)]; congr 1
    have : ‖f 0‖ ≠ 0 := ha0_pos.ne'; dsimp [u, q]; field_simp
  exact (Real.sqrt_le_sqrt hprod_le).trans_eq <| Real.sqrt_sq <|
    div_nonneg (mul_nonneg hr0 (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) ha0.le)))
      (sub_pos.mpr hq1).le

/-- **Kayumov–Ponnusamy tail majorant inequality (`r ≤ ‖f 0‖` regime)** for `IsUnitDiscSelfMap`. -/
theorem IsUnitDiscSelfMap.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_of_le_norm_zero
    {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hrf : r ≤ ‖f 0‖) :
    ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1) ≤
      r * (1 - ‖f 0‖ ^ 2) / (1 - r * ‖f 0‖) :=
  hf.isBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_of_le_norm_zero hr0 hr1 hrf

/-- **Unconditional Cauchy–Schwarz tail majorant inequality** for `IsBoundedByOneOnDisc` on
`0 ≤ r < 1`. -/
theorem IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_sqrt {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1) ≤
      r * Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt (1 - r ^ 2) := by
  have hr2_lt : r ^ 2 < 1 := pow_lt_one₀ hr0 hr1 two_ne_zero
  have hsb_eq : (fun k : ℕ ↦ (r ^ (k + 1)) ^ 2) = fun k ↦ r ^ 2 * (r ^ 2) ^ k := funext fun k ↦ by
    rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, pow_succ']
  have hsb : Summable fun k : ℕ ↦ (r ^ (k + 1)) ^ 2 :=
    hsb_eq.symm ▸ (summable_geometric_of_lt_one (sq_nonneg r) hr2_lt).mul_left (r ^ 2)
  refine (tsum_mul_le_sqrt_tsum_sq_mul_sqrt_tsum_sq (fun _ ↦ norm_nonneg _)
    (fun _ ↦ pow_nonneg hr0 _)
    ((summable_nat_add_iff 1).mpr hf.summable_norm_taylorCoeffAtZero_sq) hsb).trans ?_
  rw [hsb_eq, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg r) hr2_lt, ← div_eq_mul_inv,
    Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr0]
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hf.tsum_norm_taylorCoeffAtZero_succ_sq_le)
    (div_nonneg hr0 (Real.sqrt_nonneg _))).trans_eq (by ring)

/-- **Unconditional Cauchy–Schwarz tail majorant inequality** for `IsUnitDiscSelfMap` on
`0 ≤ r < 1`. -/
theorem IsUnitDiscSelfMap.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_sqrt {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1) ≤
      r * Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt (1 - r ^ 2) :=
  hf.isBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_sqrt hr0 hr1

/-- **Two-regime Kayumov–Ponnusamy tail majorant inequality** for `IsBoundedByOneOnDisc` on
`0 ≤ r < 1`. -/
theorem IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_ite {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1) ≤
      if r ≤ ‖f 0‖ then r * (1 - ‖f 0‖ ^ 2) / (1 - r * ‖f 0‖)
      else r * Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt (1 - r ^ 2) := by
  split_ifs with hrf
  · exact hf.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_of_le_norm_zero hr0 hr1 hrf
  · exact hf.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_sqrt hr0 hr1

/-- **Two-regime Kayumov–Ponnusamy tail majorant inequality** for `IsUnitDiscSelfMap` on
`0 ≤ r < 1`. -/
theorem IsUnitDiscSelfMap.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_ite {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1) ≤
      if r ≤ ‖f 0‖ then r * (1 - ‖f 0‖ ^ 2) / (1 - r * ‖f 0‖)
      else r * Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt (1 - r ^ 2) :=
  hf.isBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_ite hr0 hr1

/-- Exact tail majorant evaluation on `bohrExtremal a` for `a ∈ [0, 1)` and `0 ≤ r < 1`. -/
theorem tsum_norm_taylorCoeffAtZero_succ_mul_pow_bohrExtremal {a : ℝ} (ha : a ∈ Ico 0 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, ‖taylorCoeffAtZero (bohrExtremal a) (k + 1)‖ * r ^ (k + 1) =
      r * (1 - a ^ 2) / (1 - r * a) := by
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha.1]; exact ha.2
  have hmaj := bohrMajorant_bohrExtremal ha hr0 hr1
  rw [bohrMajorant_eq_norm_zero_add_tsum (isUnitDiscSelfMap_bohrExtremal ha_abs).1
    (by rwa [abs_of_nonneg hr0]), bohrExtremal_apply_zero, Complex.norm_of_nonneg ha.1] at hmaj
  linarith [show (1 - a ^ 2) * r / (1 - a * r) = r * (1 - a ^ 2) / (1 - r * a) by ring]

end TailMajorant

/-! ### Section 3: Classical Bohr–Riesz–Schur–Wiener Inequality and Sharpness -/

section ClassicalBohr

private lemma tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_wiener {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1) ≤ (1 - ‖f 0‖ ^ 2) * (r / (1 - r)) := by
  refine (((summable_nat_add_iff 1).mpr
      (summable_norm_taylorCoeffAtZero_mul_pow hf.1 (by rwa [abs_of_nonneg hr0]))).tsum_le_tsum
    (fun k ↦ ?_) ((summable_geometric_of_lt_one hr0 hr1).mul_left ((1 - ‖f 0‖ ^ 2) * r))).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring)
  rw [pow_succ', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hf.norm_taylorCoeffAtZero_le (by omega)) hr0) (pow_nonneg hr0 k)

private lemma bohrMajorant_le_quad {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {r : ℝ}
    (hr0 : 0 ≤ r) (hr3 : r ≤ 1 / 3) : bohrMajorant f r ≤ 1 - (1 - ‖f 0‖) ^ 2 / 2 := by
  have hmono := bohrMajorant_mono hf.1 hr0 hr3 (by norm_num)
  rw [bohrMajorant_eq_norm_zero_add_tsum hf.1 (by norm_num : |(1 / 3 : ℝ)| < 1)] at hmono
  linarith [tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_wiener hf
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1),
    show ‖f 0‖ + (1 - ‖f 0‖ ^ 2) * ((1 / 3 : ℝ) / (1 - 1 / 3)) = 1 - (1 - ‖f 0‖) ^ 2 / 2 by ring]

/-- **Classical Bohr–Riesz–Schur–Wiener inequality** for `IsBoundedByOneOnDisc` on `0 ≤ r ≤ 1 / 3`.
-/
theorem IsBoundedByOneOnDisc.bohrMajorant_le_one {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 1 / 3) : bohrMajorant f r ≤ 1 := by
  linarith [bohrMajorant_le_quad hf hr0 hr3, sq_nonneg (1 - ‖f 0‖)]

/-- **Classical Bohr–Riesz–Schur–Wiener inequality** for `IsUnitDiscSelfMap` on `0 ≤ r ≤ 1 / 3`. -/
theorem IsUnitDiscSelfMap.bohrMajorant_le_one {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 1 / 3) : bohrMajorant f r ≤ 1 :=
  hf.isBoundedByOneOnDisc.bohrMajorant_le_one hr0 hr3

/-- Strict classical Bohr inequality for open unit-disc self-maps on `0 ≤ r ≤ 1 / 3`. -/
theorem IsUnitDiscSelfMap.bohrMajorant_lt_one {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 1 / 3) : bohrMajorant f r < 1 := by
  have hsub : 0 < 1 - ‖f 0‖ := sub_pos.mpr hf.norm_apply_zero_lt_one
  linarith [bohrMajorant_le_quad hf.isBoundedByOneOnDisc hr0 hr3,
    (by positivity : 0 < (1 - ‖f 0‖) ^ 2 / 2)]

/-- Equality characterization in the classical Bohr inequality on `0 ≤ r ≤ 1 / 3`. -/
theorem IsBoundedByOneOnDisc.bohrMajorant_eq_one_iff {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 1 / 3) :
    bohrMajorant f r = 1 ↔ ‖f 0‖ = 1 ∧ EqOn f (Function.const ℂ (f 0)) (ball 0 1) := by
  refine ⟨fun heq ↦ hf.isUnitDiscSelfMap_or_eqOn_const.resolve_left fun hself ↦
    (hself.bohrMajorant_lt_one hr0 hr3).ne heq, fun ⟨hf0, hconst⟩ ↦ ?_⟩
  rw [bohrMajorant_congr hconst r, show Function.const ℂ (f 0) = fun _ : ℂ ↦ f 0 from rfl,
    bohrMajorant_eq_norm_zero_add_tsum (differentiableOn_const (f 0))
      (by rw [abs_of_nonneg hr0]; linarith)]
  simp [hf0]

/-- Explicit sharpness of the Bohr radius `1 / 3` on `bohrExtremal a` for `1 / 3 < r < 1` and
`a ∈ (max 0 ((1 - r) / (2 * r)), 1)`. -/
theorem one_lt_bohrMajorant_bohrExtremal {r a : ℝ} (hr3 : 1 / 3 < r) (hr1 : r < 1)
    (ha : a ∈ Ioo (max 0 ((1 - r) / (2 * r))) 1) :
    1 < bohrMajorant (bohrExtremal a) r := by
  have hr0 : 0 < r := by linarith
  have ha0 : 0 < a := (le_max_left 0 _).trans_lt ha.1
  have hden : 0 < 1 - a * r := by nlinarith [ha.2]
  have h2ar : 0 < 2 * a * r + r - 1 := by
    linarith [(div_lt_iff₀ (by positivity)).mp ((le_max_right 0 _).trans_lt ha.1)]
  rw [bohrMajorant_bohrExtremal ⟨ha0.le, ha.2⟩ hr0.le hr1]
  have hdiff : a + (1 - a ^ 2) * r / (1 - a * r) - 1 =
      (1 - a) * (2 * a * r + r - 1) / (1 - a * r) := by
    apply mul_right_cancel₀ hden.ne'
    rw [sub_mul, add_mul, div_mul_cancel₀ _ hden.ne', div_mul_cancel₀ _ hden.ne']; ring
  linarith [div_pos (mul_pos (sub_pos.mpr ha.2) h2ar) hden]

/-- **Sharpness of the classical Bohr radius `1 / 3`**: for every `r ∈ (1 / 3, 1)`, there exists a
holomorphic unit-disc self-map `f` with `1 < bohrMajorant f r`. -/
theorem exists_isUnitDiscSelfMap_one_lt_bohrMajorant {r : ℝ} (hr3 : 1 / 3 < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧ 1 < bohrMajorant f r := by
  have hm_lt : max 0 ((1 - r) / (2 * r)) < 1 :=
    max_lt zero_lt_one ((div_lt_one (by linarith)).mpr (by linarith))
  set a : ℝ := (max 0 ((1 - r) / (2 * r)) + 1) / 2
  have ha_mem : a ∈ Ioo (max 0 ((1 - r) / (2 * r))) 1 :=
    ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have ha_abs : |a| < 1 := by
    rw [abs_of_nonneg ((le_max_left 0 _).trans ha_mem.1.le)]; exact ha_mem.2
  exact ⟨bohrExtremal a, isUnitDiscSelfMap_bohrExtremal ha_abs,
    one_lt_bohrMajorant_bohrExtremal hr3 hr1 ha_mem⟩

end ClassicalBohr

/-! ### Section 4: Kayumov–Ponnusamy Refined Bohr Inequalities -/

section RefinedBohr

private lemma exists_bohrExtremal_of_continuousAt_one {P : (ℂ → ℂ) → Prop} {g : ℝ → ℝ}
    (hg : ContinuousAt g 1) (hpos : 0 < g 1)
    (hP : ∀ a : ℝ, 0 < a → a < 1 → |a| < 1 → 0 < g a → P (bohrExtremal a)) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧ P f := by
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  obtain ⟨a, ⟨ha0, ha1⟩, ha2⟩ := hne.nonempty_of_mem <|
    Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one)
      ((hg.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds hpos))
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha0.le]; exact ha1
  exact ⟨bohrExtremal a, isUnitDiscSelfMap_bohrExtremal ha_abs, hP a ha0 ha1 ha_abs ha2⟩

private lemma bohrMajorant_one_third_add_quarter_sq_le_one {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) : bohrMajorant f (1 / 3) + (1 - ‖f 0‖ ^ 2) ^ 2 / 4 ≤ 1 := by
  rw [bohrMajorant_eq_norm_zero_add_tsum hf.1 (by norm_num : |(1 / 3 : ℝ)| < 1)]
  set x : ℝ := ‖f 0‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx1 : x ≤ 1 := hf.norm_apply_zero_le_one
  rcases le_or_gt (1 / 3) x with hx3 | hx3
  · have htail := hf.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_of_le_norm_zero
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) hx3
    rw [show ‖f 0‖ = x from rfl] at htail
    have hden_pos : 0 < 3 - x := by linarith
    rw [show (1 / 3 : ℝ) * (1 - x ^ 2) / (1 - (1 / 3) * x) = (1 - x ^ 2) / (3 - x) by
      rw [div_eq_div_iff (by linarith) hden_pos.ne']; ring] at htail
    have hident : x + (1 - x ^ 2) / (3 - x) + (1 - x ^ 2) ^ 2 / 4 - 1 =
        -((1 - x) ^ 3 * (5 - x ^ 2) / (4 * (3 - x))) := by
      field_simp; ring
    have hq : 0 ≤ (1 - x) ^ 3 * (5 - x ^ 2) / (4 * (3 - x)) :=
      div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hx1) 3) (by nlinarith)) (by positivity)
    linarith
  · have htail := tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_wiener hf
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
    rw [show ‖f 0‖ = x from rfl] at htail
    have h1 : x - x ^ 2 ≤ 2 / 9 := by
      nlinarith [show 2 / 9 - (x - x ^ 2) = (1 / 3 - x) * (2 / 3 - x) by ring]
    have h2 : x ^ 4 ≤ (1 / 3 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hx3.le 4
    linarith [show x + (1 - x ^ 2) * ((1 / 3 : ℝ) / (1 - 1 / 3)) + (1 - x ^ 2) ^ 2 / 4 =
      3 / 4 + (x - x ^ 2) + x ^ 4 / 4 by ring]

/-- **Kayumov–Ponnusamy first area-functional Bohr refinement** for `IsBoundedByOneOnDisc` on
`0 ≤ r ≤ 1 / 3`. -/
theorem IsBoundedByOneOnDisc.bohrMajorant_add_sixteen_div_nine_pi_discSubdiskArea_le_one
    {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 1 / 3) :
    bohrMajorant f r + 16 / (9 * Real.pi) * discSubdiskArea f r ≤ 1 := by
  have hmono_m := bohrMajorant_mono hf.1 hr0 hr3 (by norm_num)
  have hmono_a : 16 / (9 * Real.pi) * discSubdiskArea f r ≤
      (16 / 9) * (discSubdiskArea f (1 / 3) / Real.pi) :=
    (mul_le_mul_of_nonneg_left (discSubdiskArea_mono hf.1 hr3 (by norm_num))
      (by positivity)).trans_eq (by ring)
  have harea : (16 / 9) * (discSubdiskArea f (1 / 3) / Real.pi) ≤ (1 - ‖f 0‖ ^ 2) ^ 2 / 4 :=
    (mul_le_mul_of_nonneg_left (hf.discSubdiskArea_div_pi_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1)) (by positivity)).trans_eq (by ring)
  linarith [bohrMajorant_one_third_add_quarter_sq_le_one hf]

/-- **Kayumov–Ponnusamy first area-functional Bohr refinement** for `IsUnitDiscSelfMap` on
`0 ≤ r ≤ 1 / 3`. -/
theorem IsUnitDiscSelfMap.bohrMajorant_add_sixteen_div_nine_pi_discSubdiskArea_le_one
    {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f) {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 1 / 3) :
    bohrMajorant f r + 16 / (9 * Real.pi) * discSubdiskArea f r ≤ 1 :=
  hf.isBoundedByOneOnDisc.bohrMajorant_add_sixteen_div_nine_pi_discSubdiskArea_le_one hr0 hr3

/-- Sharpness of radius `1 / 3` in the first area-functional Bohr refinement. -/
theorem exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_area {r : ℝ} (hr3 : 1 / 3 < r)
    (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧
      1 < bohrMajorant f r + 16 / (9 * Real.pi) * discSubdiskArea f r := by
  obtain ⟨f, hf, hlt⟩ := exists_isUnitDiscSelfMap_one_lt_bohrMajorant hr3 hr1
  have hnn : 0 ≤ 16 / (9 * Real.pi) * discSubdiskArea f r :=
    mul_nonneg (by positivity) (discSubdiskArea_nonneg f r)
  exact ⟨f, hf, by linarith⟩

/-- Sharpness of constant `16 / 9` in the first area-functional Bohr refinement at `r = 1 / 3`. -/
theorem exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_mul_discSubdiskArea_of_gt {lam : ℝ}
    (hlam : 16 / 9 < lam) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧
      1 < bohrMajorant f (1 / 3) + lam / Real.pi * discSubdiskArea f (1 / 3) := by
  let g : ℝ → ℝ := fun a ↦ 9 * lam * (1 + a) ^ 2 / (9 - a ^ 2) ^ 2 - 2 / (3 - a)
  refine exists_bohrExtremal_of_continuousAt_one (g := g)
    ((((continuous_const.mul ((continuous_const.add continuous_id).pow 2)).continuousAt).div
      (((continuous_const.sub (continuous_id.pow 2)).pow 2).continuousAt) (by norm_num)).sub
      (continuousAt_const.div (continuous_const.sub continuous_id).continuousAt (by norm_num)))
    (by dsimp [g]; linarith) fun a ha0 ha1 ha_abs hga ↦ ?_
  rw [bohrMajorant_bohrExtremal ⟨ha0.le, ha1⟩ (by norm_num) (by norm_num),
    show lam / Real.pi * discSubdiskArea (bohrExtremal a) (1 / 3) =
      lam * (discSubdiskArea (bohrExtremal a) (1 / 3) / Real.pi) by ring,
    discSubdiskArea_bohrExtremal_div_pi ha_abs (by norm_num) (by norm_num)]
  have h2 : 3 - a ≠ 0 := by linarith
  have h4 : 9 - a ^ 2 ≠ 0 := by nlinarith
  rw [show (1 - a ^ 2) * (1 / 3 : ℝ) / (1 - a * (1 / 3)) = (1 - a ^ 2) / (3 - a) by
      rw [div_eq_div_iff (by linarith) h2]; ring,
    show (1 / 3 : ℝ) ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * (1 / 3) ^ 2) ^ 2 =
      9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 by
      rw [div_eq_div_iff (by nlinarith) (pow_ne_zero 2 h4)]; ring]
  have hident : a + (1 - a ^ 2) / (3 - a) + lam * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) - 1 =
      (1 - a) ^ 2 * g a := by dsimp [g]; field_simp; ring
  linarith [mul_pos (sq_pos_of_pos (sub_pos.mpr ha1)) hga]

private lemma add_one_mul_quarter_pow_le_quarter (k : ℕ) :
    (k + 1 : ℝ) * (1 / 2 : ℝ) ^ (2 * (k + 1)) ≤ 1 / 4 := by
  have hnat : k + 1 ≤ 4 ^ k := by
    induction k with
    | zero => simp
    | succ m ih => exact (by omega : m + 1 + 1 ≤ 2 * (m + 1)).trans <|
        (Nat.mul_le_mul (by decide : 2 ≤ 4) ih).trans_eq (pow_succ' 4 m).symm
  rw [pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, pow_succ', ← mul_assoc,
    mul_comm (k + 1 : ℝ) (1 / 4), mul_assoc]
  refine mul_le_of_le_one_right (by norm_num) ?_
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast hnat)

private lemma tsum_natCast_mul_quarter_pow_succ :
    ∑' k : ℕ, (k : ℝ) * (1 / 4 : ℝ) ^ (k + 1) = 1 / 9 := by
  have hq : ‖(1 / 4 : ℝ)‖ < 1 := by norm_num
  have hs : Summable fun k : ℕ ↦ (k : ℝ) * (1 / 4 : ℝ) ^ (k + 1) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left (1 / 4 : ℝ)).congr fun k ↦ by
      rw [pow_one, pow_succ']; ring
  rw [hs.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add,
    show (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (k + 1 + 1)) =
      fun k : ℕ ↦ (1 / 16 : ℝ) * ((k + 1).choose 1 * (1 / 4 : ℝ) ^ k) from funext fun k ↦ by
        simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
        rw [pow_succ', pow_succ']; ring,
    tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one 1 hq]
  norm_num

/-- **Kayumov–Ponnusamy second area-functional Bohr refinement (with `‖f 0‖ ^ 2`)** for
`IsBoundedByOneOnDisc` on `0 ≤ r ≤ 1 / 2`. -/
theorem IsBoundedByOneOnDisc.norm_zero_sq_add_tail_add_nine_div_eight_pi_discSubdiskArea_le_one
    {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 1 / 2) :
    ‖f 0‖ ^ 2 + (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
      9 / (8 * Real.pi) * discSubdiskArea f r ≤ 1 := by
  have hmono_t : (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) ≤
      ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * (1 / 2) ^ (k + 1) :=
    (((summable_nat_add_iff 1).mpr
      (summable_norm_taylorCoeffAtZero_mul_pow hf.1 (by rw [abs_of_nonneg hr0]; linarith))
      ).tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr2 _) (norm_nonneg _))
      ((summable_nat_add_iff 1).mpr (summable_norm_taylorCoeffAtZero_mul_pow hf.1 (by norm_num))))
  have hmono_a : 9 / (8 * Real.pi) * discSubdiskArea f r ≤
      (9 / 8) * (discSubdiskArea f (1 / 2) / Real.pi) :=
    (mul_le_mul_of_nonneg_left (discSubdiskArea_mono hf.1 hr2 (by norm_num))
      (by positivity)).trans_eq (by ring)
  set x : ℝ := ‖f 0‖
  have hx0 : 0 ≤ x := norm_nonneg _
  rcases eq_or_lt_of_le (hf.norm_apply_zero_le_one : x ≤ 1) with hx1 | ha0
  · have hzero : ∀ k : ℕ, taylorCoeffAtZero f (k + 1) = 0 := fun k ↦
      hf.taylorCoeffAtZero_eq_zero_of_norm_zero_eq_one hx1 (by omega)
    have harea0 : discSubdiskArea f (1 / 2) / Real.pi = 0 := by
      rw [discSubdiskArea_div_pi_eq_tsum_succ hf.1 (by norm_num) (by norm_num)]; simp [hzero]
    have htail0 : (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * (1 / 2) ^ (k + 1)) = 0 := by
      simp [hzero]
    have hx_sq : x ^ 2 = 1 := by simp [x, hx1]
    linarith
  rcases le_or_gt x (1 / 2) with hx2 | hx2
  · have harea_le : discSubdiskArea f (1 / 2) / Real.pi ≤ (1 / 4) * (1 - x ^ 2) := by
      rw [discSubdiskArea_div_pi_eq_tsum_succ hf.1 (by norm_num) (by norm_num)]
      have htsum1 := (summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow hf.1
        (by norm_num : |(1 / 2 : ℝ)| < 1)).tsum_le_tsum (fun k ↦ by
          rw [show (k + 1 : ℝ) * ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * (1 / 2) ^ (2 * (k + 1)) =
            ((k + 1 : ℝ) * (1 / 2) ^ (2 * (k + 1))) * ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (add_one_mul_quarter_pow_le_quarter k) (sq_nonneg _))
        (((summable_nat_add_iff 1).mpr hf.summable_norm_taylorCoeffAtZero_sq).mul_left (1 / 4 : ℝ))
      rw [tsum_mul_left] at htsum1
      exact htsum1.trans (mul_le_mul_of_nonneg_left hf.tsum_norm_taylorCoeffAtZero_succ_sq_le
        (by norm_num))
    have htail_le := hf.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_sqrt
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [show ‖f 0‖ = x from rfl] at htail_le
    set t : ℝ := Real.sqrt (1 - x ^ 2)
    have ht_sq : t ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
    have hs34 : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
      rw [show (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [show (1 / 2 : ℝ) * t / Real.sqrt (1 - (1 / 2) ^ 2) = t / Real.sqrt 3 by
      rw [hs34, div_div_eq_mul_div]; ring] at htail_le
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by nlinarith)
    have hlin : 1 / Real.sqrt 3 ≤ 23 / 32 * t := by
      rw [← sq_le_sq₀ (by positivity) (by positivity), div_pow, one_pow,
        Real.sq_sqrt (by norm_num), mul_pow]
      nlinarith
    have hmul_t := mul_le_mul_of_nonneg_right hlin ht_pos.le
    rw [one_div_mul_eq_div, mul_assoc, ← sq] at hmul_t
    linarith
  · have htail_le := hf.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_of_le_norm_zero
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hx2.le
    rw [show ‖f 0‖ = x from rfl] at htail_le
    have hden2 : 0 < 2 - x := by linarith
    rw [show (1 / 2 : ℝ) * (1 - x ^ 2) / (1 - (1 / 2) * x) = (1 - x ^ 2) / (2 - x) by
      rw [div_eq_div_iff (by linarith) hden2.ne']; ring] at htail_le
    have harea_split : discSubdiskArea f (1 / 2) / Real.pi ≤
        (1 - x ^ 2) ^ 2 / (4 - x ^ 2) + (1 / 9) * (1 - x ^ 2) ^ 2 := by
      rw [discSubdiskArea_div_pi_eq_tsum_succ hf.1 (by norm_num) (by norm_num)]
      have hs1 := hf.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow
        (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      have hs2_dom : Summable fun k : ℕ ↦ (1 - x ^ 2) ^ 2 * ((k : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) := by
        have hq : ‖(1 / 4 : ℝ)‖ < 1 := by norm_num
        exact (((summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left (1 / 4 : ℝ)).mul_left
          ((1 - x ^ 2) ^ 2)).congr fun k ↦ by rw [pow_one, pow_succ']; ring
      have hterm2 : ∀ k : ℕ, (k : ℝ) * ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * (1 / 4 : ℝ) ^ (k + 1) ≤
          (1 - x ^ 2) ^ 2 * ((k : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) := fun k ↦ by
        rw [show (k : ℝ) * ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * (1 / 4) ^ (k + 1) =
          ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * ((k : ℝ) * (1 / 4) ^ (k + 1)) by ring]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hf.norm_taylorCoeffAtZero_le (by omega)) 2)
          (by positivity)
      have hs2 := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm2 hs2_dom
      rw [show (fun k : ℕ ↦
          (k + 1 : ℝ) * ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * (1 / 2 : ℝ) ^ (2 * (k + 1))) =
          fun k : ℕ ↦ ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * (1 / 4 : ℝ) ^ (k + 1) +
            (k : ℝ) * ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * (1 / 4 : ℝ) ^ (k + 1) from
        funext fun k ↦ by rw [pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; ring,
        hs1.tsum_add hs2]
      have hb1 : (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * (1 / 4 : ℝ) ^ (k + 1)) ≤
          (1 - x ^ 2) ^ 2 / (4 - x ^ 2) :=
        (hf.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le ha0 (u := 1 / 4)
          (by norm_num) (by norm_num)).trans_eq
          (by rw [div_eq_div_iff (by nlinarith) (by nlinarith)]; ring)
      have hb2 : (∑' k : ℕ, (k : ℝ) * ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * (1 / 4 : ℝ) ^ (k + 1)) ≤
          (1 / 9) * (1 - x ^ 2) ^ 2 :=
        (hs2.tsum_le_tsum hterm2 hs2_dom).trans_eq
          (by rw [tsum_mul_left, tsum_natCast_mul_quarter_pow_succ]; ring)
      linarith
    have hden4 : 0 < 4 - x ^ 2 := by nlinarith
    have hident : x ^ 2 + (1 - x ^ 2) / (2 - x) +
        (9 / 8) * ((1 - x ^ 2) ^ 2 / (4 - x ^ 2) + (1 / 9) * (1 - x ^ 2) ^ 2) - 1 =
        -((1 - x) ^ 4 * (1 + x) * (x + 3) / (8 * (4 - x ^ 2))) := by field_simp; ring
    have hnonpos : 0 ≤ (1 - x) ^ 4 * (1 + x) * (x + 3) / (8 * (4 - x ^ 2)) :=
      div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr ha0.le) 4) (by linarith))
        (by linarith)) (by positivity)
    linarith [mul_le_mul_of_nonneg_left harea_split (by norm_num : (0 : ℝ) ≤ 9 / 8)]

/-- **Kayumov–Ponnusamy second area-functional Bohr refinement (with `‖f 0‖ ^ 2`)** for
`IsUnitDiscSelfMap` on `0 ≤ r ≤ 1 / 2`. -/
theorem IsUnitDiscSelfMap.norm_zero_sq_add_tail_add_nine_div_eight_pi_discSubdiskArea_le_one
    {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 1 / 2) :
    ‖f 0‖ ^ 2 + (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
      9 / (8 * Real.pi) * discSubdiskArea f r ≤ 1 :=
  hf.isBoundedByOneOnDisc.norm_zero_sq_add_tail_add_nine_div_eight_pi_discSubdiskArea_le_one hr0 hr2

/-- Sharpness of radius `1 / 2` in the second area-functional Bohr refinement. -/
theorem exists_isUnitDiscSelfMap_one_lt_norm_zero_sq_add_tail_add_area {r : ℝ}
    (hr2 : 1 / 2 < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧
      1 < ‖f 0‖ ^ 2 + (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
        9 / (8 * Real.pi) * discSubdiskArea f r := by
  have hr0 : 0 < r := by linarith
  have hlt1 : (1 - r) / r < 1 := (div_lt_one hr0).mpr (by linarith)
  set a : ℝ := ((1 - r) / r + 1) / 2
  have ha0 : 0 < a := by have := div_pos (sub_pos.mpr hr1) hr0; dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha0.le]; exact ha1
  refine ⟨bohrExtremal a, isUnitDiscSelfMap_bohrExtremal ha_abs, ?_⟩
  rw [bohrExtremal_apply_zero, Complex.norm_of_nonneg ha0.le,
    tsum_norm_taylorCoeffAtZero_succ_mul_pow_bohrExtremal ⟨ha0.le, ha1⟩ hr0.le hr1]
  have hden : 0 < 1 - r * a := by nlinarith
  have hnum : 0 < (1 + a) * r - 1 := by
    linarith [(div_lt_iff₀ hr0).mp (by dsimp [a]; linarith : (1 - r) / r < a)]
  have hident : a ^ 2 + r * (1 - a ^ 2) / (1 - r * a) - 1 =
      (1 - a ^ 2) * ((1 + a) * r - 1) / (1 - r * a) := by
    apply mul_right_cancel₀ hden.ne'
    rw [sub_mul, add_mul, div_mul_cancel₀ _ hden.ne', div_mul_cancel₀ _ hden.ne']; ring
  linarith [div_pos (mul_pos (by nlinarith : 0 < 1 - a ^ 2) hnum) hden,
    mul_nonneg (by positivity : (0 : ℝ) ≤ 9 / (8 * Real.pi))
      (discSubdiskArea_nonneg (bohrExtremal a) r)]

/-- Sharpness of constant `9 / 8` in the second area-functional Bohr refinement at `r = 1 / 2`. -/
theorem exists_isUnitDiscSelfMap_one_lt_norm_zero_sq_add_tail_add_mul_area_of_gt {lam : ℝ}
    (hlam : 9 / 8 < lam) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧
      1 < ‖f 0‖ ^ 2 + (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * (1 / 2) ^ (k + 1)) +
        lam / Real.pi * discSubdiskArea f (1 / 2) := by
  let g : ℝ → ℝ := fun a ↦ 4 * lam * (1 + a) / (4 - a ^ 2) ^ 2 - 1 / (2 - a)
  refine exists_bohrExtremal_of_continuousAt_one (g := g)
    ((((continuous_const.mul (continuous_const.add continuous_id)).continuousAt).div
      (((continuous_const.sub (continuous_id.pow 2)).pow 2).continuousAt) (by norm_num)).sub
      (continuousAt_const.div (continuous_const.sub continuous_id).continuousAt (by norm_num)))
    (by dsimp [g]; linarith) fun a ha0 ha1 ha_abs hga ↦ ?_
  rw [bohrExtremal_apply_zero, Complex.norm_of_nonneg ha0.le,
    tsum_norm_taylorCoeffAtZero_succ_mul_pow_bohrExtremal ⟨ha0.le, ha1⟩ (by norm_num) (by norm_num),
    show lam / Real.pi * discSubdiskArea (bohrExtremal a) (1 / 2) =
      lam * (discSubdiskArea (bohrExtremal a) (1 / 2) / Real.pi) by ring,
    discSubdiskArea_bohrExtremal_div_pi ha_abs (by norm_num) (by norm_num)]
  have h2 : 2 - a ≠ 0 := by linarith
  have h4 : 4 - a ^ 2 ≠ 0 := by nlinarith
  rw [show (1 / 2 : ℝ) * (1 - a ^ 2) / (1 - (1 / 2) * a) = (1 - a ^ 2) / (2 - a) by
      rw [div_eq_div_iff (by linarith) h2]; ring,
    show (1 / 2 : ℝ) ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * (1 / 2) ^ 2) ^ 2 =
      4 * (1 - a ^ 2) ^ 2 / (4 - a ^ 2) ^ 2 by
      rw [div_eq_div_iff (by nlinarith) (pow_ne_zero 2 h4)]; ring]
  have hident : a ^ 2 + (1 - a ^ 2) / (2 - a) + lam * (4 * (1 - a ^ 2) ^ 2 / (4 - a ^ 2) ^ 2) - 1 =
      (1 - a ^ 2) * (1 - a) * g a := by dsimp [g]; field_simp; ring
  linarith [mul_pos (mul_pos (by nlinarith : 0 < 1 - a ^ 2) (sub_pos.mpr ha1)) hga]

/-- **Kayumov–Ponnusamy quadratic-coefficient Bohr refinement** for `IsBoundedByOneOnDisc` on
`0 ≤ r ≤ 1 / 3`. -/
theorem IsBoundedByOneOnDisc.norm_zero_add_tsum_add_half_sq_le_one {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 1 / 3) :
    ‖f 0‖ + (∑' j : ℕ, (‖taylorCoeffAtZero f (j + 1)‖ +
      1 / 2 * ‖taylorCoeffAtZero f (j + 1)‖ ^ 2) * r ^ (j + 1)) ≤ 1 := by
  have hs_lin_r : Summable fun j : ℕ ↦ ‖taylorCoeffAtZero f (j + 1)‖ * r ^ (j + 1) :=
    (summable_nat_add_iff 1).mpr
      (summable_norm_taylorCoeffAtZero_mul_pow hf.1 (by rw [abs_of_nonneg hr0]; linarith))
  have hs_sq_r : Summable fun j : ℕ ↦ 1 / 2 * (‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * r ^ (j + 1)) :=
    (hf.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow hr0 (by linarith)).mul_left (1 / 2)
  rw [show (fun j : ℕ ↦ (‖taylorCoeffAtZero f (j + 1)‖ +
        1 / 2 * ‖taylorCoeffAtZero f (j + 1)‖ ^ 2) * r ^ (j + 1)) =
      fun j : ℕ ↦ ‖taylorCoeffAtZero f (j + 1)‖ * r ^ (j + 1) +
        1 / 2 * (‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * r ^ (j + 1)) from funext fun j ↦ by ring,
    hs_lin_r.tsum_add hs_sq_r, tsum_mul_left]
  have hmono1 := hs_lin_r.tsum_le_tsum
    (fun j ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr3 _) (norm_nonneg _))
    ((summable_nat_add_iff 1).mpr (summable_norm_taylorCoeffAtZero_mul_pow hf.1 (by norm_num)))
  have hmono2 := (hf.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow hr0 (by linarith)).tsum_le_tsum
    (fun j ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr3 _) (sq_nonneg _))
    (hf.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow (by norm_num) (by norm_num))
  have hmaj_eq := bohrMajorant_eq_norm_zero_add_tsum hf.1 (by norm_num : |(1 / 3 : ℝ)| < 1)
  rcases eq_or_lt_of_le hf.norm_apply_zero_le_one with hx1 | ha0
  · have ht2 : (∑' j : ℕ, ‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * (1 / 3) ^ (j + 1)) = 0 := by
      simp [fun j : ℕ ↦
        hf.taylorCoeffAtZero_eq_zero_of_norm_zero_eq_one hx1 (k := j + 1) (by omega)]
    linarith [hf.bohrMajorant_le_one (by norm_num : (0 : ℝ) ≤ 1 / 3) le_rfl]
  have hsq_le : 1 / 2 * (∑' j : ℕ, ‖taylorCoeffAtZero f (j + 1)‖ ^ 2 * (1 / 3) ^ (j + 1)) ≤
      (1 - ‖f 0‖ ^ 2) ^ 2 / 4 := by
    refine (mul_le_mul_of_nonneg_left
      (hf.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le ha0 (u := 1 / 3)
        (by norm_num) (by norm_num)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
    have hf0_sq : ‖f 0‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha0.le
    have hden_pos : 0 < 1 - ‖f 0‖ ^ 2 * (1 / 3) := by linarith
    rw [mul_div_assoc', div_le_div_iff₀ hden_pos (by norm_num)]
    have h2 : (4 : ℝ) ≤ 6 * (1 - ‖f 0‖ ^ 2 * (1 / 3)) := by linarith
    nlinarith [sq_nonneg (1 - ‖f 0‖ ^ 2)]
  linarith [bohrMajorant_one_third_add_quarter_sq_le_one hf]

/-- **Kayumov–Ponnusamy quadratic-coefficient Bohr refinement** for `IsUnitDiscSelfMap` on
`0 ≤ r ≤ 1 / 3`. -/
theorem IsUnitDiscSelfMap.norm_zero_add_tsum_add_half_sq_le_one {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 1 / 3) :
    ‖f 0‖ + (∑' j : ℕ, (‖taylorCoeffAtZero f (j + 1)‖ +
      1 / 2 * ‖taylorCoeffAtZero f (j + 1)‖ ^ 2) * r ^ (j + 1)) ≤ 1 :=
  hf.isBoundedByOneOnDisc.norm_zero_add_tsum_add_half_sq_le_one hr0 hr3

/-- Sharpness of radius `1 / 3` in the quadratic-coefficient Bohr refinement. -/
theorem exists_isUnitDiscSelfMap_one_lt_norm_zero_add_tsum_add_half_sq {r : ℝ}
    (hr3 : 1 / 3 < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧
      1 < ‖f 0‖ + ∑' j : ℕ, (‖taylorCoeffAtZero f (j + 1)‖ +
        1 / 2 * ‖taylorCoeffAtZero f (j + 1)‖ ^ 2) * r ^ (j + 1) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨f, hf, hlt⟩ := exists_isUnitDiscSelfMap_one_lt_bohrMajorant hr3 hr1
  rw [bohrMajorant_eq_norm_zero_add_tsum hf.1 (by rw [abs_of_nonneg hr0.le]; exact hr1)] at hlt
  have hs1 : Summable fun j : ℕ ↦ ‖taylorCoeffAtZero f (j + 1)‖ * r ^ (j + 1) :=
    (summable_nat_add_iff 1).mpr
      (summable_norm_taylorCoeffAtZero_mul_pow hf.1 (by rw [abs_of_nonneg hr0.le]; exact hr1))
  have hs2 : Summable fun j : ℕ ↦
      (‖taylorCoeffAtZero f (j + 1)‖ + 1 / 2 * ‖taylorCoeffAtZero f (j + 1)‖ ^ 2) * r ^ (j + 1) :=
    (hs1.add ((hf.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow hr0.le hr1.le).mul_left
      (1 / 2))).congr fun j ↦ by ring
  exact ⟨f, hf, by linarith [hs1.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_right
    (by linarith [sq_nonneg ‖taylorCoeffAtZero f (j + 1)‖]) (pow_nonneg hr0.le _)) hs2]⟩

/-- Sharpness of constant `1 / 2` in the quadratic-coefficient Bohr refinement at `r = 1 / 3`. -/
theorem exists_isUnitDiscSelfMap_one_lt_norm_zero_add_tsum_add_mul_sq_of_gt {mu : ℝ}
    (hmu : 1 / 2 < mu) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧
      1 < ‖f 0‖ + ∑' j : ℕ, (‖taylorCoeffAtZero f (j + 1)‖ +
        mu * ‖taylorCoeffAtZero f (j + 1)‖ ^ 2) * (1 / 3) ^ (j + 1) := by
  let g : ℝ → ℝ := fun a ↦ mu * (1 + a) ^ 2 / (3 - a ^ 2) - 2 / (3 - a)
  refine exists_bohrExtremal_of_continuousAt_one (g := g)
    ((((continuous_const.mul ((continuous_const.add continuous_id).pow 2)).continuousAt).div
      ((continuous_const.sub (continuous_id.pow 2)).continuousAt) (by norm_num)).sub
      (continuousAt_const.div (continuous_const.sub continuous_id).continuousAt (by norm_num)))
    (by dsimp [g]; linarith) fun a ha0 ha1 ha_abs hga ↦ ?_
  have hf : IsUnitDiscSelfMap (bohrExtremal a) := isUnitDiscSelfMap_bohrExtremal ha_abs
  have hs1 : Summable fun j : ℕ ↦
      ‖taylorCoeffAtZero (bohrExtremal a) (j + 1)‖ * (1 / 3) ^ (j + 1) :=
    (summable_nat_add_iff 1).mpr (summable_norm_taylorCoeffAtZero_mul_pow hf.1 (by norm_num))
  have hs2 : Summable fun j : ℕ ↦
      mu * (‖taylorCoeffAtZero (bohrExtremal a) (j + 1)‖ ^ 2 * (1 / 3) ^ (j + 1)) :=
    (hf.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow (by norm_num) (by norm_num)).mul_left mu
  rw [bohrExtremal_apply_zero, Complex.norm_of_nonneg ha0.le,
    show (fun j : ℕ ↦ (‖taylorCoeffAtZero (bohrExtremal a) (j + 1)‖ +
        mu * ‖taylorCoeffAtZero (bohrExtremal a) (j + 1)‖ ^ 2) * (1 / 3) ^ (j + 1)) =
      fun j : ℕ ↦ ‖taylorCoeffAtZero (bohrExtremal a) (j + 1)‖ * (1 / 3) ^ (j + 1) +
        mu * (‖taylorCoeffAtZero (bohrExtremal a) (j + 1)‖ ^ 2 * (1 / 3) ^ (j + 1)) from
      funext fun j ↦ by ring,
    hs1.tsum_add hs2, tsum_mul_left,
    tsum_norm_taylorCoeffAtZero_succ_mul_pow_bohrExtremal ⟨ha0.le, ha1⟩ (by norm_num) (by norm_num),
    tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_bohrExtremal ha_abs (by norm_num) (by norm_num)]
  have h2 : 3 - a ≠ 0 := by linarith
  have h4 : 3 - a ^ 2 ≠ 0 := by nlinarith
  rw [show (1 / 3 : ℝ) * (1 - a ^ 2) / (1 - (1 / 3) * a) = (1 - a ^ 2) / (3 - a) by
      rw [div_eq_div_iff (by linarith) h2]; ring,
    show (1 / 3 : ℝ) * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * (1 / 3)) = (1 - a ^ 2) ^ 2 / (3 - a ^ 2) by
      rw [div_eq_div_iff (by nlinarith) h4]; ring]
  have hident : a + (1 - a ^ 2) / (3 - a) + mu * ((1 - a ^ 2) ^ 2 / (3 - a ^ 2)) - 1 =
      (1 - a) ^ 2 * g a := by dsimp [g]; field_simp; ring
  linarith [mul_pos (sq_pos_of_pos (sub_pos.mpr ha1)) hga]

/-- **Centered Schwarz–Pick distortion bound** for holomorphic unit-disc self-maps on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsUnitDiscSelfMap.norm_sub_apply_zero_le {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ‖f z - f 0‖ ≤ (1 - ‖f 0‖ ^ 2) * ‖z‖ / (1 - ‖z‖ * ‖f 0‖) := by
  have ha : ‖f 0‖ < 1 := hf.norm_apply_zero_lt_one
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let ω : ℂ → ℂ := fun w ↦ (f w - f 0) / (1 - conj (f 0) * f w)
  have hω : IsUnitDiscSelfMap ω :=
    ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha).comp hf.1 hf.2,
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha).comp hf.2⟩
  let ξ : ℂ := ω z
  have hξ_le : ‖ξ‖ ≤ ‖z‖ := by simpa [ξ, show ω 0 = 0 by simp [ω]] using hω.norm_apply_le hz
  have hden_ne : 1 + conj (f 0) * ξ ≠ 0 := by
    simpa [map_neg, neg_mul, sub_neg_eq_add] using
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hξ_le.trans_lt hz_lt).le
        (w := -f 0) (by simpa using ha)
  have hinv : (ξ + f 0) / (1 + conj (f 0) * ξ) = f z := by
    simpa [ξ, ω, map_neg, neg_mul, sub_neg_eq_add] using
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha (hf.2 hz)
  have hsub : f z - f 0 = ((1 - ‖f 0‖ ^ 2 : ℝ) : ℂ) * ξ / (1 + conj (f 0) * ξ) := by
    rw [← hinv, show ((1 - ‖f 0‖ ^ 2 : ℝ) : ℂ) = 1 - f 0 * conj (f 0) by
      rw [Complex.mul_conj', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]]
    apply mul_right_cancel₀ hden_ne
    rw [sub_mul, div_mul_cancel₀ _ hden_ne, div_mul_cancel₀ _ hden_ne]; ring
  have hden_ge : 1 - ‖ξ‖ * ‖f 0‖ ≤ ‖1 + conj (f 0) * ξ‖ := by
    simpa [norm_mul, norm_conj, mul_comm ‖f 0‖ ‖ξ‖, sub_neg_eq_add] using
      norm_sub_norm_le (1 : ℂ) (-conj (f 0) * ξ)
  have hden_pos : 0 < 1 - ‖z‖ * ‖f 0‖ :=
    sub_pos.mpr ((mul_le_of_le_one_right (norm_nonneg z) ha.le).trans_lt hz_lt)
  have hden_ξ_pos : 0 < 1 - ‖ξ‖ * ‖f 0‖ := by
    linarith [mul_le_mul_of_nonneg_right hξ_le (norm_nonneg (f 0))]
  have hc_nonneg : 0 ≤ 1 - ‖f 0‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) ha.le)
  rw [hsub, norm_div, norm_mul, Complex.norm_of_nonneg hc_nonneg]
  refine (div_le_div_of_nonneg_left (mul_nonneg hc_nonneg (norm_nonneg ξ)) hden_ξ_pos hden_ge
    ).trans ?_
  rw [div_le_div_iff₀ hden_ξ_pos hden_pos]
  nlinarith [mul_nonneg hc_nonneg (sub_nonneg.mpr hξ_le)]

/-- **Centered Schwarz–Pick distortion bound** for `IsBoundedByOneOnDisc` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsBoundedByOneOnDisc.norm_sub_apply_zero_le {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z - f 0‖ ≤ (1 - ‖f 0‖ ^ 2) * ‖z‖ / (1 - ‖z‖ * ‖f 0‖) := by
  rcases hf.isUnitDiscSelfMap_or_eqOn_const with hself | ⟨hf0, heq⟩
  · exact hself.norm_sub_apply_zero_le hz
  · rw [heq hz, Function.const_apply, hf0]; simp

/-- **Kayumov–Ponnusamy function-value Bohr refinement** for `IsBoundedByOneOnDisc` on
`‖z‖ ≤ 1 / 3`. -/
theorem IsBoundedByOneOnDisc.norm_sub_zero_sq_add_bohrMajorant_le_one {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    ‖f z - f 0‖ ^ 2 + bohrMajorant f ‖z‖ ≤ 1 := by
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  set x : ℝ := ‖f 0‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx1 : x ≤ 1 := hf.norm_apply_zero_le_one
  have hden_r : 0 < 1 - r * x :=
    sub_pos.mpr ((mul_le_of_le_one_right hr0 hx1).trans_lt (by linarith))
  have hsub_half : ‖f z - f 0‖ ≤ (1 - x ^ 2) / 2 := by
    refine (hf.norm_sub_apply_zero_le hz_ball).trans ?_
    change (1 - x ^ 2) * r / (1 - r * x) ≤ (1 - x ^ 2) / 2
    rw [div_le_div_iff₀ hden_r (by norm_num), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hr0 (sub_nonneg.mpr hx1)])
      (sub_nonneg.mpr (pow_le_one₀ hx0 hx1))
  have hsub_sq : ‖f z - f 0‖ ^ 2 ≤ (1 - x ^ 2) ^ 2 / 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) hsub_half 2).trans_eq (by ring)
  linarith [bohrMajorant_mono hf.1 hr0 hz (by norm_num),
    bohrMajorant_one_third_add_quarter_sq_le_one hf]

/-- **Kayumov–Ponnusamy function-value Bohr refinement** for `IsUnitDiscSelfMap` on `‖z‖ ≤ 1 / 3`.
-/
theorem IsUnitDiscSelfMap.norm_sub_zero_sq_add_bohrMajorant_le_one {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    ‖f z - f 0‖ ^ 2 + bohrMajorant f ‖z‖ ≤ 1 :=
  hf.isBoundedByOneOnDisc.norm_sub_zero_sq_add_bohrMajorant_le_one hz

/-- Sharpness of radius `1 / 3` in the function-value Bohr refinement. -/
theorem exists_isUnitDiscSelfMap_one_lt_norm_sub_zero_sq_add_bohrMajorant {z : ℂ}
    (hz3 : 1 / 3 < ‖z‖) (hz1 : z ∈ ball (0 : ℂ) 1) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧ 1 < ‖f z - f 0‖ ^ 2 + bohrMajorant f ‖z‖ := by
  obtain ⟨f, hf, hlt⟩ := exists_isUnitDiscSelfMap_one_lt_bohrMajorant hz3 (mem_ball_zero_iff.mp hz1)
  exact ⟨f, hf, by linarith [sq_nonneg ‖f z - f 0‖]⟩

/-- Sharpness of the unit weight on `‖f z - f 0‖ ^ 2` in the function-value Bohr refinement at
`z = 1 / 3`. -/
theorem exists_isUnitDiscSelfMap_one_lt_mul_norm_sub_zero_sq_add_bohrMajorant_of_gt {nu : ℝ}
    (hnu : 1 < nu) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧
      1 < nu * ‖f (1 / 3 : ℂ) - f 0‖ ^ 2 + bohrMajorant f ‖(1 / 3 : ℂ)‖ := by
  let g : ℝ → ℝ := fun a ↦ nu * (1 + a) ^ 2 / (3 - a) ^ 2 - 2 / (3 - a)
  refine exists_bohrExtremal_of_continuousAt_one (g := g)
    ((((continuous_const.mul ((continuous_const.add continuous_id).pow 2)).continuousAt).div
      (((continuous_const.sub continuous_id).pow 2).continuousAt) (by norm_num)).sub
      (continuousAt_const.div (continuous_const.sub continuous_id).continuousAt (by norm_num)))
    (by dsimp [g]; linarith) fun a ha0 ha1 _ hga ↦ ?_
  have hden_c : (1 : ℂ) - (a : ℂ) * (1 / 3) ≠ 0 := by
    simpa using (Complex.ofReal_ne_zero.mpr (by linarith) : ((1 - a * (1 / 3) : ℝ) : ℂ) ≠ 0)
  have h3a_c : (3 : ℂ) - (a : ℂ) ≠ 0 := by
    simpa using (Complex.ofReal_ne_zero.mpr (by linarith) : ((3 - a : ℝ) : ℂ) ≠ 0)
  have hsub_val : bohrExtremal a (1 / 3 : ℂ) - bohrExtremal a 0 =
      -((1 - a ^ 2 : ℝ) : ℂ) / ((3 - a : ℝ) : ℂ) := by
    rw [bohrExtremal_apply, bohrExtremal_apply_zero, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow, show ((3 - a : ℝ) : ℂ) = 3 - (a : ℂ) by push_cast; rfl]
    field_simp; ring
  have hsub_sq : ‖bohrExtremal a (1 / 3 : ℂ) - bohrExtremal a 0‖ ^ 2 =
      (1 - a ^ 2) ^ 2 / (3 - a) ^ 2 := by
    rw [hsub_val, norm_div, norm_neg, Complex.norm_of_nonneg (by nlinarith),
      Complex.norm_of_nonneg (by linarith), div_pow]
  have h2 : 3 - a ≠ 0 := by linarith
  rw [hsub_sq, show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num,
    bohrMajorant_bohrExtremal ⟨ha0.le, ha1⟩ (by norm_num) (by norm_num),
    show (1 - a ^ 2) * (1 / 3 : ℝ) / (1 - a * (1 / 3)) = (1 - a ^ 2) / (3 - a) by
      rw [div_eq_div_iff (by linarith) h2]; ring]
  have hident : nu * ((1 - a ^ 2) ^ 2 / (3 - a) ^ 2) + (a + (1 - a ^ 2) / (3 - a)) - 1 =
      (1 - a) ^ 2 * g a := by dsimp [g]; field_simp; ring
  linarith [mul_pos (sq_pos_of_pos (sub_pos.mpr ha1)) hga]

private lemma powered_bohr_algebra_identity {r x : ℝ} (h1 : 1 + r * x ≠ 0) (h3 : 1 - r * x ≠ 0) :
    (r + x) ^ 2 / (1 + r * x) ^ 2 + r ^ 2 * (1 - x ^ 2) ^ 2 / (1 - x ^ 2 * r ^ 2) - 1 =
      (1 - x ^ 2) * (2 * (r ^ 2 - 11 / 27) - (3 * (r * x) - 1) ^ 2 * (3 * (r * x) + 5) / 27) /
        ((1 - r * x) * (1 + r * x) ^ 2) := by
  rw [show 1 - x ^ 2 * r ^ 2 = (1 - r * x) * (1 + r * x) by ring]; field_simp; ring

/-- **Kayumov–Ponnusamy powered/quadratic Bohr inequality** for `IsBoundedByOneOnDisc` on
`‖z‖ ≤ Real.sqrt (11 / 27)`. -/
theorem IsBoundedByOneOnDisc.norm_sq_add_tsum_sq_le_one {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {z : ℂ} (hz : ‖z‖ ≤ Real.sqrt (11 / 27)) :
    ‖f z‖ ^ 2 + (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * ‖z‖ ^ (2 * (k + 1))) ≤ 1 := by
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr2_le : r ^ 2 ≤ 11 / 27 :=
    (pow_le_pow_left₀ hr0 hz 2).trans_eq (Real.sq_sqrt (by norm_num))
  have hr1 : r < 1 := by nlinarith
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr1
  rcases eq_or_lt_of_le hf.norm_apply_zero_le_one with hx1 | ha0
  · have htsum0 : (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) = 0 := by
      simp [fun k : ℕ ↦
        hf.taylorCoeffAtZero_eq_zero_of_norm_zero_eq_one hx1 (k := k + 1) (by omega)]
    have hfz_sq : ‖f z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hf.norm_le_one hz_ball)
    linarith
  set x : ℝ := ‖f 0‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hfz_sq : ‖f z‖ ^ 2 ≤ (r + x) ^ 2 / (1 + r * x) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hf.norm_apply_le hz_ball) 2).trans_eq (div_pow _ _ 2)
  have htsum_le : (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) ≤
      r ^ 2 * (1 - x ^ 2) ^ 2 / (1 - x ^ 2 * r ^ 2) := by
    rw [show (fun k : ℕ ↦ ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) =
        fun k : ℕ ↦ ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * (r ^ 2) ^ (k + 1) from
      funext fun k ↦ by rw [pow_mul]]
    exact hf.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le ha0 (sq_nonneg r) (by linarith)
  have h1 : 0 < 1 + r * x := by positivity
  have h3 : 0 < 1 - r * x := sub_pos.mpr ((mul_le_of_le_one_right hr0 ha0.le).trans_lt hr1)
  have hid := powered_bohr_algebra_identity h1.ne' h3.ne'
  have hnum_le : 2 * (r ^ 2 - 11 / 27) - (3 * (r * x) - 1) ^ 2 * (3 * (r * x) + 5) / 27 ≤ 0 := by
    have hnonneg : 0 ≤ (3 * (r * x) - 1) ^ 2 * (3 * (r * x) + 5) / 27 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (by norm_num)
    linarith
  linarith [div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (pow_le_one₀ (n := 2) hx0 ha0.le)) hnum_le)
    (by positivity : 0 ≤ (1 - r * x) * (1 + r * x) ^ 2)]

/-- **Kayumov–Ponnusamy powered/quadratic Bohr inequality** for `IsUnitDiscSelfMap` on
`‖z‖ ≤ Real.sqrt (11 / 27)`. -/
theorem IsUnitDiscSelfMap.norm_sq_add_tsum_sq_le_one {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f)
    {z : ℂ} (hz : ‖z‖ ≤ Real.sqrt (11 / 27)) :
    ‖f z‖ ^ 2 + (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * ‖z‖ ^ (2 * (k + 1))) ≤ 1 :=
  hf.isBoundedByOneOnDisc.norm_sq_add_tsum_sq_le_one hz

/-- Explicit sharpness of `Real.sqrt (11 / 27)` on `bohrExtremal (1 / (3 * r))` at `-(r : ℂ)` for
every `r ∈ (Real.sqrt (11 / 27), 1)`. -/
theorem one_lt_norm_bohrExtremal_neg_sq_add_tsum_sq {r : ℝ} (hr0 : Real.sqrt (11 / 27) < r)
    (hr1 : r < 1) :
    1 < ‖bohrExtremal (1 / (3 * r)) (-(r : ℂ))‖ ^ 2 +
      ∑' k : ℕ, ‖taylorCoeffAtZero (bohrExtremal (1 / (3 * r))) (k + 1)‖ ^ 2 *
        r ^ (2 * (k + 1)) := by
  have hr_pos : 0 < r := (Real.sqrt_pos.mpr (by norm_num)).trans hr0
  have hr2_gt : 11 / 27 < r ^ 2 := by
    have hsq := pow_lt_pow_left₀ hr0 (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by norm_num)] at hsq
  set a : ℝ := 1 / (3 * r)
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha0.le]; exact ha1
  have hra : r * a = 1 / 3 := by dsimp [a]; field_simp
  have hval : ‖bohrExtremal a (-(r : ℂ))‖ ^ 2 = (r + a) ^ 2 / (1 + r * a) ^ 2 := by
    rw [bohrExtremal_apply, show (a : ℂ) - -(r : ℂ) = ((r + a : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) - (a : ℂ) * -(r : ℂ) = ((1 + r * a : ℝ) : ℂ) by push_cast; ring,
      norm_div, Complex.norm_of_nonneg (by positivity), Complex.norm_of_nonneg (by positivity),
      div_pow]
  have htsum : (∑' k : ℕ, ‖taylorCoeffAtZero (bohrExtremal a) (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) =
      r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) := by
    rw [show (fun k : ℕ ↦ ‖taylorCoeffAtZero (bohrExtremal a) (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) =
        fun k : ℕ ↦ ‖taylorCoeffAtZero (bohrExtremal a) (k + 1)‖ ^ 2 * (r ^ 2) ^ (k + 1) from
      funext fun k ↦ by rw [pow_mul]]
    exact tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_bohrExtremal ha_abs (sq_nonneg r)
      (pow_lt_one₀ hr_pos.le hr1 two_ne_zero).le
  rw [hval, htsum]
  have hid := powered_bohr_algebra_identity (r := r) (x := a) (by linarith) (by linarith)
  have hpos : 0 < (1 - a ^ 2) *
      (2 * (r ^ 2 - 11 / 27) - (3 * (r * a) - 1) ^ 2 * (3 * (r * a) + 5) / 27) /
      ((1 - r * a) * (1 + r * a) ^ 2) := by
    rw [hra]; exact div_pos (mul_pos (by nlinarith) (by linarith)) (by norm_num)
  linarith

/-- **Sharpness of `Real.sqrt (11 / 27)` in the powered/quadratic Bohr inequality** for every
`z ∈ Metric.ball (0 : ℂ) 1` with `Real.sqrt (11 / 27) < ‖z‖`. -/
theorem exists_isUnitDiscSelfMap_one_lt_norm_sq_add_tsum_sq {z : ℂ}
    (hz0 : Real.sqrt (11 / 27) < ‖z‖) (hz1 : z ∈ ball (0 : ℂ) 1) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧
      1 < ‖f z‖ ^ 2 + ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * ‖z‖ ^ (2 * (k + 1)) := by
  set r : ℝ := ‖z‖
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz1
  have hr_pos : 0 < r := (Real.sqrt_pos.mpr (by norm_num)).trans hz0
  set u : ℂ := -(r : ℂ) / z
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, norm_neg, Complex.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
  have huz : u * z = -(r : ℂ) := div_mul_cancel₀ _ (norm_pos_iff.mp hr_pos)
  set a : ℝ := 1 / (3 * r)
  have ha_abs : |a| < 1 := by
    have hr2_gt : 11 / 27 < r ^ 2 := by
      have hsq := pow_lt_pow_left₀ hz0 (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by norm_num)] at hsq
    rw [abs_of_nonneg (by positivity)]; exact (div_lt_one (by positivity)).mpr (by nlinarith)
  have hba : IsUnitDiscSelfMap (bohrExtremal a) := isUnitDiscSelfMap_bohrExtremal ha_abs
  refine ⟨fun w ↦ bohrExtremal a (u * w), hba.comp_mul hu_norm.le, ?_⟩
  have hcoeff : ∀ k : ℕ, ‖taylorCoeffAtZero (fun w ↦ bohrExtremal a (u * w)) (k + 1)‖ =
      ‖taylorCoeffAtZero (bohrExtremal a) (k + 1)‖ := fun k ↦ by
    rw [taylorCoeffAtZero_comp_mul hba.1 hu_norm.le, norm_mul, norm_pow, hu_norm, one_pow, one_mul]
  simpa only [huz, hcoeff] using one_lt_norm_bohrExtremal_neg_sq_add_tsum_sq hz0 hr1

end RefinedBohr

end Complex
