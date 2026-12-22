/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PLaplaceCaccioppoli

import PaperLib.Geometry.Riemannian.LinearizedBochner
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Local `L^γ` Gradient Estimate on Three-Quarter Geodesic Balls

This module proves the initial Sobolev-boosted local `L^γ(B(o, 3R / 4))` gradient estimate for `C¹`
functions `w : M → ℝ` whose squared gradient norm `f = ‖∇w‖²` satisfies the normalized
divergence-form `p`-Bochner differential inequality on `{x ∈ B(o, R) | 0 < ‖∇w(x)‖²}` (`n ≥ 2`,
`Ric ≥ -(n - 1) κ g` with `κ ≥ 0`, `1 < p`, `3 / 2 ≤ α₀`, `0 < β`, `C₁ : ℝ`, `0 < R`). Specializing
`pLaplace_caccioppoli_saloffCoste_ball` at `t = t₀` with the radial cutoff power
`η = η₁ ^ (α₀ + p / 2 + t₀)` supported in `B(o, R)` and equal to `1` on `B(o, 3R / 4)`, splitting
the zero-order integral at `2 * pLaplaceMoserC5 n p α₀ * t₀² / (β * R²)`, and absorbing the
cutoff-gradient term via Hölder's and weighted Young's inequalities yields the local `L^γ` bound
with explicit constant `pLaplaceMoserC8 n p α₀ β = exp 4 * pLaplaceMoserC7 n p α₀ β`.

## Main declarations

* **Structural constants**: `RiemannianGeometry.pLaplaceMoserGamma` (`pLaplaceMoserGamma_def`,
  `pLaplaceMoserGamma_two`, `pLaplaceMoserGamma_of_three_le`, `pLaplaceMoserGamma_pos`,
  `two_lt_pLaplaceMoserGamma`), `RiemannianGeometry.pLaplaceMoserC6` (`pLaplaceMoserC6_def`,
  `pLaplaceMoserC6_pos`), `RiemannianGeometry.pLaplaceMoserC7` (`pLaplaceMoserC7_def`,
  `one_le_pLaplaceMoserC7`, `pLaplaceMoserC7_pos`), `RiemannianGeometry.pLaplaceMoserC8`
  (`pLaplaceMoserC8_def`, `pLaplaceMoserC8_pos`).
* **Analytic helper**: `RiemannianGeometry.rpow_three_div_le_exp_three`.
* **Main theorem**: `RiemannianGeometry.pLaplace_lp_gradient_ball`.

## References

* Jie He, Youde Wang, Guodong Wei, *Gradient estimate for solutions of the equation $\Delta_p
  v+av^{q}=0$ on a complete Riemannian manifold*, arXiv:2304.08238 (2023) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Metric Set TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace RiemannianGeometry

/-! ### 1. Structural constants for the local `L^γ` gradient estimate -/

section Constants

/-- Initial Sobolev-boosted Moser exponent
`(ν / (ν - 2)) * (α₀ + p / 2 + pLaplaceMoserBaseExp n p β C₁ κ R - 1)`,
where `ν = (saloffCosteDim n : ℝ)` (`4` when `n = 2`, `n` when `3 ≤ n`). -/
@[expose] def pLaplaceMoserGamma (n : ℕ) (p α₀ β C₁ κ R : ℝ) : ℝ :=
  let ν : ℝ := (saloffCosteDim n : ℝ)
  (ν / (ν - 2)) * (α₀ + p / 2 + pLaplaceMoserBaseExp n p β C₁ κ R - 1)

theorem pLaplaceMoserGamma_def (n : ℕ) (p α₀ β C₁ κ R : ℝ) :
    pLaplaceMoserGamma n p α₀ β C₁ κ R =
      ((saloffCosteDim n : ℝ) / ((saloffCosteDim n : ℝ) - 2)) *
        (α₀ + p / 2 + pLaplaceMoserBaseExp n p β C₁ κ R - 1) := rfl

@[simp, grind =] theorem pLaplaceMoserGamma_two (p α₀ β C₁ κ R : ℝ) :
    pLaplaceMoserGamma 2 p α₀ β C₁ κ R =
      2 * (α₀ + p / 2 + pLaplaceMoserBaseExp 2 p β C₁ κ R - 1) := by
  rw [pLaplaceMoserGamma_def, saloffCosteDim_two]; norm_num

/-- Formula for `pLaplaceMoserGamma` in dimensions `3 ≤ n`, where `saloffCosteDim n = n`. -/
theorem pLaplaceMoserGamma_of_three_le {n : ℕ} (hn : 3 ≤ n) (p α₀ β C₁ κ R : ℝ) :
    pLaplaceMoserGamma n p α₀ β C₁ κ R =
      ((n : ℝ) / ((n : ℝ) - 2)) * (α₀ + p / 2 + pLaplaceMoserBaseExp n p β C₁ κ R - 1) := by
  rw [pLaplaceMoserGamma_def, saloffCosteDim_of_three_le hn]

/-- Strict lower bound `2 < pLaplaceMoserGamma n p α₀ β C₁ κ R` for `2 ≤ n`, `1 < p`,
`3 / 2 ≤ α₀`, and `0 ≤ R`. -/
theorem two_lt_pLaplaceMoserGamma {n : ℕ} {p α₀ β C₁ κ R : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hR : 0 ≤ R) :
    2 < pLaplaceMoserGamma n p α₀ β C₁ κ R := by
  have hν : (3 : ℝ) ≤ (saloffCosteDim n : ℝ) := by exact_mod_cast three_le_saloffCosteDim hn
  have ht₀ := two_le_pLaplaceMoserBaseExp (n := n) (p := p) (β := β) (C₁ := C₁) (κ := κ) hR
  have hdiv : 1 < (saloffCosteDim n : ℝ) / ((saloffCosteDim n : ℝ) - 2) :=
    (one_lt_div (by linarith)).mpr (by linarith)
  rw [pLaplaceMoserGamma_def]; nlinarith

/-- Positivity of `pLaplaceMoserGamma n p α₀ β C₁ κ R` for `2 ≤ n`, `1 < p`, `3 / 2 ≤ α₀`, and
`0 ≤ R`. -/
theorem pLaplaceMoserGamma_pos {n : ℕ} {p α₀ β C₁ κ R : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hR : 0 ≤ R) :
    0 < pLaplaceMoserGamma n p α₀ β C₁ κ R :=
  zero_lt_two.trans (two_lt_pLaplaceMoserGamma hn hp hα₀ hR)

/-- Scaled cutoff-gradient constant `64 * pLaplaceMoserC4 p * (α₀ + p / 2 + 1) ^ 2`. -/
@[expose] def pLaplaceMoserC6 (p α₀ : ℝ) : ℝ :=
  64 * pLaplaceMoserC4 p * (α₀ + p / 2 + 1) ^ 2

theorem pLaplaceMoserC6_def (p α₀ : ℝ) :
    pLaplaceMoserC6 p α₀ = 64 * pLaplaceMoserC4 p * (α₀ + p / 2 + 1) ^ 2 := rfl

/-- Positivity of `pLaplaceMoserC6 p α₀` for `1 < p` and `3 / 2 ≤ α₀`. -/
theorem pLaplaceMoserC6_pos {p α₀ : ℝ} (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) :
    0 < pLaplaceMoserC6 p α₀ := by
  rw [pLaplaceMoserC6_def]
  have := pLaplaceMoserC4_pos hp; have : 0 < α₀ + p / 2 + 1 := by linarith
  positivity

/-- Combined polynomial base constant
`(2 * (pLaplaceMoserC5 n p α₀ + pLaplaceMoserC6 p α₀) / pLaplaceMoserC3 p α₀ + 1) *`
`(2 * (pLaplaceMoserC5 n p α₀ + pLaplaceMoserC6 p α₀) / β + 1)`. -/
@[expose] def pLaplaceMoserC7 (n : ℕ) (p α₀ β : ℝ) : ℝ :=
  (2 * (pLaplaceMoserC5 n p α₀ + pLaplaceMoserC6 p α₀) / pLaplaceMoserC3 p α₀ + 1) *
    (2 * (pLaplaceMoserC5 n p α₀ + pLaplaceMoserC6 p α₀) / β + 1)

theorem pLaplaceMoserC7_def (n : ℕ) (p α₀ β : ℝ) :
    pLaplaceMoserC7 n p α₀ β =
      (2 * (pLaplaceMoserC5 n p α₀ + pLaplaceMoserC6 p α₀) / pLaplaceMoserC3 p α₀ + 1) *
        (2 * (pLaplaceMoserC5 n p α₀ + pLaplaceMoserC6 p α₀) / β + 1) := rfl

/-- Lower bound `1 ≤ pLaplaceMoserC7 n p α₀ β` for `2 ≤ n`, `1 < p`, `3 / 2 ≤ α₀`, and `0 < β`. -/
theorem one_le_pLaplaceMoserC7 {n : ℕ} {p α₀ β : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hβ : 0 < β) :
    1 ≤ pLaplaceMoserC7 n p α₀ β := by
  have hC₃ := pLaplaceMoserC3_pos hp hα₀; have hC₅ := pLaplaceMoserC5_pos hn hp hα₀
  have hC₆ := pLaplaceMoserC6_pos hp hα₀; rw [pLaplaceMoserC7_def]
  exact one_le_mul_of_one_le_of_one_le
    (by linarith [div_nonneg (mul_nonneg zero_le_two (add_pos hC₅ hC₆).le) hC₃.le])
    (by linarith [div_nonneg (mul_nonneg zero_le_two (add_pos hC₅ hC₆).le) hβ.le])

/-- Positivity of `pLaplaceMoserC7 n p α₀ β` for `2 ≤ n`, `1 < p`, `3 / 2 ≤ α₀`, and `0 < β`. -/
theorem pLaplaceMoserC7_pos {n : ℕ} {p α₀ β : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hβ : 0 < β) :
    0 < pLaplaceMoserC7 n p α₀ β :=
  zero_lt_one.trans_le (one_le_pLaplaceMoserC7 hn hp hα₀ hβ)

/-- Local `L^γ` gradient constant `Real.exp 4 * pLaplaceMoserC7 n p α₀ β` on three-quarter
geodesic balls. -/
@[expose] def pLaplaceMoserC8 (n : ℕ) (p α₀ β : ℝ) : ℝ :=
  Real.exp 4 * pLaplaceMoserC7 n p α₀ β

theorem pLaplaceMoserC8_def (n : ℕ) (p α₀ β : ℝ) :
    pLaplaceMoserC8 n p α₀ β = Real.exp 4 * pLaplaceMoserC7 n p α₀ β := rfl

/-- Positivity of `pLaplaceMoserC8 n p α₀ β` for `2 ≤ n`, `1 < p`, `3 / 2 ≤ α₀`, and `0 < β`. -/
theorem pLaplaceMoserC8_pos {n : ℕ} {p α₀ β : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hβ : 0 < β) :
    0 < pLaplaceMoserC8 n p α₀ β :=
  mul_pos (Real.exp_pos 4) (pLaplaceMoserC7_pos hn hp hα₀ hβ)

end Constants

/-! ### 2. Analytic, measure, and cutoff-power helpers -/

section LpHelpers

/-- Elementary real-power bound `x ^ (3 / x) ≤ Real.exp 3` for all `1 ≤ x`. -/
theorem rpow_three_div_le_exp_three {x : ℝ} (hx : 1 ≤ x) :
    x ^ ((3 : ℝ) / x) ≤ Real.exp 3 := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  rw [Real.rpow_def_of_pos hx_pos]; apply Real.exp_le_exp.mpr
  have hlog : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
  exact (mul_le_mul_of_nonneg_right hlog (by positivity)).trans_eq (by field_simp [hx_pos.ne'])

private lemma memLp_of_continuousOn_compact_support {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {U K : Set M} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hμU : μ U < ⊤) {F : M → ℝ}
    (hF : ContinuousOn F U) (hF0 : ∀ x ∈ U \ K, F x = 0) (p : ℝ≥0∞) :
    MemLp F p (μ.restrict U) := by
  have hbdd : ∃ C : ℝ, ∀ x ∈ U, |F x| ≤ C := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, fun x hx ↦ by simp [hF0 x ⟨hx, notMem_empty x⟩]⟩
    · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne (hF.norm.mono hKU)
      refine ⟨max ‖F x₀‖ 0, fun x hx ↦ ?_⟩
      by_cases hxK : x ∈ K
      · exact (hx₀ hxK).trans (le_max_left _ _)
      · simp [hF0 x ⟨hx, hxK⟩]
  obtain ⟨C, hC⟩ := hbdd
  have : IsFiniteMeasure (μ.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact hμU⟩
  exact memLp_of_bounded (a := -C) (b := C)
    (ae_restrict_of_forall_mem hU.measurableSet fun x hx ↦ abs_le.mp (hC x hx))
    (hF.aestronglyMeasurable hU.measurableSet) p

private lemma rpow_posPart_mgradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {η₁ : M → ℝ} (hη₁ : ContMDiff I 𝓘(ℝ) 1 η₁) (hη₁_nn : ∀ x, 0 ≤ η₁ x)
    {q : ℝ} (hq : 1 < q) :
    ContMDiff I 𝓘(ℝ) 1 (fun y ↦ η₁ y ^ q) ∧
      ∀ x, mgradient I (fun y ↦ η₁ y ^ q) x = (q * η₁ x ^ (q - 1)) • mgradient I η₁ x := by
  have heq : (fun y ↦ η₁ y ^ q) = fun y ↦ (max (η₁ y - 0) 0) ^ q := by
    ext y; simp [max_eq_left (hη₁_nn y)]
  refine ⟨by rw [heq]; exact (contDiff_posPartRpow 0 hq).contMDiff.comp hη₁, fun x ↦ ?_⟩
  have hd : HasDerivAt (fun s : ℝ ↦ (max (s - 0) 0) ^ q) (q * η₁ x ^ (q - 1)) (η₁ x) := by
    simpa [sub_zero, max_eq_left (hη₁_nn x)] using hasDerivAt_posPartRpow (ε := 0) (s := η₁ x) hq
  rw [heq]; exact mgradient_comp_hasDerivAt hd ((hη₁ x).mdifferentiableAt one_ne_zero)

private lemma threshold_split_integral_le {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [BorelSpace M] {μ : Measure M} {U : Set M} (hU : IsOpen U) (hμU : μ U < ⊤)
    {f η : M → ℝ} (hf_cont : ContinuousOn f U) (hf_nn : ∀ x, 0 ≤ f x)
    (hη_nn : ∀ x, 0 ≤ η x) (hη_le1 : ∀ x, η x ≤ 1)
    {A₀ β q₀ : ℝ} (hA₀ : 0 < A₀) (hβ : 0 < β) (hq₀ : 1 < q₀)
    (hFq₀ : IntegrableOn (fun x ↦ f x ^ q₀ * η x ^ 2) U μ)
    (hFq₀1 : IntegrableOn (fun x ↦ f x ^ (q₀ - 1) * η x ^ 2) U μ) :
    A₀ * ∫ x in U, f x ^ (q₀ - 1) * η x ^ 2 ∂μ ≤
      (β / 2) * ∫ x in U, f x ^ q₀ * η x ^ 2 ∂μ +
        A₀ * (2 * A₀ / β) ^ (q₀ - 1) * μ.real U := by
  set thr : ℝ := 2 * A₀ / β
  have hthr_pos : 0 < thr := by positivity
  have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
  set Ω₁ : Set M := {x ∈ U | thr < f x}
  set Ω₂ : Set M := U \ Ω₁
  have hΩ₁_open : IsOpen Ω₁ := hf_cont.isOpen_inter_preimage hU isOpen_Ioi
  have hΩ₁_sub : Ω₁ ⊆ U := fun _ hx ↦ hx.1
  have hΩ₂_sub : Ω₂ ⊆ U := Set.sdiff_subset
  have hadd : ∫ x in U, f x ^ (q₀ - 1) * η x ^ 2 ∂μ =
      ∫ x in Ω₁, f x ^ (q₀ - 1) * η x ^ 2 ∂μ + ∫ x in Ω₂, f x ^ (q₀ - 1) * η x ^ 2 ∂μ := by
    conv_lhs => rw [(Set.union_sdiff_cancel hΩ₁_sub).symm]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ hx hnx ↦ hnx.2 hx)
      (hU.measurableSet.diff hΩ₁_open.measurableSet)
      (hFq₀1.mono_set hΩ₁_sub) (hFq₀1.mono_set hΩ₂_sub)
  have hΩ₁_le : A₀ * ∫ x in Ω₁, f x ^ (q₀ - 1) * η x ^ 2 ∂μ ≤
      (β / 2) * ∫ x in U, f x ^ q₀ * η x ^ 2 ∂μ := by
    have hpt₁ : ∀ x ∈ Ω₁, A₀ * (f x ^ (q₀ - 1) * η x ^ 2) ≤
        (β / 2) * (f x ^ q₀ * η x ^ 2) := fun x hx ↦ by
      have hfx_pos : 0 < f x := hthr_pos.trans hx.2
      have hcoeff : A₀ ≤ (β / 2) * f x := by
        have h1 : 2 * A₀ < β * f x := by
          calc 2 * A₀ = thr * β := by dsimp only [thr]; field_simp [hβ.ne']
            _ < f x * β := mul_lt_mul_of_pos_right hx.2 hβ
            _ = β * f x := mul_comm _ _
        linarith
      have hfq : f x ^ (q₀ - 1) * f x = f x ^ q₀ := by
        rw [← Real.rpow_add_one hfx_pos.ne']; congr 1; ring
      calc A₀ * (f x ^ (q₀ - 1) * η x ^ 2)
          ≤ ((β / 2) * f x) * (f x ^ (q₀ - 1) * η x ^ 2) :=
            mul_le_mul_of_nonneg_right hcoeff
              (mul_nonneg (Real.rpow_nonneg hfx_pos.le _) (sq_nonneg _))
        _ = (β / 2) * ((f x ^ (q₀ - 1) * f x) * η x ^ 2) := by ring
        _ = (β / 2) * (f x ^ q₀ * η x ^ 2) := by rw [hfq]
    have h1 := setIntegral_mono_on ((hFq₀1.mono_set hΩ₁_sub).const_mul A₀)
      ((hFq₀.mono_set hΩ₁_sub).const_mul (β / 2)) hΩ₁_open.measurableSet hpt₁
    have h2 := setIntegral_mono_set (hFq₀.const_mul (β / 2))
      (ae_of_all _ fun x ↦ mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg (hf_nn x) _) (sq_nonneg _)))
      (Eventually.of_forall hΩ₁_sub)
    simp only [integral_const_mul] at h1 h2; exact h1.trans h2
  have hΩ₂_le : ∫ x in Ω₂, f x ^ (q₀ - 1) * η x ^ 2 ∂μ ≤ thr ^ (q₀ - 1) * μ.real U := by
    have hpt₂ : ∀ x ∈ Ω₂, f x ^ (q₀ - 1) * η x ^ 2 ≤ thr ^ (q₀ - 1) := fun x hx ↦ by
      have hfx_le : f x ≤ thr := not_lt.mp fun hlt ↦ hx.2 ⟨hx.1, hlt⟩
      have h2 : η x ^ 2 ≤ 1 := by have := pow_le_pow_left₀ (hη_nn x) (hη_le1 x) 2; linarith
      exact (mul_le_mul (Real.rpow_le_rpow (hf_nn x) hfx_le hq₀_sub.le) h2 (sq_nonneg _)
        (Real.rpow_nonneg hthr_pos.le _)).trans (mul_one _).le
    have h1 := setIntegral_mono_on (hFq₀1.mono_set hΩ₂_sub)
      (integrableOn_const (hs := ((measure_mono hΩ₂_sub).trans_lt hμU).ne))
      (hU.measurableSet.diff hΩ₁_open.measurableSet) hpt₂
    rw [setIntegral_const, smul_eq_mul] at h1
    have hμ_le : μ.real Ω₂ * thr ^ (q₀ - 1) ≤ thr ^ (q₀ - 1) * μ.real U := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left
        (measureReal_mono hΩ₂_sub hμU.ne) (Real.rpow_nonneg hthr_pos.le (q₀ - 1))
    exact h1.trans hμ_le
  have hΩ₂_scaled : A₀ * ∫ x in Ω₂, f x ^ (q₀ - 1) * η x ^ 2 ∂μ ≤
      A₀ * thr ^ (q₀ - 1) * μ.real U := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hΩ₂_le hA₀.le
  rw [hadd, mul_add]; exact add_le_add hΩ₁_le hΩ₂_scaled

private lemma holder_young_cutoff_integral_le {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [BorelSpace M] {μ : Measure M} {U K : Set M} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hμU : μ U < ⊤) (hV_pos : 0 < μ.real U)
    {f η : M → ℝ} (hf_cont : ContinuousOn f U) (hf_nn : ∀ x, 0 ≤ f x)
    (hη_cont : ContinuousOn η U) (hη_nn : ∀ x, 0 ≤ η x) (hη0 : ∀ x ∈ U \ K, η x = 0)
    {B₀ β q₀ : ℝ} (hB₀ : 0 < B₀) (hβ : 0 < β) (hq₀ : 1 < q₀) :
    B₀ * ∫ x in U, f x ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀) ∂μ ≤
      (β / 2) * ∫ x in U, f x ^ q₀ * η x ^ 2 ∂μ +
        B₀ * (2 * B₀ / β) ^ (q₀ - 1) * μ.real U := by
  have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀
  set V := μ.real U
  have hholder : ∫ x in U, f x ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀) ∂μ ≤
      (∫ x in U, f x ^ q₀ * η x ^ 2 ∂μ) ^ ((q₀ - 1) / q₀) * V ^ (1 / q₀) := by
    set pH : ℝ := q₀ / (q₀ - 1)
    have hpq : pH.HolderConjugate q₀ := Real.holderConjugate_iff.mpr
      ⟨(one_lt_div hq₀_sub).mpr (by linarith), by
        dsimp only [pH]; rw [inv_div, ← one_div, ← add_div, sub_add_cancel, div_self hq₀_pos.ne']⟩
    have hF₁ : MemLp (fun x ↦ f x ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀))
        (ENNReal.ofReal pH) (μ.restrict U) :=
      memLp_of_continuousOn_compact_support hU hK hKU hμU
        ((hf_cont.rpow_const fun _ _ ↦ Or.inr hq₀_sub.le).mul
          (hη_cont.rpow_const fun _ _ ↦ Or.inr (by positivity)))
        (fun x hx ↦ by
          dsimp only [Pi.mul_apply]
          rw [hη0 x hx, Real.zero_rpow (by positivity : 2 * (q₀ - 1) / q₀ ≠ 0), mul_zero]) _
    have : IsFiniteMeasure (μ.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact hμU⟩
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (ae_of_all _ fun x ↦ mul_nonneg (Real.rpow_nonneg (hf_nn x) _)
        (Real.rpow_nonneg (hη_nn x) _))
      (ae_of_all _ fun _ ↦ zero_le_one) hF₁ (memLp_const (1 : ℝ))
    have hpow_eq : ∀ x, (f x ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀)) ^ pH =
        f x ^ q₀ * η x ^ 2 := fun x ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg (hf_nn x) _) (Real.rpow_nonneg (hη_nn x) _),
        ← Real.rpow_mul (hf_nn x), ← Real.rpow_mul (hη_nn x), ← Real.rpow_natCast (η x) 2]
      congr 2
      · dsimp only [pH]; rw [mul_div_cancel₀ _ hq₀_sub.ne']
      · push_cast; dsimp only [pH]
        rw [div_mul_div_comm, mul_comm (2 * (q₀ - 1)) q₀, mul_div_mul_left _ _ hq₀_pos.ne']
        exact mul_div_cancel_right₀ 2 hq₀_sub.ne'
    have hV_eq : ∫ _ in U, (1 : ℝ) ^ q₀ ∂μ = V := by simp [Real.one_rpow, smul_eq_mul, V]
    have h1pH : 1 / pH = (q₀ - 1) / q₀ := by dsimp only [pH]; rw [one_div_div]
    simpa only [mul_one, hpow_eq, hV_eq, h1pH] using hhold
  set A := ∫ x in U, f x ^ q₀ * η x ^ 2 ∂μ; set K := 2 * B₀ / β
  have hA_nn : 0 ≤ A := setIntegral_nonneg hU.measurableSet fun x _ ↦
    mul_nonneg (Real.rpow_nonneg (hf_nn x) _) (sq_nonneg _)
  have hK_pos : 0 < K := by positivity
  have hy := young_rpow_one_sub (mul_nonneg (by positivity : 0 ≤ β / 2) hA_nn)
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hK_pos.le q₀) (by positivity : 0 ≤ β / 2))
      hV_pos.le) (div_pos hq₀_sub hq₀_pos) ((div_lt_one hq₀_pos).mpr (by linarith))
  rw [show 1 - (q₀ - 1) / q₀ = 1 / q₀ by field_simp [hq₀_pos.ne']; ring] at hy
  have hprod_id : ((β / 2) * A) ^ ((q₀ - 1) / q₀) * ((K ^ q₀ * (β / 2)) * V) ^ (1 / q₀) =
      B₀ * A ^ ((q₀ - 1) / q₀) * V ^ (1 / q₀) := by
    rw [Real.mul_rpow (by positivity) hA_nn,
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hK_pos.le _) (by positivity)) hV_pos.le,
      Real.mul_rpow (Real.rpow_nonneg hK_pos.le _) (by positivity),
      ← Real.rpow_mul hK_pos.le, show q₀ * (1 / q₀) = 1 by field_simp [hq₀_pos.ne'], Real.rpow_one]
    have hβ_pow : (β / 2) ^ ((q₀ - 1) / q₀) * (β / 2) ^ (1 / q₀) = β / 2 := by
      rw [← Real.rpow_add (by positivity : 0 < β / 2),
        show (q₀ - 1) / q₀ + 1 / q₀ = 1 by field_simp [hq₀_pos.ne']; ring, Real.rpow_one]
    calc (β / 2) ^ ((q₀ - 1) / q₀) * A ^ ((q₀ - 1) / q₀) * (K * (β / 2) ^ (1 / q₀) * V ^ (1 / q₀))
        = ((β / 2) ^ ((q₀ - 1) / q₀) * (β / 2) ^ (1 / q₀)) * K *
            A ^ ((q₀ - 1) / q₀) * V ^ (1 / q₀) := by ring
      _ = (β / 2) * K * A ^ ((q₀ - 1) / q₀) * V ^ (1 / q₀) := by rw [hβ_pow]
      _ = B₀ * A ^ ((q₀ - 1) / q₀) * V ^ (1 / q₀) := by dsimp only [K]; field_simp [hβ.ne']
  have hrhs_id : (β / 2) * A + K ^ q₀ * (β / 2) * V = (β / 2) * A + B₀ * K ^ (q₀ - 1) * V := by
    have hKq : K ^ q₀ = K * K ^ (q₀ - 1) := by
      conv_lhs => rw [show q₀ = 1 + (q₀ - 1) by ring]
      rw [Real.rpow_add hK_pos, Real.rpow_one]
    have hβK : (β / 2) * K = B₀ := by dsimp only [K]; field_simp [hβ.ne']
    rw [hKq]
    calc (β / 2) * A + K * K ^ (q₀ - 1) * (β / 2) * V
        = (β / 2) * A + ((β / 2) * K) * K ^ (q₀ - 1) * V := by ring
      _ = (β / 2) * A + B₀ * K ^ (q₀ - 1) * V := by rw [hβK]
  rw [hprod_id, hrhs_id] at hy
  have hstep : B₀ * ∫ x in U, f x ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀) ∂μ ≤
      B₀ * A ^ ((q₀ - 1) / q₀) * V ^ (1 / q₀) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hholder hB₀.le
  exact hstep.trans hy

private lemma pLaplaceMoserC7_bound_helper {n : ℕ} {p α₀ β R t₀ q₀ : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hβ : 0 < β) (hR : 0 < R)
    (ht₀ : 2 ≤ t₀) (hq₀ : 2 < q₀) :
    let thr : ℝ := 2 * (pLaplaceMoserC5 n p α₀ * t₀ ^ 2 / R ^ 2) / β
    let K : ℝ := 2 * (pLaplaceMoserC6 p α₀ * t₀ / R ^ 2) / β
    (t₀ / pLaplaceMoserC3 p α₀) * R ^ 2 *
        ((pLaplaceMoserC5 n p α₀ * t₀ ^ 2 / R ^ 2) * thr ^ (q₀ - 1) +
          (pLaplaceMoserC6 p α₀ * t₀ / R ^ 2) * K ^ (q₀ - 1)) ≤
      pLaplaceMoserC7 n p α₀ β ^ (q₀ - 1) * t₀ ^ 3 * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1) := by
  intro thr K; have hq₀_sub : 0 < q₀ - 1 := by linarith
  set C₃ := pLaplaceMoserC3 p α₀; set C₅ := pLaplaceMoserC5 n p α₀; set C₆ := pLaplaceMoserC6 p α₀
  have hC₃ : 0 < C₃ := pLaplaceMoserC3_pos hp hα₀
  have hC₅ : 0 < C₅ := pLaplaceMoserC5_pos hn hp hα₀
  have hC₆ : 0 < C₆ := pLaplaceMoserC6_pos hp hα₀
  set A₀ := 2 * (C₅ + C₆) / C₃ + 1; set B₀ := 2 * (C₅ + C₆) / β + 1
  have hA₀_ge1 : 1 ≤ A₀ := by
    dsimp only [A₀]; linarith [div_nonneg (mul_nonneg zero_le_two (add_pos hC₅ hC₆).le) hC₃.le]
  have hB₀_ge1 : 1 ≤ B₀ := by
    dsimp only [B₀]; linarith [div_nonneg (mul_nonneg zero_le_two (add_pos hC₅ hC₆).le) hβ.le]
  have hA₀_pow : A₀ ≤ A₀ ^ (q₀ - 1) := by
    conv_lhs => rw [← Real.rpow_one A₀]
    exact Real.rpow_le_rpow_of_exponent_le hA₀_ge1 (by linarith)
  have hthr_le : thr ≤ B₀ * (t₀ ^ 2 / R ^ 2) := by
    have h1 : 2 * C₅ / β ≤ B₀ := by
      dsimp only [B₀]; have : 0 ≤ 2 * C₆ / β := by positivity
      linarith [show 2 * (C₅ + C₆) / β = 2 * C₅ / β + 2 * C₆ / β by ring]
    exact (by dsimp only [thr, C₅]; ring : thr = _).trans_le
      (mul_le_mul_of_nonneg_right h1 (by positivity))
  have hK_le : K ≤ B₀ * (t₀ ^ 2 / R ^ 2) := by
    have h1 : 2 * C₆ / β ≤ B₀ := by
      dsimp only [B₀]; have : 0 ≤ 2 * C₅ / β := by positivity
      linarith [show 2 * (C₅ + C₆) / β = 2 * C₅ / β + 2 * C₆ / β by ring]
    exact (by dsimp only [K, C₆]; ring : K = (2 * C₆ / β) * (t₀ / R ^ 2)).trans_le
      (mul_le_mul h1 (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg R))
        (by positivity) (zero_le_one.trans hB₀_ge1))
  have hthr_pow : thr ^ (q₀ - 1) ≤ B₀ ^ (q₀ - 1) * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1) := by
    rw [← Real.mul_rpow (zero_le_one.trans hB₀_ge1) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hthr_le hq₀_sub.le
  have hK_pow : K ^ (q₀ - 1) ≤ B₀ ^ (q₀ - 1) * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1) := by
    rw [← Real.mul_rpow (zero_le_one.trans hB₀_ge1) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hK_le hq₀_sub.le
  have hsum : (t₀ / C₃) * R ^ 2 * (C₅ * t₀ ^ 2 / R ^ 2) +
      (t₀ / C₃) * R ^ 2 * (C₆ * t₀ / R ^ 2) ≤ A₀ * t₀ ^ 3 := by
    rw [show (t₀ / C₃) * R ^ 2 * (C₅ * t₀ ^ 2 / R ^ 2) = (C₅ / C₃) * t₀ ^ 3 by
          field_simp [hR.ne', hC₃.ne'],
      show (t₀ / C₃) * R ^ 2 * (C₆ * t₀ / R ^ 2) = (C₆ / C₃) * t₀ ^ 2 by
          field_simp [hR.ne', hC₃.ne']]
    have h2 : (C₆ / C₃) * t₀ ^ 2 ≤ (C₆ / C₃) * t₀ ^ 3 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 : C₅ / C₃ + C₆ / C₃ ≤ A₀ := by
      dsimp only [A₀]; have : 0 ≤ (C₅ + C₆) / C₃ := by positivity
      linarith [show 2 * (C₅ + C₆) / C₃ = 2 * (C₅ / C₃ + C₆ / C₃) by ring]
    exact (by linarith : _ ≤ (C₅ / C₃ + C₆ / C₃) * t₀ ^ 3).trans
      (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hC7_eq : pLaplaceMoserC7 n p α₀ β ^ (q₀ - 1) = A₀ ^ (q₀ - 1) * B₀ ^ (q₀ - 1) := by
    rw [pLaplaceMoserC7_def]; exact Real.mul_rpow (zero_le_one.trans hA₀_ge1) (by linarith)
  calc (t₀ / C₃) * R ^ 2 * ((C₅ * t₀ ^ 2 / R ^ 2) * thr ^ (q₀ - 1) +
        (C₆ * t₀ / R ^ 2) * K ^ (q₀ - 1))
      ≤ (t₀ / C₃) * R ^ 2 * ((C₅ * t₀ ^ 2 / R ^ 2) * (B₀ ^ (q₀ - 1) * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1)) +
          (C₆ * t₀ / R ^ 2) * (B₀ ^ (q₀ - 1) * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1))) := by gcongr
    _ = ((t₀ / C₃) * R ^ 2 * (C₅ * t₀ ^ 2 / R ^ 2) + (t₀ / C₃) * R ^ 2 * (C₆ * t₀ / R ^ 2)) *
          (B₀ ^ (q₀ - 1) * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1)) := by ring
    _ ≤ (A₀ * t₀ ^ 3) * (B₀ ^ (q₀ - 1) * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1)) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
    _ ≤ (A₀ ^ (q₀ - 1) * t₀ ^ 3) * (B₀ ^ (q₀ - 1) * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1)) := by gcongr
    _ = pLaplaceMoserC7 n p α₀ β ^ (q₀ - 1) * t₀ ^ 3 * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1) := by
          rw [hC7_eq]; ring

private lemma pLaplaceMoserC8_sobolev_root_bound {n : ℕ} {p α₀ β C₁ κ R V Iγ : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hβ : 0 < β) (hR : 0 < R)
    (hV : 0 < V) (hIγ : 0 ≤ Iγ)
    (hsob :
      let ν : ℝ := (saloffCosteDim n : ℝ); let t₀ : ℝ := pLaplaceMoserBaseExp n p β C₁ κ R
      let q₀ : ℝ := α₀ + p / 2 + t₀
      let thr : ℝ := 2 * (pLaplaceMoserC5 n p α₀ * t₀ ^ 2 / R ^ 2) / β
      let K : ℝ := 2 * (pLaplaceMoserC6 p α₀ * t₀ / R ^ 2) / β
      (pLaplaceMoserC3 p α₀ / t₀) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ) *
          Iγ ^ ((ν - 2) / ν) ≤
        (pLaplaceMoserC5 n p α₀ * t₀ ^ 2 / R ^ 2) * thr ^ (q₀ - 1) * V +
          (pLaplaceMoserC6 p α₀ * t₀ / R ^ 2) * K ^ (q₀ - 1) * V) :
    let t₀ : ℝ := pLaplaceMoserBaseExp n p β C₁ κ R
    let γ : ℝ := pLaplaceMoserGamma n p α₀ β C₁ κ R
    Iγ ^ (1 / γ) ≤ pLaplaceMoserC8 n p α₀ β * V ^ (1 / γ) * (t₀ ^ 2 / R ^ 2) := by
  intro t₀ γ; set ν : ℝ := (saloffCosteDim n : ℝ); set q₀ : ℝ := α₀ + p / 2 + t₀
  set C₃ := pLaplaceMoserC3 p α₀; set C₅ := pLaplaceMoserC5 n p α₀; set C₆ := pLaplaceMoserC6 p α₀
  have hν : (3 : ℝ) ≤ ν := by dsimp only [ν]; exact_mod_cast three_le_saloffCosteDim hn
  have ht₀_ge2 : 2 ≤ t₀ := two_le_pLaplaceMoserBaseExp hR.le
  have ht₀_pos : 0 < t₀ := by linarith
  have hq₀_gt2 : 2 < q₀ := by dsimp only [q₀]; linarith
  have hq₀_sub : 0 < q₀ - 1 := by linarith
  have hC₃ : 0 < C₃ := pLaplaceMoserC3_pos hp hα₀
  have hC₇_nn : 0 ≤ pLaplaceMoserC7 n p α₀ β := (pLaplaceMoserC7_pos hn hp hα₀ hβ).le
  have hscaled := mul_le_mul_of_nonneg_left hsob
    (by positivity : 0 ≤ (t₀ / C₃) * Real.exp t₀ * V ^ (-(2 / ν)) * R ^ 2)
  have hlhs_cancel : (t₀ / C₃) * Real.exp t₀ * V ^ (-(2 / ν)) * R ^ 2 *
      ((C₃ / t₀) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ)) = 1 := by
    have hV_c : V ^ (-(2 / ν)) * V ^ (2 / ν) = 1 := by
      rw [← Real.rpow_add hV, neg_add_cancel, Real.rpow_zero]
    have hR2 : R ^ (2 : ℕ) * R ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR]; norm_num
    have hexp : Real.exp t₀ * Real.exp (-t₀) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have htC : (t₀ / C₃) * (C₃ / t₀) = 1 := by field_simp [ht₀_pos.ne', hC₃.ne']
    linear_combination ((Real.exp t₀ * Real.exp (-t₀)) * (V ^ (-(2 / ν)) * V ^ (2 / ν)) *
      (R ^ 2 * R ^ (-2 : ℝ))) * htC + ((V ^ (-(2 / ν)) * V ^ (2 / ν)) * (R ^ 2 * R ^ (-2 : ℝ))) *
      hexp + (R ^ 2 * R ^ (-2 : ℝ)) * hV_c + hR2
  dsimp only [C₃, C₅, C₆] at hlhs_cancel hscaled ⊢
  rw [← mul_assoc, hlhs_cancel, one_mul] at hscaled
  have hV_pow : V ^ (-(2 / ν)) * V = V ^ ((ν - 2) / ν) := by
    conv_rhs => rw [show (ν - 2) / ν = -(2 / ν) + 1 by field_simp [show ν ≠ 0 by linarith]; ring]
    rw [Real.rpow_add hV, Real.rpow_one]
  have hC7 := pLaplaceMoserC7_bound_helper hn hp hα₀ hβ hR ht₀_ge2 hq₀_gt2
  dsimp only [C₃, C₅, C₆, q₀, t₀] at hC7 hscaled ⊢
  set S := (pLaplaceMoserC5 n p α₀ * pLaplaceMoserBaseExp n p β C₁ κ R ^ 2 / R ^ 2) *
      (2 * (pLaplaceMoserC5 n p α₀ * pLaplaceMoserBaseExp n p β C₁ κ R ^ 2 / R ^ 2) / β) ^
        (α₀ + p / 2 + pLaplaceMoserBaseExp n p β C₁ κ R - 1) +
    (pLaplaceMoserC6 p α₀ * pLaplaceMoserBaseExp n p β C₁ κ R / R ^ 2) *
      (2 * (pLaplaceMoserC6 p α₀ * pLaplaceMoserBaseExp n p β C₁ κ R / R ^ 2) / β) ^
        (α₀ + p / 2 + pLaplaceMoserBaseExp n p β C₁ κ R - 1)
  have hpow : Iγ ^ ((ν - 2) / ν) ≤ pLaplaceMoserC7 n p α₀ β ^ (q₀ - 1) * Real.exp t₀ * t₀ ^ 3 *
      V ^ ((ν - 2) / ν) * (t₀ ^ 2 / R ^ 2) ^ (q₀ - 1) := by
    dsimp only [q₀, t₀]
    refine hscaled.trans ?_
    calc pLaplaceMoserBaseExp n p β C₁ κ R / pLaplaceMoserC3 p α₀ *
            Real.exp (pLaplaceMoserBaseExp n p β C₁ κ R) * V ^ (-(2 / ν)) * R ^ 2 *
            (pLaplaceMoserC5 n p α₀ * pLaplaceMoserBaseExp n p β C₁ κ R ^ 2 / R ^ 2 *
              (2 * (pLaplaceMoserC5 n p α₀ * pLaplaceMoserBaseExp n p β C₁ κ R ^ 2 / R ^ 2) / β) ^
                (α₀ + p / 2 + pLaplaceMoserBaseExp n p β C₁ κ R - 1) * V +
            pLaplaceMoserC6 p α₀ * pLaplaceMoserBaseExp n p β C₁ κ R / R ^ 2 *
              (2 * (pLaplaceMoserC6 p α₀ * pLaplaceMoserBaseExp n p β C₁ κ R / R ^ 2) / β) ^
                (α₀ + p / 2 + pLaplaceMoserBaseExp n p β C₁ κ R - 1) * V)
        = Real.exp (pLaplaceMoserBaseExp n p β C₁ κ R) * V ^ ((ν - 2) / ν) *
            (pLaplaceMoserBaseExp n p β C₁ κ R / pLaplaceMoserC3 p α₀ * R ^ 2 * S) := by
          dsimp only [S]; rw [← hV_pow]; ring
      _ ≤ Real.exp (pLaplaceMoserBaseExp n p β C₁ κ R) * V ^ ((ν - 2) / ν) *
            (pLaplaceMoserC7 n p α₀ β ^ (α₀ + p / 2 + pLaplaceMoserBaseExp n p β C₁ κ R - 1) *
              pLaplaceMoserBaseExp n p β C₁ κ R ^ 3 *
              (pLaplaceMoserBaseExp n p β C₁ κ R ^ 2 / R ^ 2) ^
                (α₀ + p / 2 + pLaplaceMoserBaseExp n p β C₁ κ R - 1)) :=
          mul_le_mul_of_nonneg_left hC7 (by positivity)
      _ = _ := by ring
  have hγ_exp : (ν - 2) / ν * (q₀ - 1)⁻¹ = 1 / γ := by
    dsimp only [γ, q₀]; rw [pLaplaceMoserGamma_def]
    have hν' : (saloffCosteDim n : ℝ) ≠ 0 := by dsimp only [ν] at hν; linarith
    have hν2' : (saloffCosteDim n : ℝ) - 2 ≠ 0 := by dsimp only [ν] at hν; linarith
    dsimp only [ν, t₀]; field_simp [hν', hν2']
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hIγ _) hpow (inv_pos.mpr hq₀_sub).le
  rw [← Real.rpow_mul hIγ, hγ_exp, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hC₇_nn,
    ← Real.rpow_mul (by positivity : 0 ≤ t₀ ^ 2 / R ^ 2), ← Real.rpow_mul hV.le,
    mul_inv_cancel₀ hq₀_sub.ne', Real.rpow_one, Real.rpow_one,
    show Real.exp t₀ ^ (q₀ - 1)⁻¹ = Real.exp (t₀ / (q₀ - 1)) by rw [← Real.exp_mul, div_eq_mul_inv],
    show (t₀ ^ (3 : ℕ)) ^ (q₀ - 1)⁻¹ = t₀ ^ (3 / (q₀ - 1)) by
      rw [← Real.rpow_natCast t₀ 3, ← Real.rpow_mul ht₀_pos.le, Nat.cast_ofNat, div_eq_mul_inv],
    hγ_exp] at hroot
  have hexp_le : Real.exp (t₀ / (q₀ - 1)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_one hq₀_sub).mpr (by dsimp only [q₀]; linarith))
  have ht₀_exp : t₀ ^ (3 / (q₀ - 1)) ≤ Real.exp 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (div_le_div_of_nonneg_left (by norm_num) ht₀_pos (by dsimp only [q₀]; linarith))).trans
      (rpow_three_div_le_exp_three (by linarith))
  have hconst_le : pLaplaceMoserC7 n p α₀ β * Real.exp (t₀ / (q₀ - 1)) * t₀ ^ (3 / (q₀ - 1)) ≤
      pLaplaceMoserC8 n p α₀ β := by
    rw [pLaplaceMoserC8_def]
    calc pLaplaceMoserC7 n p α₀ β * Real.exp (t₀ / (q₀ - 1)) * t₀ ^ (3 / (q₀ - 1))
        ≤ pLaplaceMoserC7 n p α₀ β * Real.exp 1 * Real.exp 3 := by gcongr
      _ = Real.exp 4 * pLaplaceMoserC7 n p α₀ β := by
          rw [mul_assoc, ← Real.exp_add, mul_comm]; norm_num
  exact hroot.trans (by gcongr)

private lemma radial_power_cutoff_mgradient_sq_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {η₁ : M → ℝ} {R q₀ : ℝ} (hq₀ : 1 < q₀) (hη₁_nn : ∀ x, 0 ≤ η₁ x)
    (hη₁_grad : ∀ x, ‖mgradient I η₁ x‖ ≤ 2 / (R - 3 * R / 4))
    (hmgrad_η : ∀ x, mgradient I (fun y ↦ η₁ y ^ q₀) x = (q₀ * η₁ x ^ (q₀ - 1)) • mgradient I η₁ x)
    (x : M) :
    ‖mgradient I (fun y ↦ η₁ y ^ q₀) x‖ ^ 2 ≤
      (64 * q₀ ^ 2 / R ^ 2) * (η₁ x ^ q₀) ^ (2 * (q₀ - 1) / q₀) := by
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀
  have hgrad1 : ‖mgradient I η₁ x‖ ≤ 8 / R := by
    have h := hη₁_grad x
    rwa [show R - 3 * R / 4 = R / 4 by ring, show (2 : ℝ) / (R / 4) = 8 / R by ring] at h
  have hnorm : ‖mgradient I (fun y ↦ η₁ y ^ q₀) x‖ ≤ (8 * q₀ / R) * η₁ x ^ (q₀ - 1) := by
    rw [hmgrad_η x, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hq₀_pos.le (Real.rpow_nonneg (hη₁_nn x) _))]
    exact (mul_le_mul_of_nonneg_left hgrad1
      (mul_nonneg hq₀_pos.le (Real.rpow_nonneg (hη₁_nn x) _))).trans_eq (by ring)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hpow : (η₁ x ^ (q₀ - 1)) ^ 2 = (η₁ x ^ q₀) ^ (2 * (q₀ - 1) / q₀) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hη₁_nn x), ← Real.rpow_mul (hη₁_nn x)]
    congr 1; push_cast; field_simp [hq₀_pos.ne']
  rw [mul_pow, hpow] at hsq; exact hsq.trans_eq (by ring)

end LpHelpers

/-! ### 3. Local `L^γ` gradient estimate on `B(o, 3R / 4)` -/

section LpBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local instance instManifoldOne_LP : IsManifold I 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContRiem_LP : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- **Local `L^γ` gradient estimate on three-quarter geodesic balls.**
On a complete boundaryless smooth Riemannian `n`-manifold (`2 ≤ n`) with `Ric ≥ -(n - 1) κ g`
(`0 ≤ κ`), let `1 < p`, `3 / 2 ≤ α₀`, `0 < β`, `C₁ : ℝ`, `o : M`, and `0 < R`, and suppose `w` is
`C¹` on `B(o, R)` such that at every `x ∈ B(o, R)` with `0 < ‖∇w(x)‖²`, `w` is `C³` at `x`,
`f = ‖∇w‖²` is `C²` at `x`, and
`β * f(x)² - (n - 1) * κ * f(x) - (C₁ / 2) * ‖∇f(x)‖ * f(x)^(1 / 2) ≤`
`f(x)^(2 - α₀ - p / 2) / (2 * α₀) * ℒ_w(f ^ α₀)(x)`.
Then `f` satisfies the local `L^γ` bound on the concentric ball `B(o, 3 * R / 4)` with exponent
`γ = pLaplaceMoserGamma n p α₀ β C₁ κ R` and structural constant `pLaplaceMoserC8 n p α₀ β`. -/
theorem pLaplace_lp_gradient_ball
    (hn : 2 ≤ Module.finrank ℝ E) {p α₀ β C₁ κ R : ℝ}
    (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hβ : 0 < β) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    (o : M) {w : M → ℝ} (hw₁ : ContMDiffOn I 𝓘(ℝ) 1 w (ball o R))
    (hpt : ∀ x ∈ ball o R, 0 < ‖mgradient I w x‖ ^ 2 →
      ContMDiffAt I 𝓘(ℝ) 3 w x ∧ ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I w y‖ ^ 2) x ∧
        β * (‖mgradient I w x‖ ^ 2) ^ 2 -
          ((Module.finrank ℝ E : ℝ) - 1) * κ * (‖mgradient I w x‖ ^ 2) -
          (C₁ / 2) * ‖mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x‖ *
            (‖mgradient I w x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          (‖mgradient I w x‖ ^ 2) ^ (2 - α₀ - p / 2) / (2 * α₀) *
            linearizedPLaplaceDiv I p w (fun y ↦ (‖mgradient I w y‖ ^ 2) ^ α₀) x) :
    let n := Module.finrank ℝ E
    let μ := TauCeti.riemannianVolume I M
    let V := μ.real (ball o R)
    let t₀ := pLaplaceMoserBaseExp n p β C₁ κ R
    let γ := pLaplaceMoserGamma n p α₀ β C₁ κ R
    let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
    (∫ x in ball o (3 * R / 4), f x ^ γ ∂μ) ^ (1 / γ) ≤
      pLaplaceMoserC8 n p α₀ β * V ^ (1 / γ) * (t₀ ^ 2 / R ^ 2) := by
  intro n μ V t₀ γ f; have : ProperSpace M := properSpace_of_completeSpace I
  set ν : ℝ := (saloffCosteDim n : ℝ)
  have hν : (3 : ℝ) ≤ ν := by dsimp only [ν]; exact_mod_cast three_le_saloffCosteDim hn
  have hν_pos : 0 < ν := by linarith
  have hν2_pos : 0 < ν - 2 := by linarith
  have ht₀_ge2 : 2 ≤ t₀ := two_le_pLaplaceMoserBaseExp hR.le
  have ht₀_pos : 0 < t₀ := by linarith
  set q₀ : ℝ := α₀ + p / 2 + t₀
  have hq₀_gt1 : 1 < q₀ := by dsimp only [q₀]; linarith
  have hC₃_pos := pLaplaceMoserC3_pos hp hα₀; have hC₄_pos := pLaplaceMoserC4_pos hp
  have hC₅_pos := pLaplaceMoserC5_pos hn hp hα₀; have hC₆_pos := pLaplaceMoserC6_pos hp hα₀
  have hf_cont : ContinuousOn f (ball o R) :=
    continuousOn_norm_sq_mgradient_of_contMDiffOn isOpen_ball hw₁
  have hμ_ball_lt : μ (ball o R) < ⊤ := measure_ball_lt_top
  have hV_pos : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos μ o hR).ne' hμ_ball_lt.ne
  obtain ⟨η₁, hη₁_smooth, -, hη₁_01, hη₁_one, hη₁_supp, hη₁_grad⟩ :=
    exists_smooth_radial_bump_ball (I := I) o (r₁ := 3 * R / 4) (r₂ := R) (by linarith)
  set η : M → ℝ := fun y ↦ η₁ y ^ q₀
  obtain ⟨hη_cd, hmgrad_η⟩ :=
    rpow_posPart_mgradient (hη₁_smooth.of_le (by simp)) (fun y ↦ (hη₁_01 y).1) hq₀_gt1
  have hη_nn : ∀ y, 0 ≤ η y := fun y ↦ Real.rpow_nonneg (hη₁_01 y).1 q₀
  have hη_le1 : ∀ y, η y ≤ 1 := fun y ↦ Real.rpow_le_one (hη₁_01 y).1 (hη₁_01 y).2 (by linarith)
  have hη_one : ∀ y ∈ ball o (3 * R / 4), η y = 1 := fun y hy ↦ by
    simp [η, hη₁_one y (ball_subset_closedBall hy)]
  have hη_supp : tsupport η ⊆ ball o R := by
    refine (closure_minimal (fun y hy ↦ subset_tsupport η₁ (Function.mem_support.mpr fun h0 ↦
      Function.mem_support.mp hy (by simp [η, h0, Real.zero_rpow (by linarith : q₀ ≠ 0)])))
      (isClosed_tsupport (f := η₁))).trans hη₁_supp
  have hKη_compact : IsCompact (tsupport η) :=
    (isCompact_closedBall o R).of_isClosed_subset (isClosed_tsupport (f := η))
      (hη_supp.trans ball_subset_closedBall)
  have hvanish_η : ∀ x ∉ tsupport η, η x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hcacc := pLaplace_caccioppoli_saloffCoste_ball hn hp hα₀ hβ hκ hR hRic o hw₁ hpt
    hη_cd hη_nn hη_supp (le_rfl : t₀ ≤ t₀)
  dsimp only at hcacc
  have hFq₀_int : IntegrableOn (fun x ↦ f x ^ q₀ * η x ^ 2) (ball o R) μ :=
    integrableOn_of_continuousOn_compact_support isOpen_ball hKη_compact hη_supp hμ_ball_lt
      ((hf_cont.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
        (hη_cd.continuous.continuousOn.pow 2)) fun x hx ↦ by simp [hvanish_η x hx.2]
  have hFq₀1_int : IntegrableOn (fun x ↦ f x ^ (q₀ - 1) * η x ^ 2) (ball o R) μ :=
    integrableOn_of_continuousOn_compact_support isOpen_ball hKη_compact hη_supp hμ_ball_lt
      ((hf_cont.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
        (hη_cd.continuous.continuousOn.pow 2)) fun x hx ↦ by simp [hvanish_η x hx.2]
  have hrhs1 := threshold_split_integral_le isOpen_ball hμ_ball_lt hf_cont (fun _ ↦ sq_nonneg _)
    hη_nn hη_le1 (by positivity : 0 < pLaplaceMoserC5 n p α₀ * t₀ ^ 2 / R ^ 2) hβ hq₀_gt1
    hFq₀_int hFq₀1_int
  have hgrad_η_coeff : (pLaplaceMoserC4 p / t₀) * (64 * q₀ ^ 2 / R ^ 2) ≤
      pLaplaceMoserC6 p α₀ * t₀ / R ^ 2 := by
    have hq₀_sq : q₀ ^ 2 ≤ ((α₀ + p / 2 + 1) * t₀) ^ 2 :=
      sq_le_sq' (by dsimp only [q₀]; nlinarith) (by dsimp only [q₀]; nlinarith)
    calc (pLaplaceMoserC4 p / t₀) * (64 * q₀ ^ 2 / R ^ 2)
        ≤ (pLaplaceMoserC4 p / t₀) * (64 * ((α₀ + p / 2 + 1) * t₀) ^ 2 / R ^ 2) := by gcongr
      _ = pLaplaceMoserC6 p α₀ * t₀ / R ^ 2 := by
          rw [pLaplaceMoserC6_def]; field_simp [ht₀_pos.ne', hR.ne']
  have hFgrad_int : IntegrableOn (fun x ↦ f x ^ (q₀ - 1) * ‖mgradient I η x‖ ^ 2) (ball o R) μ :=
    integrableOn_of_continuousOn_compact_support isOpen_ball hKη_compact hη_supp hμ_ball_lt
      ((hf_cont.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
        ((continuous_norm_mgradient hη_cd).continuousOn.pow 2)) fun x hx ↦ by
        rw [mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hx.2).mvfderiv_eq.trans
          mvfderiv_zero), norm_zero, sq, mul_zero, mul_zero]
  have hFholder_int : IntegrableOn (fun x ↦ f x ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀))
      (ball o R) μ :=
    integrableOn_of_continuousOn_compact_support isOpen_ball hKη_compact hη_supp hμ_ball_lt
      ((hf_cont.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
        (hη_cd.continuous.continuousOn.rpow_const fun _ _ ↦ Or.inr (by positivity))) fun x hx ↦ by
        rw [hvanish_η x hx.2, Real.zero_rpow (by positivity : 2 * (q₀ - 1) / q₀ ≠ 0), mul_zero]
  have hrhs2 : (pLaplaceMoserC4 p / t₀) *
        ∫ x in ball o R, f x ^ (q₀ - 1) * ‖mgradient I η x‖ ^ 2 ∂μ ≤
      (β / 2) * ∫ x in ball o R, f x ^ q₀ * η x ^ 2 ∂μ +
        (pLaplaceMoserC6 p α₀ * t₀ / R ^ 2) *
          (2 * (pLaplaceMoserC6 p α₀ * t₀ / R ^ 2) / β) ^ (q₀ - 1) * V := by
    have hmono : ∫ x in ball o R, f x ^ (q₀ - 1) * ‖mgradient I η x‖ ^ 2 ∂μ ≤
        (64 * q₀ ^ 2 / R ^ 2) * ∫ x in ball o R, f x ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀) ∂μ := by
      have h1 := setIntegral_mono_on hFgrad_int (hFholder_int.const_mul (64 * q₀ ^ 2 / R ^ 2))
        isOpen_ball.measurableSet fun x _ ↦ by
          have hpt_g := radial_power_cutoff_mgradient_sq_le (R := R) hq₀_gt1
            (fun y ↦ (hη₁_01 y).1) hη₁_grad hmgrad_η x
          exact (mul_le_mul_of_nonneg_left hpt_g (Real.rpow_nonneg (sq_nonneg _) _)).trans_eq
            (by ring)
      rwa [integral_const_mul] at h1
    have hInt_nn : 0 ≤ ∫ x in ball o R, f x ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀) ∂μ :=
      setIntegral_nonneg isOpen_ball.measurableSet fun x _ ↦
        mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (Real.rpow_nonneg (hη_nn x) _)
    have hhy := holder_young_cutoff_integral_le isOpen_ball hKη_compact hη_supp hμ_ball_lt hV_pos
      hf_cont (fun _ ↦ sq_nonneg _) hη_cd.continuous.continuousOn hη_nn
      (fun x hx ↦ hvanish_η x hx.2) (by positivity : 0 < pLaplaceMoserC6 p α₀ * t₀ / R ^ 2)
      hβ hq₀_gt1
    have hstep : (pLaplaceMoserC4 p / t₀) * ((64 * q₀ ^ 2 / R ^ 2) *
          ∫ x in ball o R, f x ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀) ∂μ) ≤
        (pLaplaceMoserC6 p α₀ * t₀ / R ^ 2) *
          ∫ x in ball o R, f x ^ (q₀ - 1) * η x ^ (2 * (q₀ - 1) / q₀) ∂μ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hgrad_η_coeff hInt_nn
    exact ((mul_le_mul_of_nonneg_left hmono (by positivity)).trans hstep).trans hhy
  have hsob_bound :
      (pLaplaceMoserC3 p α₀ / t₀) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ) *
        (∫ x in ball o R,
          (f x ^ ((α₀ + t₀ - 1) / 2 + p / 4) * η x) ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤
      (pLaplaceMoserC5 n p α₀ * t₀ ^ 2 / R ^ 2) *
        (2 * (pLaplaceMoserC5 n p α₀ * t₀ ^ 2 / R ^ 2) / β) ^ (q₀ - 1) * V +
      (pLaplaceMoserC6 p α₀ * t₀ / R ^ 2) *
        (2 * (pLaplaceMoserC6 p α₀ * t₀ / R ^ 2) / β) ^ (q₀ - 1) * V := by
    change β * ∫ x in ball o R, f x ^ q₀ * η x ^ 2 ∂μ + _ ≤
      (pLaplaceMoserC5 n p α₀ * t₀ ^ 2 / R ^ 2) * ∫ x in ball o R, f x ^ (q₀ - 1) * η x ^ 2 ∂μ +
        (pLaplaceMoserC4 p / t₀) *
          ∫ x in ball o R, f x ^ (q₀ - 1) * ‖mgradient I η x‖ ^ 2 ∂μ at hcacc
    linarith
  have hsob_int_ge : ∫ x in ball o (3 * R / 4), f x ^ γ ∂μ ≤
      ∫ x in ball o R, (f x ^ ((α₀ + t₀ - 1) / 2 + p / 4) * η x) ^ (2 * ν / (ν - 2)) ∂μ := by
    have hpt_eq : Set.EqOn (fun x ↦ f x ^ γ)
        (fun x ↦ (f x ^ ((α₀ + t₀ - 1) / 2 + p / 4) * η x) ^ (2 * ν / (ν - 2)))
        (ball o (3 * R / 4)) := fun x hx ↦ by
      dsimp only; rw [hη_one x hx, mul_one, ← Real.rpow_mul (sq_nonneg _)]
      congr 1; dsimp only [γ]; rw [pLaplaceMoserGamma_def]; dsimp only [ν, t₀]; ring
    rw [setIntegral_congr_fun isOpen_ball.measurableSet hpt_eq]
    refine setIntegral_mono_set ?_ (ae_of_all _ fun x ↦ Real.rpow_nonneg
      (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (hη_nn x)) _)
      (Eventually.of_forall (ball_subset_ball (by linarith)))
    exact integrableOn_of_continuousOn_compact_support isOpen_ball hKη_compact hη_supp hμ_ball_lt
      (((hf_cont.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
        hη_cd.continuous.continuousOn).rpow_const
          fun _ _ ↦ Or.inr (div_nonneg (by positivity) hν2_pos.le)) fun x hx ↦ by
        rw [hvanish_η x hx.2, mul_zero, Real.zero_rpow (div_pos (by positivity) hν2_pos).ne']
  have hIγ_nn : 0 ≤ ∫ x in ball o (3 * R / 4), f x ^ γ ∂μ :=
    setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _
  exact pLaplaceMoserC8_sobolev_root_bound hn hp hα₀ hβ hR hV_pos hIγ_nn
    ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hIγ_nn hsob_int_ge (div_nonneg hν2_pos.le hν_pos.le))
      (by positivity)).trans hsob_bound)

end LpBall

/-! ### 4. Concrete `[Nontrivial]` non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

/- Concrete `[Nontrivial]` non-vacuity witness for `pLaplace_lp_gradient_ball` on
`EuclideanSpace ℝ (Fin 2)` at the sharp endpoint `α₀ = 3 / 2` with `p = 2`, `β = 1 / 2`, `C₁ = 0`,
`κ = 0`, `o = 0`, `R = 1`, and quadratic potential `w y = ‖y‖ ^ 2`, which has an interior critical
point `mgradient I₂ w 0 = 0`, strictly positive `L^γ` gradient seminorm on `ball 0 (3 / 4)`, and
satisfies the `pLaplace_lp_gradient_ball` upper bound. -/
example :
    let _ : IsContinuousRiemannianBundle E₂ (fun x : E₂ ↦ TangentSpace I₂ x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₂) (n := ∞)
    let μ := TauCeti.riemannianVolume I₂ E₂; let V := μ.real (ball (0 : E₂) 1)
    let t₀ := pLaplaceMoserBaseExp 2 2 (1 / 2) 0 0 1
    let γ := pLaplaceMoserGamma 2 2 (3 / 2) (1 / 2) 0 0 1
    ∃ w : E₂ → ℝ, mgradient I₂ w 0 = 0 ∧
      0 < (∫ x in ball (0 : E₂) (3 / 4), (‖mgradient I₂ w x‖ ^ 2) ^ γ ∂μ) ^ (1 / γ) ∧
      (∫ x in ball (0 : E₂) (3 / 4), (‖mgradient I₂ w x‖ ^ 2) ^ γ ∂μ) ^ (1 / γ) ≤
        pLaplaceMoserC8 2 2 (3 / 2) (1 / 2) * V ^ (1 / γ) * (t₀ ^ 2 / (1 : ℝ) ^ 2) := by
  intro _ μ V t₀ γ; let w : E₂ → ℝ := fun y ↦ ‖y‖ ^ 2
  have hw_smooth : ContMDiff I₂ 𝓘(ℝ) ∞ w := (contDiff_norm_sq ℝ).contMDiff
  have hinner_gw : ∀ (y : E₂) (v : TangentSpace I₂ y),
      inner ℝ (mgradient I₂ w y) v = 2 * inner ℝ y (id (α := E₂) v) := fun y v ↦ by
    have hfd : HasFDerivAt (fun z : E₂ ↦ inner ℝ z z) ((innerSL ℝ y) + (innerSL ℝ y)) y :=
      ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).congr_fderiv
        (by ext u; simp [fderivInnerCLM_apply, real_inner_comm])
    rw [inner_mgradient, mvfderiv_eq_fderiv,
      show w = fun z : E₂ ↦ inner ℝ z z from funext fun z ↦ (real_inner_self_eq_norm_sq z).symm,
      hfd.fderiv]
    let vE : E₂ := id (α := E₂) v; change inner ℝ y vE + inner ℝ y vE = 2 * inner ℝ y vE; ring
  have hu_eq : ∀ y : E₂, id (α := E₂) (mgradient I₂ w y) = (2 : ℝ) • y := fun y ↦
    ext_inner_right ℝ fun (z : E₂) ↦ by
      rw [show inner ℝ (id (α := E₂) (mgradient I₂ w y)) z = 2 * inner ℝ y z from hinner_gw y z,
        real_inner_smul_left]
  have hf_eq : ∀ y : E₂, ‖mgradient I₂ w y‖ ^ 2 = 4 * ‖y‖ ^ 2 := fun y ↦ by
    rw [← real_inner_self_eq_norm_sq, hinner_gw y (mgradient I₂ w y), hu_eq y,
      real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hRic : ∀ (x : E₂) (v : TangentSpace I₂ x),
      -(((Module.finrank ℝ E₂ : ℝ) - 1) * (0 : ℝ)) * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I₂ E₂).ricciTensor x v v := fun x _ ↦ by
    rw [ricciTensor_leviCivitaConnection_model_space x]; simp
  have hΔp_const : pLaplaceBeltrami I₂ 2 w = fun _ : E₂ ↦ (4 : ℝ) := by
    ext y; have hlap : laplaceBeltrami I₂ w y = 4 := by simp [w]; norm_num
    rw [pLaplaceBeltrami_def, show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero, zero_mul,
      add_zero, one_mul, hlap]
  have hpt : ∀ x ∈ ball (0 : E₂) 1, 0 < ‖mgradient I₂ w x‖ ^ 2 →
      ContMDiffAt I₂ 𝓘(ℝ) 3 w x ∧ ContMDiffAt I₂ 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I₂ w y‖ ^ 2) x ∧
        (1 / 2 : ℝ) * (‖mgradient I₂ w x‖ ^ 2) ^ 2 -
          ((Module.finrank ℝ E₂ : ℝ) - 1) * 0 * (‖mgradient I₂ w x‖ ^ 2) -
          (0 / 2) * ‖mgradient I₂ (fun y ↦ ‖mgradient I₂ w y‖ ^ 2) x‖ *
            (‖mgradient I₂ w x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          (‖mgradient I₂ w x‖ ^ 2) ^ (2 - (3 / 2 : ℝ) - 2 / 2) / (2 * (3 / 2 : ℝ)) *
            linearizedPLaplaceDiv I₂ 2 w (fun y ↦ (‖mgradient I₂ w y‖ ^ 2) ^ (3 / 2 : ℝ)) x := by
    intro x hx hfx; have hw3 : ContMDiffAt I₂ 𝓘(ℝ) 3 w x := (hw_smooth.of_le (by simp)).contMDiffAt
    refine ⟨hw3, by
      simp_rw [hf_eq]; exact contMDiffAt_const.mul ((hw_smooth.of_le (by simp)).contMDiffAt), ?_⟩
    have hboch := div_two_mul_alpha_linearizedPLaplaceDiv_ge_of_one_le (I := I₂) (M := E₂)
      (by simp) one_lt_two (by norm_num : (1 : ℝ) ≤ 3 / 2)
      (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) hw3 fun h0 ↦ by simp [h0] at hfx
    dsimp only at hboch; rw [ricciTensor_leviCivitaConnection_model_space x] at hboch
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, LinearMap.zero_apply, hΔp_const,
      mgradient_const, Pi.zero_apply, inner_zero_left, mul_zero, add_zero,
      show (1 : ℝ) - 2 / 2 = 0 by norm_num, Real.rpow_zero, mul_one] at hboch
    have hnorm_lt : ‖x‖ < 1 := by simpa using hx
    have hfx_lt : ‖mgradient I₂ w x‖ ^ 2 < 4 := by rw [hf_eq x]; nlinarith [norm_nonneg x]
    set A := normalizedHessianGrad I₂ w x
    have hquad : (8 : ℝ) ≤ (2 * (3 / 2 : ℝ) - 1) * (2 - 1) * A ^ 2 +
        1 / ((2 : ℝ) - 1) * (4 - (2 - 1) * A) ^ 2 := by nlinarith [sq_nonneg (A - 4 / 3)]
    rw [show (1 / 2 : ℝ) * (‖mgradient I₂ w x‖ ^ 2) ^ 2 -
        ((Module.finrank ℝ E₂ : ℝ) - 1) * 0 * (‖mgradient I₂ w x‖ ^ 2) -
        (0 / 2) * ‖mgradient I₂ (fun y ↦ ‖mgradient I₂ w y‖ ^ 2) x‖ *
          (‖mgradient I₂ w x‖ ^ 2) ^ ((1 : ℝ) / 2) =
        (1 / 2 : ℝ) * (‖mgradient I₂ w x‖ ^ 2) ^ 2 by ring]
    nlinarith [sq_nonneg (‖mgradient I₂ w x‖ ^ 2)]
  have hub := pLaplace_lp_gradient_ball (I := I₂) (M := E₂) (by simp) one_lt_two
    (le_refl (3 / 2 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2) le_rfl zero_lt_one hRic 0
    (hw_smooth.of_le (by simp)).contMDiffOn hpt
  dsimp only at hub; simp only [finrank_euclideanSpace_fin, mul_one] at hub
  have hgw0 : mgradient I₂ w 0 = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hf_eq 0, norm_zero]; ring))
  have hγ_pos : 0 < γ := pLaplaceMoserGamma_pos (by decide) one_lt_two (le_refl _) zero_le_one
  let x₁ : E₂ := EuclideanSpace.single 0 (9 / 16 : ℝ)
  have hx₁_sq : ‖x₁‖ ^ 2 = (9 / 16 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp [x₁]; norm_num
  have hx₁_norm : ‖x₁‖ = 9 / 16 := by nlinarith [norm_nonneg x₁]
  have hB₁_sub : ball x₁ (1 / 16) ⊆ ball (0 : E₂) (3 / 4) := fun x hx ↦ by
    rw [mem_ball, dist_zero_right]
    have hdx : ‖x - x₁‖ < 1 / 16 := by simpa [dist_eq_norm] using hx
    have htri : ‖x‖ ≤ ‖x - x₁‖ + ‖x₁‖ := by simpa using norm_add_le (x - x₁) x₁
    linarith
  have hG_int : IntegrableOn (fun x : E₂ ↦ (‖mgradient I₂ w x‖ ^ 2) ^ γ)
      (ball (0 : E₂) (3 / 4)) μ := by
    have hμ34 : μ (ball (0 : E₂) (3 / 4)) < ⊤ := measure_ball_lt_top
    have : Fact (μ (ball (0 : E₂) (3 / 4)) < ⊤) := ⟨hμ34⟩
    have hG_cont : Continuous (fun x : E₂ ↦ (‖mgradient I₂ w x‖ ^ 2) ^ γ) := by
      simp_rw [hf_eq]
      exact (continuous_const.mul (continuous_norm.pow 2)).rpow_const fun _ ↦ Or.inr hγ_pos.le
    refine IntegrableOn.of_bound hμ34 (hG_cont.continuousOn.aestronglyMeasurable
      isOpen_ball.measurableSet) ((4 : ℝ) ^ γ) (ae_restrict_of_forall_mem isOpen_ball.measurableSet
        fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _), hf_eq x]
    have hx_lt : ‖x‖ < 3 / 4 := by simpa using hx
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg x]) hγ_pos.le
  have hpos_int : 0 < ∫ x in ball (0 : E₂) (3 / 4), (‖mgradient I₂ w x‖ ^ 2) ^ γ ∂μ := by
    have hpt_ge1 : ∀ x ∈ ball x₁ (1 / 16), (1 : ℝ) ≤ (‖mgradient I₂ w x‖ ^ 2) ^ γ := fun x hx ↦ by
      have hdx : ‖x - x₁‖ < 1 / 16 := by simpa [dist_eq_norm] using hx
      have htri : ‖x₁‖ ≤ ‖x - x₁‖ + ‖x‖ := by simpa [norm_sub_rev] using norm_add_le (x₁ - x) x
      have hfx_ge1 : (1 : ℝ) ≤ ‖mgradient I₂ w x‖ ^ 2 := by rw [hf_eq x]; nlinarith
      simpa using Real.rpow_le_rpow zero_le_one hfx_ge1 hγ_pos.le
    have hμB₁_lt : μ (ball x₁ (1 / 16)) < ⊤ := measure_ball_lt_top
    have hμB₁_pos : 0 < μ.real (ball x₁ (1 / 16)) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos μ x₁ (by norm_num)).ne' hμB₁_lt.ne
    have h1 := setIntegral_mono_on (integrableOn_const (hs := hμB₁_lt.ne))
      (hG_int.mono_set hB₁_sub) isOpen_ball.measurableSet hpt_ge1
    rw [setIntegral_const, smul_eq_mul, mul_one] at h1
    exact hμB₁_pos.trans_le (h1.trans (setIntegral_mono_set hG_int
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (sq_nonneg _) _) (Eventually.of_forall hB₁_sub)))
  exact ⟨w, hgw0, Real.rpow_pos_of_pos hpos_int (1 / γ), hub⟩

end Witness

end RiemannianGeometry
