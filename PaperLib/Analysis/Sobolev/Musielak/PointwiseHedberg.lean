/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MusielakSobolev.ConjugateScaling
public import PaperLib.Analysis.MusielakSobolev.FractionalSpace
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Pointwise Hedberg--Orlicz Estimates for Fractional Musielak--Sobolev Spaces

Analytical estimates underlying critical fractional Musielak--Sobolev embeddings under standard
Lean axioms:

1. **Quasi-convex Jensen inequality (`quasiConvex_jensen_lintegral`)**: an `ℝ≥0∞`-valued
   Jensen inequality with factor `1 / 2` for any nonnegative function `φ` with `φ 0 = 0` and
   nondecreasing secant slope `t ↦ φ t / t` on `(0, ∞)`.
2. **Two-point `(A1)` key estimate (`twoPointA1_rpow_key_estimate`)**: at exponent `θ⁻¹`
   (`1 < θ < ℓ`), bounds the average of `f` on `(B(x, r) ∩ Ω) × (B(x, r) ∩ Ω)` by the diagonal
   inverse `nFunctionInv (diagTrace G x)` evaluated at the `θ`-th power of the `L^{1/θ}`
   modular average.
3. **Dyadic Hedberg--Orlicz summation (`sum_dyadic_rpow_nFunctionInv_le_fracSobolevConjugateInv`)**:
   balances a dyadic scale sum `∑_{k < N} (2⁻¹^k R₀)^s Φ⁻¹(a_k)` against the inverse fractional
   Sobolev conjugate `(Φ^*)⁻¹(Λ)` under uniform scaling bounds `(ℓ, m)` with `s * m < d`.
4. **Gagliardo slice Hölder and maximal bounds (`aemeasurable_gagliardoSlice_rpow_inv`,
   `setLIntegral_ball_rpow_inv_le_maximalFunction`, `setLIntegral_ball_rpow_inv_le_total`)**:
   controls `L^{1/θ}` averages on `E × E` via `TauCeti.maximalFunction` and the total Gagliardo
   integral over `Ω × Ω`.

## Formalization notes

None.

## References

* Anouar Bahrouni, Hlel Missaoui, Hichem Ounaies, *On the fractional Musielak-Sobolev spaces in
  R d : Embedding results & applications*, arXiv:2302.09073 (2023) (source licensed under CC BY
  4.0).
-/

namespace PaperLib.MeasureTheory

open Filter Function _root_.MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

noncomputable section

public section

/-! ### 1. Quasi-convex Jensen inequality in `ℝ≥0∞` -/

section QuasiConvexJensen

/-- Quasi-convex Jensen inequality in `ℝ≥0∞` for nonnegative functions `φ` with `φ 0 = 0` and
nondecreasing secant slope `t ↦ φ t / t` on `(0, ∞)`. -/
theorem quasiConvex_jensen_lintegral {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν]
    {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hφ_div : MonotoneOn (fun t ↦ φ t / t) (Ioi 0))
    {f : α → ℝ} (hf_nn : ∀ a, 0 ≤ f a)
    (hf_meas : AEMeasurable (fun a ↦ ENNReal.ofReal (f a)) ν)
    (hφf_fin : ∫⁻ a, ENNReal.ofReal (φ (f a)) ∂ν ≠ ∞) :
    φ ((∫⁻ a, ENNReal.ofReal (f a) ∂ν).toReal / 2) ≤
      (∫⁻ a, ENNReal.ofReal (φ (f a)) ∂ν).toReal := by
  set I : ℝ := (∫⁻ a, ENNReal.ofReal (f a) ∂ν).toReal
  set J : ℝ := (∫⁻ a, ENNReal.ofReal (φ (f a)) ∂ν).toReal
  have hI_nn : 0 ≤ I := ENNReal.toReal_nonneg
  have hJ_nn : 0 ≤ J := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · rw [← hI0, zero_div, hφ0]
    exact hJ_nn
  set t₀ : ℝ := I / 2
  have ht₀ : 0 < t₀ := half_pos hI_pos
  have hφt₀_nn : 0 ≤ φ t₀ := hφ_nn t₀ ht₀.le
  have hslope_nn : 0 ≤ φ t₀ / t₀ := div_nonneg hφt₀_nn ht₀.le
  have hpt : ∀ a : α,
      ENNReal.ofReal (φ t₀ / t₀) * ENNReal.ofReal (f a) ≤
        ENNReal.ofReal (φ (f a)) + ENNReal.ofReal (φ t₀) := fun a ↦ by
    rw [← ENNReal.ofReal_mul hslope_nn, ← ENNReal.ofReal_add (hφ_nn (f a) (hf_nn a)) hφt₀_nn]
    apply ENNReal.ofReal_le_ofReal
    by_cases hfa : f a ≤ t₀
    · have h1 : φ t₀ / t₀ * f a ≤ φ t₀ / t₀ * t₀ :=
        mul_le_mul_of_nonneg_left hfa hslope_nn
      rw [div_mul_cancel₀ _ ht₀.ne'] at h1
      linarith [hφ_nn (f a) (hf_nn a)]
    · push Not at hfa
      have hsec : φ t₀ / t₀ ≤ φ (f a) / f a :=
        hφ_div ht₀ (lt_trans ht₀ hfa) hfa.le
      have hfa_pos : 0 < f a := lt_trans ht₀ hfa
      have h1 : φ t₀ / t₀ * f a ≤ φ (f a) / f a * f a :=
        mul_le_mul_of_nonneg_right hsec hfa_pos.le
      rw [div_mul_cancel₀ _ hfa_pos.ne'] at h1
      linarith
  have hint :
      ENNReal.ofReal (φ t₀ / t₀) * ∫⁻ a, ENNReal.ofReal (f a) ∂ν ≤
        (∫⁻ a, ENNReal.ofReal (φ (f a)) ∂ν) + ENNReal.ofReal (φ t₀) := by
    calc
      ENNReal.ofReal (φ t₀ / t₀) * ∫⁻ a, ENNReal.ofReal (f a) ∂ν
          = ∫⁻ a, ENNReal.ofReal (φ t₀ / t₀) * ENNReal.ofReal (f a) ∂ν :=
            (lintegral_const_mul'' _ hf_meas).symm
      _ ≤ ∫⁻ a, (ENNReal.ofReal (φ (f a)) + ENNReal.ofReal (φ t₀)) ∂ν := lintegral_mono hpt
      _ = (∫⁻ a, ENNReal.ofReal (φ (f a)) ∂ν) + ∫⁻ _, ENNReal.ofReal (φ t₀) ∂ν :=
            lintegral_add_right _ measurable_const
      _ = (∫⁻ a, ENNReal.ofReal (φ (f a)) ∂ν) + ENNReal.ofReal (φ t₀) := by
            simp [measure_univ]
  have hreal : φ t₀ / t₀ * I ≤ J + φ t₀ := by
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hφf_fin, ENNReal.ofReal_ne_top⟩) hint
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hslope_nn,
      ENNReal.toReal_add hφf_fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hφt₀_nn] at hto
    exact hto
  have h2 : φ t₀ / t₀ * I = 2 * φ t₀ := by
    have hI_eq : I = 2 * t₀ := by dsimp [t₀]; ring
    rw [hI_eq]
    field_simp [ht₀.ne']
  linarith

end QuasiConvexJensen

/-! ### 2. Two-point `(A1)` key estimate at exponent `1 / θ` -/

section TwoPointA1KeyEstimate

private lemma ae_restrict_le_of_forall_mem {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} {u v : α → ℝ≥0∞}
    (hu : AEMeasurable u (μ.restrict S)) (hv : AEMeasurable v (μ.restrict S))
    (huv : ∀ x ∈ S, u x ≤ v x) : u ≤ᵐ[μ.restrict S] v := by
  have hμ_inter : ∀ M : Set α, (μ.restrict S) M = 0 → μ (M ∩ S) = 0 := fun M hM ↦ by
    have hle : μ (M ∩ S) ≤ (μ.restrict S) M := by
      calc
        μ (M ∩ S) ≤ μ (toMeasurable (μ.restrict S) M ∩ S) :=
          measure_mono (Set.inter_subset_inter_left S (subset_toMeasurable _ M))
        _ = (μ.restrict S) (toMeasurable (μ.restrict S) M) :=
          (Measure.restrict_apply (measurableSet_toMeasurable _ M)).symm
        _ = (μ.restrict S) M := measure_toMeasurable M
    exact le_antisymm (hle.trans hM.le) zero_le
  set u₀ := hu.mk u
  set v₀ := hv.mk v
  have hA_meas : MeasurableSet {x | v₀ x < u₀ x} :=
    measurableSet_lt hv.measurable_mk hu.measurable_mk
  have hsub : {x | v₀ x < u₀ x} ∩ S ⊆
      ({x | u x ≠ u₀ x} ∩ S) ∪ ({x | v x ≠ v₀ x} ∩ S) := fun x ⟨hxA, hxS⟩ ↦ by
    by_contra hmem
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, not_or, not_and] at hmem
    have h1 : u x = u₀ x := of_not_not fun h ↦ hmem.1 h hxS
    have h2 : v x = v₀ x := of_not_not fun h ↦ hmem.2 h hxS
    exact not_le_of_gt (by simpa [h1, h2] using hxA) (huv x hxS)
  have hA0 : (μ.restrict S) {x | v₀ x < u₀ x} = 0 := by
    rw [Measure.restrict_apply hA_meas]
    have h1 : μ ({x | u x ≠ u₀ x} ∩ S) = 0 := hμ_inter _ (ae_iff.1 hu.ae_eq_mk)
    have h2 : μ ({x | v x ≠ v₀ x} ∩ S) = 0 := hμ_inter _ (ae_iff.1 hv.ae_eq_mk)
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [h1, h2])))
      zero_le
  have hle₀ : u₀ ≤ᵐ[μ.restrict S] v₀ := by
    rw [Filter.EventuallyLE, ae_iff]
    simpa only [not_le] using hA0
  filter_upwards [hu.ae_eq_mk, hv.ae_eq_mk, hle₀] with x hx1 hx2 hx3
  rwa [hx1, hx2]

private lemma monotoneOn_rpow_inv_div_of_scaling {Φ : ℝ → ℝ} {ℓ m θ : ℝ}
    (hΦ : IsNFunction Φ) (hθ0 : 0 < θ) (hθℓ : θ < ℓ) (hℓm : ℓ ≤ m)
    (hsc : HasScalingBounds Φ ℓ m) :
    MonotoneOn (fun t : ℝ ↦ (Φ t) ^ θ⁻¹ / t) (Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  have ha_pos : 0 < a := ha
  have hb_pos : 0 < b := hb
  set lam : ℝ := b / a
  have hlam1 : 1 ≤ lam := (one_le_div ha_pos).2 hab
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam1
  have hba : a * lam = b := mul_div_cancel₀ b ha_pos.ne'
  have hsc_ab : lam ^ ℓ * Φ a ≤ Φ b := by
    have h := (hasScalingBounds_iff.1 hsc a ha_pos.le lam hlam0).1
    rwa [simonenkoLower_of_one_le hℓm hlam1, hba] at h
  have hrpow : lam ^ (ℓ / θ) * (Φ a) ^ θ⁻¹ ≤ (Φ b) ^ θ⁻¹ := by
    have h1 : (lam ^ ℓ * Φ a) ^ θ⁻¹ ≤ (Φ b) ^ θ⁻¹ :=
      Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hlam0 ℓ) (hΦ.nonneg a))
        hsc_ab (inv_nonneg.2 hθ0.le)
    rwa [Real.mul_rpow (Real.rpow_nonneg hlam0 ℓ) (hΦ.nonneg a),
      ← Real.rpow_mul hlam0, ← div_eq_mul_inv] at h1
  have hlam_pow : lam ≤ lam ^ (ℓ / θ) := by
    have h1le : 1 ≤ ℓ / θ := (one_le_div hθ0).2 hθℓ.le
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlam1 h1le
  have h2 : lam * (Φ a) ^ θ⁻¹ ≤ (Φ b) ^ θ⁻¹ :=
    (mul_le_mul_of_nonneg_right hlam_pow (Real.rpow_nonneg (hΦ.nonneg a) _)).trans hrpow
  rw [div_le_div_iff₀ ha_pos hb_pos]
  calc
    (Φ a) ^ θ⁻¹ * b = (Φ a) ^ θ⁻¹ * (a * lam) := by rw [hba]
    _ = (lam * (Φ a) ^ θ⁻¹) * a := by ring
    _ ≤ (Φ b) ^ θ⁻¹ * a := mul_le_mul_of_nonneg_right h2 ha_pos.le

private lemma nFunctionInv_one_le_max_rpow {Φ : ℝ → ℝ} {ℓ m C₁ : ℝ}
    (hΦ : IsNFunction Φ) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hC₁ : 0 < C₁)
    (hsc : HasScalingBounds Φ ℓ m) (hunit : C₁ ≤ Φ 1) :
    nFunctionInv Φ 1 ≤ max 1 ((C₁⁻¹) ^ (1 / ℓ)) := by
  set T₀ : ℝ := max 1 ((C₁⁻¹) ^ (1 / ℓ))
  have hT1 : 1 ≤ T₀ := le_max_left _ _
  have hT0 : 0 ≤ T₀ := zero_le_one.trans hT1
  have hTc : (C₁⁻¹) ^ (1 / ℓ) ≤ T₀ := le_max_right _ _
  have h1 : 1 ≤ Φ T₀ := by
    have hsc1 := (hasScalingBounds_iff.1 hsc 1 zero_le_one T₀ hT0).1
    rw [one_mul, simonenkoLower_of_one_le hℓm hT1] at hsc1
    have hpow : C₁⁻¹ ≤ T₀ ^ ℓ := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.2 hC₁.le) _) hTc hℓ.le
      rwa [← Real.rpow_mul (inv_nonneg.2 hC₁.le), one_div_mul_cancel hℓ.ne', Real.rpow_one] at h
    calc
      1 = C₁⁻¹ * C₁ := (inv_mul_cancel₀ hC₁.ne').symm
      _ ≤ T₀ ^ ℓ * Φ 1 := mul_le_mul hpow hunit hC₁.le (Real.rpow_nonneg hT0 ℓ)
      _ ≤ Φ T₀ := hsc1
  have hinv := hΦ.strictMonoOn_nFunctionInv.monotoneOn zero_le_one (hΦ.nonneg T₀) h1
  rwa [hΦ.nFunctionInv_apply T₀, abs_of_nonneg hT0] at hinv

private lemma mul_rpow_inv_mul_le_nFunctionInv {Φ : ℝ → ℝ} {ℓ m θ vB J : ℝ}
    (hΦ : IsNFunction Φ) (hθ0 : 0 < θ) (hθℓ : θ < ℓ) (hℓm : ℓ ≤ m)
    (hsc : HasScalingBounds Φ ℓ m) (hvB : 0 < vB) (hJ0 : 0 ≤ J)
    (hJ_le : J ≤ vB⁻¹ ^ θ⁻¹) :
    nFunctionInv Φ vB⁻¹ * vB ^ θ⁻¹ * J ≤ nFunctionInv Φ (J ^ θ) := by
  rcases eq_or_lt_of_le hJ0 with rfl | hJ_pos
  · simp [hΦ.nFunctionInv_nonneg]
  set b : ℝ := vB⁻¹ ^ θ⁻¹
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (inv_pos.2 hvB) _
  have hb_pow : b ^ θ = vB⁻¹ := by
    dsimp [b]
    rw [← Real.rpow_mul (inv_nonneg.2 hvB.le), inv_mul_cancel₀ hθ0.ne', Real.rpow_one]
  have hJpow_le : J ^ θ ≤ vB⁻¹ := by
    rw [← hb_pow]
    exact Real.rpow_le_rpow hJ0 hJ_le hθ0.le
  set u_a : ℝ := nFunctionInv Φ (J ^ θ)
  set u_b : ℝ := nFunctionInv Φ vB⁻¹
  have hu_a_pos : 0 < u_a := hΦ.nFunctionInv_pos (Real.rpow_pos_of_pos hJ_pos θ)
  have hu_b_pos : 0 < u_b := hΦ.nFunctionInv_pos (inv_pos.2 hvB)
  have hu_le : u_a ≤ u_b :=
    hΦ.strictMonoOn_nFunctionInv.monotoneOn (Real.rpow_nonneg hJ0 θ) (inv_nonneg.2 hvB.le) hJpow_le
  have hmono := monotoneOn_rpow_inv_div_of_scaling hΦ hθ0 hθℓ hℓm hsc hu_a_pos hu_b_pos hu_le
  have hφa : (Φ u_a) ^ θ⁻¹ = J := by
    rw [hΦ.apply_nFunctionInv (Real.rpow_nonneg hJ0 θ), ← Real.rpow_mul hJ0,
      mul_inv_cancel₀ hθ0.ne', Real.rpow_one]
  have hφb : (Φ u_b) ^ θ⁻¹ = b := by
    rw [hΦ.apply_nFunctionInv (inv_nonneg.2 hvB.le)]
  dsimp only at hmono
  rw [hφa, hφb, div_le_div_iff₀ hu_a_pos hu_b_pos] at hmono
  have hvb_eq : vB ^ θ⁻¹ = b⁻¹ := by
    dsimp [b]
    rw [Real.inv_rpow hvB.le, inv_inv]
  rw [hvb_eq, mul_assoc, mul_comm b⁻¹ J, ← mul_assoc]
  exact (mul_inv_le_iff₀ hb_pos).2 (by linarith)

/-- Two-point `(A1)` key estimate at exponent `1 / θ` (`1 < θ < ℓ`): bounds the average of a
nonnegative measurable function `f` on `(B(x, r) ∩ Ω) × (B(x, r) ∩ Ω)` in terms of the diagonal
inverse `nFunctionInv (diagTrace G x)` applied to the `θ`-th power of the `L^{1/θ}` modular
average. -/
theorem twoPointA1_rpow_key_estimate
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ℓ m C₁ C₂ β θ : ℝ} (hθ1 : 1 < θ) (hθℓ : θ < ℓ) (hℓm : ℓ ≤ m)
    (hC₁ : 0 < C₁) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hG : IsGenNFunction (uncurryTwoPoint G))
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    (ha1 : TwoPointA1 d Ω G β)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {r : ℝ} (hr : 0 < r)
    (hB_le : volume (Metric.ball x r) ≤ 1)
    (hE_pos : 0 < volume (Metric.ball x r ∩ Ω))
    {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nn : ∀ p, 0 ≤ f p)
    (hf_meas : AEMeasurable f
      ((volume.restrict (Metric.ball x r ∩ Ω)).prod (volume.restrict (Metric.ball x r ∩ Ω))))
    (hJ_le :
      (volume (Metric.ball x r ∩ Ω) * volume (Metric.ball x r ∩ Ω))⁻¹ *
        ∫⁻ p in (Metric.ball x r ∩ Ω) ×ˢ (Metric.ball x r ∩ Ω),
          ENNReal.ofReal (G p.1 p.2 (f p)) ^ θ⁻¹ ∂(volume.prod volume) ≤
        (volume (Metric.ball x r))⁻¹ ^ θ⁻¹) :
    let E := Metric.ball x r ∩ Ω
    let J := (volume E * volume E)⁻¹ *
      ∫⁻ p in E ×ˢ E, ENNReal.ofReal (G p.1 p.2 (f p)) ^ θ⁻¹ ∂(volume.prod volume)
    let c_β := β ^ (-(m / ℓ))
    let T₀ := max 1 ((C₁⁻¹) ^ (1 / ℓ))
    (volume E * volume E)⁻¹ *
      ∫⁻ p in E ×ˢ E, ENNReal.ofReal (f p) ∂(volume.prod volume) ≤
      ENNReal.ofReal (c_β * T₀ + (2 * c_β / β + c_β) * nFunctionInv (diagTrace G x) (J.toReal ^ θ))
    := by
  dsimp only
  set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x r
  set E : Set (EuclideanSpace ℝ (Fin d)) := B ∩ Ω
  set μE := (volume.restrict E).prod (volume.restrict E)
  set ν := (volume E * volume E)⁻¹ • μE
  set J : ℝ≥0∞ := (volume E * volume E)⁻¹ *
    ∫⁻ p in E ×ˢ E, ENNReal.ofReal (G p.1 p.2 (f p)) ^ θ⁻¹ ∂(volume.prod volume)
  set c_β : ℝ := β ^ (-(m / ℓ))
  set T₀ : ℝ := max 1 ((C₁⁻¹) ^ (1 / ℓ))
  have hθ0 : 0 < θ := zero_lt_one.trans hθ1
  have hℓ : 0 < ℓ := hθ0.trans hθℓ
  have hm : 0 < m := hℓ.trans_le hℓm
  have hB_pos : 0 < volume B := hE_pos.trans_le (measure_mono inter_subset_left)
  have hB_top : volume B ≠ ∞ := (hB_le.trans_lt ENNReal.one_lt_top).ne
  have hE_top : volume E ≠ ∞ :=
    ((measure_mono inter_subset_left).trans hB_le |>.trans_lt ENNReal.one_lt_top).ne
  have hEE_ne0 : volume E * volume E ≠ 0 := mul_ne_zero hE_pos.ne' hE_pos.ne'
  have hEE_top : volume E * volume E ≠ ∞ := ENNReal.mul_ne_top hE_top hE_top
  have hμE_eq : μE = (volume.prod volume).restrict (E ×ˢ E) := Measure.prod_restrict E E
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have hμE_univ : μE univ = volume E * volume E := by
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
    rw [show ν univ = (volume E * volume E)⁻¹ * μE univ from rfl, hμE_univ]
    exact ENNReal.inv_mul_cancel hEE_ne0 hEE_top
  have hlint_ν : ∀ F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞,
      ∫⁻ p, F p ∂ν = (volume E * volume E)⁻¹ * ∫⁻ p in E ×ˢ E, F p ∂(volume.prod volume) :=
    fun F ↦ by simp [ν, hμE_eq, lintegral_smul_measure]
  have hJ_eq : J = ∫⁻ p, ENNReal.ofReal (G p.1 p.2 (f p)) ^ θ⁻¹ ∂ν := (hlint_ν _).symm
  have hJ_top : J ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ hJ_le
    exact ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hθ0.le) (ENNReal.inv_ne_top.2 hB_pos.ne')
  set Φx : ℝ → ℝ := diagTrace G x
  have hΦx : IsNFunction Φx := hG.diagTrace.isNFunction x
  have hsc_x : HasScalingBounds Φx ℓ m := hsc.diagTrace_univ x (mem_univ x)
  have hb_x : C₁ ≤ Φx 1 := ((hb.diagTrace_univ).2.2 x (mem_univ x)).1
  set vB : ℝ := (volume B).toReal
  have hvB_pos : 0 < vB := ENNReal.toReal_pos hB_pos.ne' hB_top
  have hvB_le1 : vB ≤ 1 := by
    simpa [vB] using ENNReal.toReal_mono ENNReal.one_ne_top hB_le
  have hvB_inv_ge1 : 1 ≤ vB⁻¹ := (one_le_inv₀ hvB_pos).2 hvB_le1
  have hJ_real_le : J.toReal ≤ vB⁻¹ ^ θ⁻¹ := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hθ0.le) (ENNReal.inv_ne_top.2 hB_pos.ne')) hJ_le
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_inv] at h1
    exact h1
  set t₁ : ℝ := nFunctionInv Φx 1
  set s₁ : ℝ := nFunctionInv Φx vB⁻¹
  have ht₁_le_T₀ : t₁ ≤ T₀ := nFunctionInv_one_le_max_rpow hΦx hℓ hℓm hC₁ hsc_x hb_x
  have ht₁_pos : 0 < t₁ := hΦx.nFunctionInv_pos zero_lt_one
  have ht₁_le_s₁ : t₁ ≤ s₁ :=
    hΦx.strictMonoOn_nFunctionInv.monotoneOn zero_le_one (zero_le_one.trans hvB_inv_ge1) hvB_inv_ge1
  have hs₁_pos : 0 < s₁ := ht₁_pos.trans_le ht₁_le_s₁
  have hcβ_ge1 : 1 ≤ c_β := by
    have hexp : -(m / ℓ) ≤ 0 := neg_nonpos.2 (div_nonneg hm.le hℓ.le)
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hβ0 hβ1 hexp
  have hcβ_pos : 0 < c_β := zero_lt_one.trans_le hcβ_ge1
  have hcβ_cancel : c_β ^ ℓ * β ^ m = 1 := by
    dsimp [c_β]
    rw [← Real.rpow_mul hβ0.le, neg_mul, div_mul_cancel₀ _ hℓ.ne',
      ← Real.rpow_add hβ0, neg_add_cancel, Real.rpow_zero]
  have hT₀_nn : 0 ≤ T₀ := zero_le_one.trans (le_max_left _ _)
  have hxE : x ∈ E := ⟨Metric.mem_ball_self hr, hx⟩
  set f₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ if f p ≤ c_β * t₁ then f p else 0
  set f₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ if c_β * t₁ < f p ∧ f p ≤ c_β * s₁ then f p else 0
  set f₃ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ if c_β * s₁ < f p then f p else 0
  have hf₁_nn : ∀ p, 0 ≤ f₁ p := fun p ↦ by dsimp [f₁]; split_ifs <;> [exact hf_nn p; exact le_rfl]
  have hf₂_nn : ∀ p, 0 ≤ f₂ p := fun p ↦ by dsimp [f₂]; split_ifs <;> [exact hf_nn p; exact le_rfl]
  have hf₃_nn : ∀ p, 0 ≤ f₃ p := fun p ↦ by dsimp [f₃]; split_ifs <;> [exact hf_nn p; exact le_rfl]
  have hf_split : ∀ p, f p = f₁ p + f₂ p + f₃ p := fun p ↦ by
    dsimp [f₁, f₂, f₃]
    have hts : c_β * t₁ ≤ c_β * s₁ := mul_le_mul_of_nonneg_left ht₁_le_s₁ hcβ_pos.le
    by_cases h1 : f p ≤ c_β * t₁
    · have h2 : ¬ (c_β * t₁ < f p ∧ f p ≤ c_β * s₁) := fun h ↦ not_lt_of_ge h1 h.1
      have h3 : ¬ c_β * s₁ < f p := not_lt_of_ge (h1.trans hts)
      simp [h1, h2, h3]
    · push Not at h1
      by_cases h2 : f p ≤ c_β * s₁
      · have h3 : ¬ c_β * s₁ < f p := not_lt_of_ge h2
        simp [not_le_of_gt h1, h1, h2, h3]
      · push Not at h2
        simp [not_le_of_gt h1, not_le_of_gt h2, h2]
  have hf₁_meas : AEMeasurable f₁ μE :=
    (Measurable.ite (measurableSet_Iic (a := c_β * t₁)) measurable_id
      measurable_const).comp_aemeasurable hf_meas
  have hf₂_meas : AEMeasurable f₂ μE :=
    (Measurable.ite (measurableSet_Ioc (a := c_β * t₁) (b := c_β * s₁)) measurable_id
      measurable_const).comp_aemeasurable hf_meas
  have hf₃_meas : AEMeasurable f₃ μE :=
    (Measurable.ite (measurableSet_Ioi (a := c_β * s₁)) measurable_id
      measurable_const).comp_aemeasurable hf_meas
  have hGf_meas : AEMeasurable (fun p ↦ ENNReal.ofReal (G p.1 p.2 (f p)) ^ θ⁻¹) μE := by
    have h1 := (hG.aestronglyMeasurable_comp hf_meas.aestronglyMeasurable).aemeasurable
    exact (ENNReal.measurable_ofReal.comp_aemeasurable h1).pow_const θ⁻¹
  -- Piece 1: small values `f₁ ≤ c_β * T₀`
  have hI₁ : ∫⁻ p, ENNReal.ofReal (f₁ p) ∂ν ≤ ENNReal.ofReal (c_β * T₀) := by
    calc
      ∫⁻ p, ENNReal.ofReal (f₁ p) ∂ν ≤ ∫⁻ _, ENNReal.ofReal (c_β * T₀) ∂ν := by
        refine lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal ?_
        dsimp [f₁]
        split_ifs with h
        · exact h.trans (mul_le_mul_of_nonneg_left ht₁_le_T₀ hcβ_pos.le)
        · exact mul_nonneg hcβ_pos.le hT₀_nn
      _ = ENNReal.ofReal (c_β * T₀) := by simp [measure_univ]
  -- Piece 2: intermediate range via `(A1)` and `quasiConvex_jensen_lintegral`
  have hI₂ : ∫⁻ p, ENNReal.ofReal (f₂ p) ∂ν ≤
      ENNReal.ofReal (2 * c_β / β * nFunctionInv Φx (J.toReal ^ θ)) := by
    set φ : ℝ → ℝ := fun t ↦ (Φx t) ^ θ⁻¹
    set w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ (β / c_β) * f₂ p
    have hratio_pos : 0 < β / c_β := div_pos hβ0 hcβ_pos
    have hw_nn : ∀ p, 0 ≤ w p := fun p ↦ mul_nonneg hratio_pos.le (hf₂_nn p)
    have hf₂_le : ∀ p, f₂ p ≤ c_β * s₁ := fun p ↦ by
      dsimp [f₂]; split_ifs with h <;> [exact h.2; exact mul_nonneg hcβ_pos.le hs₁_pos.le]
    have hf₂_fin : ∫⁻ p, ENNReal.ofReal (f₂ p) ∂ν ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := c_β * s₁)) ?_
      calc
        ∫⁻ p, ENNReal.ofReal (f₂ p) ∂ν ≤ ∫⁻ _, ENNReal.ofReal (c_β * s₁) ∂ν :=
          lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (hf₂_le p)
        _ = ENNReal.ofReal (c_β * s₁) := by simp [measure_univ]
    have hφ_cont : Continuous φ :=
      (hΦx.continuous.rpow_const fun _ ↦ Or.inr (inv_nonneg.2 hθ0.le))
    have hw_meas_μE : AEMeasurable w μE := hf₂_meas.const_mul (β / c_β)
    have hφw_meas_μE : AEMeasurable (fun p ↦ ENNReal.ofReal (φ (w p))) μE :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hφ_cont.measurable.comp_aemeasurable hw_meas_μE)
    have hφw_ae : (fun p ↦ ENNReal.ofReal (φ (w p))) ≤ᵐ[μE]
        (fun p ↦ ENNReal.ofReal (G p.1 p.2 (f p)) ^ θ⁻¹) := by
      rw [hμE_eq] at hφw_meas_μE hGf_meas ⊢
      refine ae_restrict_le_of_forall_mem hφw_meas_μE hGf_meas fun p hp ↦ ?_
      have hGnn : 0 ≤ G p.1 p.2 (f p) := (hG.isNFunction p).nonneg (f p)
      rw [ENNReal.ofReal_rpow_of_nonneg hGnn (inv_nonneg.2 hθ0.le)]
      apply ENNReal.ofReal_le_ofReal
      by_cases hmid : c_β * t₁ < f p ∧ f p ≤ c_β * s₁
      · set t' : ℝ := f p / c_β
        have ht'_gt : t₁ < t' := (lt_div_iff₀ hcβ_pos).2 (by simpa [mul_comm] using hmid.1)
        have ht'_le : t' ≤ s₁ := (div_le_iff₀ hcβ_pos).2 (by simpa [mul_comm] using hmid.2)
        have ht'_nn : 0 ≤ t' := (ht₁_pos.trans ht'_gt).le
        have hΦt'_lo : 1 ≤ Φx t' := by
          have := hΦx.strictMonoOn_Ici.monotoneOn ht₁_pos.le ht'_nn ht'_gt.le
          rwa [hΦx.apply_nFunctionInv zero_le_one] at this
        have hΦt'_hi : Φx t' ≤ vB⁻¹ := by
          have := hΦx.strictMonoOn_Ici.monotoneOn ht'_nn hs₁_pos.le ht'_le
          rwa [hΦx.apply_nFunctionInv (inv_nonneg.2 hvB_pos.le)] at this
        have ha1_pt := (ha1.2.2 x r hr hB_le p.1 hp.1 p.2 hp.2 x hxE t' ht'_nn).1 hΦt'_lo hΦt'_hi
        have ht'_le_fp : t' ≤ f p := div_le_self (hf_nn p) hcβ_ge1
        have hG_mono : G p.1 p.2 t' ≤ G p.1 p.2 (f p) :=
          (hG.isNFunction p).strictMonoOn_Ici.monotoneOn ht'_nn (hf_nn p) ht'_le_fp
        have hw_eq : w p = β * t' := by
          simp only [w, f₂, t', hmid, and_self, ↓reduceIte]
          ring
        rw [hw_eq]
        exact Real.rpow_le_rpow (hΦx.nonneg _) (ha1_pt.trans hG_mono) (inv_nonneg.2 hθ0.le)
      · have hw0 : w p = 0 := by simp [w, f₂, hmid]
        rw [hw0]
        dsimp [φ]
        rw [hΦx.map_zero, Real.zero_rpow (inv_ne_zero hθ0.ne')]
        exact Real.rpow_nonneg hGnn _
    have hφw_le_J : ∫⁻ p, ENNReal.ofReal (φ (w p)) ∂ν ≤ J := by
      rw [hJ_eq]
      exact lintegral_mono_ae ((Measure.absolutelyContinuous_of_le_smul le_rfl).ae_le hφw_ae)
    have hφw_fin : ∫⁻ p, ENNReal.ofReal (φ (w p)) ∂ν ≠ ∞ := ne_top_of_le_ne_top hJ_top hφw_le_J
    have hw_meas_ν : AEMeasurable (fun p ↦ ENNReal.ofReal (w p)) ν :=
      (ENNReal.measurable_ofReal.comp_aemeasurable hw_meas_μE).mono_ac
        (Measure.absolutelyContinuous_of_le_smul le_rfl)
    have hφ0 : φ 0 = 0 := by
      dsimp [φ]; rw [hΦx.map_zero, Real.zero_rpow (inv_ne_zero hθ0.ne')]
    have hjensen := quasiConvex_jensen_lintegral hφ0
      (fun t _ ↦ Real.rpow_nonneg (hΦx.nonneg t) _)
      (monotoneOn_rpow_inv_div_of_scaling hΦx hθ0 hθℓ hℓm hsc_x)
      hw_nn hw_meas_ν hφw_fin
    have hφ_le_J : φ ((∫⁻ p, ENNReal.ofReal (w p) ∂ν).toReal / 2) ≤ J.toReal :=
      hjensen.trans (ENNReal.toReal_mono hJ_top hφw_le_J)
    set I₂ : ℝ := (∫⁻ p, ENNReal.ofReal (f₂ p) ∂ν).toReal
    have hI₂_nn : 0 ≤ I₂ := ENNReal.toReal_nonneg
    have hw_int : (∫⁻ p, ENNReal.ofReal (w p) ∂ν).toReal = (β / c_β) * I₂ := by
      have heq : (fun p ↦ ENNReal.ofReal (w p)) =
          fun p ↦ ENNReal.ofReal (β / c_β) * ENNReal.ofReal (f₂ p) := by
        ext p; exact ENNReal.ofReal_mul hratio_pos.le
      rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hratio_pos.le]
    have harg_nn : 0 ≤ (β / (2 * c_β)) * I₂ := by positivity
    have harg_eq : (∫⁻ p, ENNReal.ofReal (w p) ∂ν).toReal / 2 = (β / (2 * c_β)) * I₂ := by
      rw [hw_int]; ring
    rw [harg_eq] at hφ_le_J
    have hΦ_le : Φx ((β / (2 * c_β)) * I₂) ≤ J.toReal ^ θ := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (hΦx.nonneg _) _) hφ_le_J hθ0.le
      rwa [← Real.rpow_mul (hΦx.nonneg _), inv_mul_cancel₀ hθ0.ne', Real.rpow_one] at h
    have hinv_le : (β / (2 * c_β)) * I₂ ≤ nFunctionInv Φx (J.toReal ^ θ) := by
      have h := hΦx.strictMonoOn_nFunctionInv.monotoneOn (hΦx.nonneg _)
        (Real.rpow_nonneg ENNReal.toReal_nonneg θ) hΦ_le
      rwa [hΦx.nFunctionInv_apply, abs_of_nonneg harg_nn] at h
    have hI₂_le : I₂ ≤ (2 * c_β / β) * nFunctionInv Φx (J.toReal ^ θ) := by
      have hpos : 0 < 2 * c_β / β := by positivity
      calc
        I₂ = (2 * c_β / β) * ((β / (2 * c_β)) * I₂) := by field_simp [hβ0.ne', hcβ_pos.ne']
        _ ≤ (2 * c_β / β) * nFunctionInv Φx (J.toReal ^ θ) :=
          mul_le_mul_of_nonneg_left hinv_le hpos.le
    rw [← ENNReal.ofReal_toReal hf₂_fin]
    exact ENNReal.ofReal_le_ofReal hI₂_le
  -- Piece 3: large values `f₃ > c_β * s₁`
  have hI₃ : ∫⁻ p, ENNReal.ofReal (f₃ p) ∂ν ≤
      ENNReal.ofReal (c_β * nFunctionInv Φx (J.toReal ^ θ)) := by
    have hcoeff_nn : 0 ≤ c_β * s₁ * vB ^ θ⁻¹ := by positivity
    have hf₃_ae : (fun p ↦ ENNReal.ofReal (f₃ p)) ≤ᵐ[μE]
        (fun p ↦ ENNReal.ofReal (c_β * s₁ * vB ^ θ⁻¹) *
          ENNReal.ofReal (G p.1 p.2 (f p)) ^ θ⁻¹) := by
      have hf₃_e_meas : AEMeasurable (fun p ↦ ENNReal.ofReal (f₃ p)) μE :=
        ENNReal.measurable_ofReal.comp_aemeasurable hf₃_meas
      have hrhs_meas : AEMeasurable
          (fun p ↦ ENNReal.ofReal (c_β * s₁ * vB ^ θ⁻¹) *
            ENNReal.ofReal (G p.1 p.2 (f p)) ^ θ⁻¹) μE :=
        hGf_meas.const_mul _
      rw [hμE_eq] at hf₃_e_meas hrhs_meas ⊢
      refine ae_restrict_le_of_forall_mem hf₃_e_meas hrhs_meas fun p hp ↦ ?_
      have hGnn : 0 ≤ G p.1 p.2 (f p) := (hG.isNFunction p).nonneg (f p)
      rw [ENNReal.ofReal_rpow_of_nonneg hGnn (inv_nonneg.2 hθ0.le),
        ← ENNReal.ofReal_mul hcoeff_nn]
      apply ENNReal.ofReal_le_ofReal
      by_cases hbig : c_β * s₁ < f p
      · have hΦs₁ : Φx s₁ = vB⁻¹ := hΦx.apply_nFunctionInv (inv_nonneg.2 hvB_pos.le)
        have ha1_s₁ : Φx (β * s₁) ≤ G p.1 p.2 s₁ :=
          (ha1.2.2 x r hr hB_le p.1 hp.1 p.2 hp.2 x hxE s₁ hs₁_pos.le).1
            (hvB_inv_ge1.trans_eq hΦs₁.symm) hΦs₁.le
        have hsc_β : β ^ m * vB⁻¹ ≤ Φx (β * s₁) := by
          have h := (hasScalingBounds_iff.1 hsc_x s₁ hs₁_pos.le β hβ0.le).1
          rwa [simonenkoLower_of_le_one hℓ hℓm hβ0.le hβ1, hΦs₁, mul_comm s₁ β] at h
        have hG_at_cs₁ : vB⁻¹ ≤ G p.1 p.2 (c_β * s₁) := by
          have h := (hasScalingBounds_iff.1 (hsc p (mem_univ p)) s₁ hs₁_pos.le c_β hcβ_pos.le).1
          rw [simonenkoLower_of_one_le hℓm hcβ_ge1, mul_comm s₁ c_β] at h
          calc
            vB⁻¹ = (c_β ^ ℓ * β ^ m) * vB⁻¹ := by rw [hcβ_cancel, one_mul]
            _ = c_β ^ ℓ * (β ^ m * vB⁻¹) := by ring
            _ ≤ c_β ^ ℓ * Φx (β * s₁) :=
              mul_le_mul_of_nonneg_left hsc_β (Real.rpow_nonneg hcβ_pos.le ℓ)
            _ ≤ c_β ^ ℓ * G p.1 p.2 s₁ :=
              mul_le_mul_of_nonneg_left ha1_s₁ (Real.rpow_nonneg hcβ_pos.le ℓ)
            _ ≤ G p.1 p.2 (c_β * s₁) := h
        set lam : ℝ := f p / (c_β * s₁)
        have hcs₁_pos : 0 < c_β * s₁ := mul_pos hcβ_pos hs₁_pos
        have hlam1 : 1 ≤ lam := (one_le_div hcs₁_pos).2 hbig.le
        have hlam0 : 0 ≤ lam := zero_le_one.trans hlam1
        have hfp_eq : (c_β * s₁) * lam = f p := mul_div_cancel₀ _ hcs₁_pos.ne'
        have hG_fp : lam ^ ℓ * vB⁻¹ ≤ G p.1 p.2 (f p) := by
          have h := (hasScalingBounds_iff.1 (hsc p (mem_univ p))
            (c_β * s₁) hcs₁_pos.le lam hlam0).1
          rw [simonenkoLower_of_one_le hℓm hlam1, hfp_eq] at h
          exact (mul_le_mul_of_nonneg_left hG_at_cs₁ (Real.rpow_nonneg hlam0 ℓ)).trans h
        have hrpow : lam ^ (ℓ / θ) * vB⁻¹ ^ θ⁻¹ ≤ (G p.1 p.2 (f p)) ^ θ⁻¹ := by
          have h := Real.rpow_le_rpow
            (mul_nonneg (Real.rpow_nonneg hlam0 ℓ) (inv_nonneg.2 hvB_pos.le))
            hG_fp (inv_nonneg.2 hθ0.le)
          rwa [Real.mul_rpow (Real.rpow_nonneg hlam0 ℓ) (inv_nonneg.2 hvB_pos.le),
            ← Real.rpow_mul hlam0, ← div_eq_mul_inv] at h
        have hlam_pow : lam ≤ lam ^ (ℓ / θ) := by
          have h1le : 1 ≤ ℓ / θ := (one_le_div hθ0).2 hθℓ.le
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlam1 h1le
        have hstep : lam * vB⁻¹ ^ θ⁻¹ ≤ (G p.1 p.2 (f p)) ^ θ⁻¹ :=
          (mul_le_mul_of_nonneg_right hlam_pow (Real.rpow_nonneg (inv_nonneg.2 hvB_pos.le) _)).trans
            hrpow
        have hvB_cancel : vB ^ θ⁻¹ * vB⁻¹ ^ θ⁻¹ = 1 := by
          rw [Real.inv_rpow hvB_pos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hvB_pos _).ne']
        have hf₃_eq : f₃ p = f p := by simp [f₃, hbig]
        rw [hf₃_eq]
        calc
          f p = (c_β * s₁ * vB ^ θ⁻¹) * (lam * vB⁻¹ ^ θ⁻¹) := by
            calc
              f p = (c_β * s₁) * lam * (vB ^ θ⁻¹ * vB⁻¹ ^ θ⁻¹) := by
                rw [hfp_eq, hvB_cancel, mul_one]
              _ = (c_β * s₁ * vB ^ θ⁻¹) * (lam * vB⁻¹ ^ θ⁻¹) := by ring
          _ ≤ (c_β * s₁ * vB ^ θ⁻¹) * (G p.1 p.2 (f p)) ^ θ⁻¹ :=
            mul_le_mul_of_nonneg_left hstep hcoeff_nn
      · have hf₃0 : f₃ p = 0 := by simp [f₃, hbig]
        rw [hf₃0]
        exact mul_nonneg hcoeff_nn (Real.rpow_nonneg ((hG.isNFunction p).nonneg (f p)) _)
    have hint₃ : ∫⁻ p, ENNReal.ofReal (f₃ p) ∂ν ≤
        ENNReal.ofReal (c_β * s₁ * vB ^ θ⁻¹) * J := by
      rw [hJ_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono_ae ((Measure.absolutelyContinuous_of_le_smul le_rfl).ae_le hf₃_ae)
    have hmul_eq : ENNReal.ofReal (c_β * s₁ * vB ^ θ⁻¹) * J =
        ENNReal.ofReal (c_β * (s₁ * vB ^ θ⁻¹ * J.toReal)) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hJ_top, ← ENNReal.ofReal_mul hcoeff_nn]
      congr 1; ring
    rw [hmul_eq] at hint₃
    refine hint₃.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hcβ_pos.le))
    exact mul_rpow_inv_mul_le_nFunctionInv hΦx hθ0 hθℓ hℓm hsc_x hvB_pos
      ENNReal.toReal_nonneg hJ_real_le
  -- Combine the three pieces
  have hsum_eq : ∫⁻ p, ENNReal.ofReal (f p) ∂ν =
      (∫⁻ p, ENNReal.ofReal (f₁ p) ∂ν) + (∫⁻ p, ENNReal.ofReal (f₂ p) ∂ν) +
        (∫⁻ p, ENNReal.ofReal (f₃ p) ∂ν) := by
    have hpt : (fun p ↦ ENNReal.ofReal (f p)) =
        fun p ↦ ENNReal.ofReal (f₁ p) + ENNReal.ofReal (f₂ p) + ENNReal.ofReal (f₃ p) := by
      ext p
      rw [hf_split p, ENNReal.ofReal_add (add_nonneg (hf₁_nn p) (hf₂_nn p)) (hf₃_nn p),
        ENNReal.ofReal_add (hf₁_nn p) (hf₂_nn p)]
    have hm1 : AEMeasurable (fun p ↦ ENNReal.ofReal (f₁ p)) ν :=
      (ENNReal.measurable_ofReal.comp_aemeasurable hf₁_meas).mono_ac
        (Measure.absolutelyContinuous_of_le_smul le_rfl)
    have hm2 : AEMeasurable (fun p ↦ ENNReal.ofReal (f₂ p)) ν :=
      (ENNReal.measurable_ofReal.comp_aemeasurable hf₂_meas).mono_ac
        (Measure.absolutelyContinuous_of_le_smul le_rfl)
    have hm12 : AEMeasurable (fun p ↦ ENNReal.ofReal (f₁ p) + ENNReal.ofReal (f₂ p)) ν :=
      hm1.add hm2
    rw [hpt, lintegral_add_left' hm12, lintegral_add_left' hm1]
  rw [← hlint_ν, hsum_eq]
  have h3 := add_le_add (add_le_add hI₁ hI₂) hI₃
  have hnn1 : 0 ≤ c_β * T₀ := mul_nonneg hcβ_pos.le hT₀_nn
  have hnn2 : 0 ≤ (2 * c_β / β) * nFunctionInv Φx (J.toReal ^ θ) :=
    mul_nonneg (by positivity) (hΦx.nFunctionInv_nonneg _)
  have hnn3 : 0 ≤ c_β * nFunctionInv Φx (J.toReal ^ θ) :=
    mul_nonneg hcβ_pos.le (hΦx.nFunctionInv_nonneg _)
  rw [← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3] at h3
  refine h3.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring

end TwoPointA1KeyEstimate

/-! ### 3. Dyadic Hedberg--Orlicz summation inequality -/

section DyadicHedberg

private lemma sum_geom_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, q ^ j ≤ (1 - q)⁻¹ := by
  have hpos : 0 < 1 - q := sub_pos.2 hq1
  rw [geom_sum_eq hq1.ne, div_eq_mul_inv]
  have h1 : (q ^ N - 1) * (q - 1)⁻¹ = (1 - q ^ N) * (1 - q)⁻¹ := by
    field_simp [hpos.ne', sub_ne_zero.2 hq1.ne]
    ring
  rw [h1]
  calc
    (1 - q ^ N) * (1 - q)⁻¹ ≤ 1 * (1 - q)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hq0 N]) (inv_nonneg.2 hpos.le)
    _ = (1 - q)⁻¹ := one_mul _

/-- Dyadic Hedberg--Orlicz summation bound: if `a_k ≤ min(Λ, (ω r_k^d)⁻¹)` along dyadic radii
`r_k = 2⁻¹^k R₀`, then `∑_{k < N} r_k^s Φ⁻¹(a_k)` is controlled by `(Φ^*)⁻¹(Λ)` up to an
explicit constant depending only on `(d, s, ℓ, m, ω)`. -/
theorem sum_dyadic_rpow_nFunctionInv_le_fracSobolevConjugateInv
    {d : ℕ} (hd : 0 < d) {s ℓ m R₀ ω Λ : ℝ}
    (hs : 0 < s) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hm_crit : s * m < (d : ℝ))
    (hR₀ : 0 < R₀) (hω : 0 < ω) (hΛ : 0 ≤ Λ)
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hsc : HasScalingBounds Φ ℓ m)
    {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k) (ha_le : ∀ k, a k ≤ Λ)
    (ha_vol : ∀ k, a k ≤ (ω * ((2 : ℝ)⁻¹ ^ k * R₀) ^ d)⁻¹) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ k * R₀) ^ s * nFunctionInv Φ (a k) ≤
      ((1 - (2 : ℝ) ^ (-s))⁻¹ + (1 - (2 : ℝ) ^ (s - (d : ℝ) / m))⁻¹) *
        ω ^ (-(s / (d : ℝ))) * (fracSobolevConjugateExp d s ℓ)⁻¹ *
        fracSobolevConjugateInv d s Φ Λ := by
  rcases eq_or_lt_of_le hΛ with rfl | hΛ_pos
  · have hzero : ∀ k, a k = 0 := fun k ↦ le_antisymm (ha_le k) (ha_nn k)
    simp [hzero]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hm : 0 < m := hℓ.trans_le hℓm
  have hℓ_crit : s * ℓ < (d : ℝ) := (mul_le_mul_of_nonneg_left hℓm hs.le).trans_lt hm_crit
  have hExp_pos : 0 < fracSobolevConjugateExp d s ℓ := fracSobolevConjugateExp_pos hs hℓ hℓ_crit
  have hdt : FracDonaldsonTrudinger d s Φ := hsc.fracDonaldsonTrudinger hd hs hΦ hℓ hℓm hm_crit
  set q₁ : ℝ := (2 : ℝ) ^ (-s)
  set q₂ : ℝ := (2 : ℝ) ^ (s - (d : ℝ) / m)
  have hq₁_pos : 0 < q₁ := Real.rpow_pos_of_pos zero_lt_two _
  have hq₁_lt1 : q₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hs)
  have hq₂_pos : 0 < q₂ := Real.rpow_pos_of_pos zero_lt_two _
  have hq₂_lt1 : q₂ < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ?_
    rw [sub_lt_zero, lt_div_iff₀ hm]
    exact hm_crit
  set B : ℝ := ω ^ (-(s / (d : ℝ))) * (fracSobolevConjugateExp d s ℓ)⁻¹ *
    fracSobolevConjugateInv d s Φ Λ
  have hB_nn : 0 ≤ B := by
    have h1 := fracSobolevConjugateInv_nonneg (d := d) (s := s) hΦ Λ
    have h2 : 0 ≤ ω ^ (-(s / (d : ℝ))) := Real.rpow_nonneg hω.le _
    exact mul_nonneg (mul_nonneg h2 (inv_nonneg.2 hExp_pos.le)) h1
  set r : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k * R₀
  have hr_pos : ∀ k, 0 < r k := fun k ↦ mul_pos (pow_pos (inv_pos.2 zero_lt_two) k) hR₀
  set R : ℝ := (ω * Λ) ^ (-(1 / (d : ℝ)))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (mul_pos hω hΛ_pos) _
  have hR_pow_d : R ^ d = (ω * Λ)⁻¹ := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos hω hΛ_pos).le, neg_mul,
      one_div_mul_cancel hd_pos.ne', Real.rpow_neg_one]
  have hR_rpow_s : R ^ s = ω ^ (-(s / (d : ℝ))) * Λ ^ (-(s / (d : ℝ))) := by
    dsimp [R]
    rw [← Real.rpow_mul (mul_pos hω hΛ_pos).le,
      show -(1 / (d : ℝ)) * s = -(s / (d : ℝ)) by ring,
      Real.mul_rpow hω.le hΛ_pos.le]
  set S_small := (Finset.range N).filter (fun k ↦ r k ≤ R)
  set S_large := (Finset.range N).filter (fun k ↦ ¬ r k ≤ R)
  have hsplit :
      ∑ k ∈ Finset.range N, (r k) ^ s * nFunctionInv Φ (a k) =
        (∑ k ∈ S_small, (r k) ^ s * nFunctionInv Φ (a k)) +
        (∑ k ∈ S_large, (r k) ^ s * nFunctionInv Φ (a k)) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun k ↦ r k ≤ R) _).symm
  -- Bound on small scales `r k ≤ R`
  have hsmall : ∑ k ∈ S_small, (r k) ^ s * nFunctionInv Φ (a k) ≤ (1 - q₁)⁻¹ * B := by
    by_cases hne : S_small.Nonempty
    · set k₀ := S_small.min' hne
      have hk₀_mem : k₀ ∈ S_small := Finset.min'_mem S_small hne
      have hk₀_leR : r k₀ ≤ R := (Finset.mem_filter.1 hk₀_mem).2
      have hterm : ∀ k ∈ S_small,
          (r k) ^ s * nFunctionInv Φ (a k) ≤ q₁ ^ (k - k₀) * (R ^ s * nFunctionInv Φ Λ) := by
        intro k hk
        have hk₀_le : k₀ ≤ k := Finset.min'_le S_small k hk
        have hrk : r k ≤ (2 : ℝ)⁻¹ ^ (k - k₀) * R := by
          have heq : r k = (2 : ℝ)⁻¹ ^ (k - k₀) * r k₀ := by
            dsimp [r]
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk₀_le]
          rw [heq]
          exact mul_le_mul_of_nonneg_left hk₀_leR (pow_nonneg (inv_nonneg.2 zero_le_two) _)
        have hrk_s : (r k) ^ s ≤ q₁ ^ (k - k₀) * R ^ s := by
          have hpow : ((2 : ℝ)⁻¹ ^ (k - k₀)) ^ s = q₁ ^ (k - k₀) := by
            dsimp [q₁]
            rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two,
              ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
            congr 1; ring
          calc
            (r k) ^ s ≤ ((2 : ℝ)⁻¹ ^ (k - k₀) * R) ^ s :=
              Real.rpow_le_rpow (hr_pos k).le hrk hs.le
            _ = ((2 : ℝ)⁻¹ ^ (k - k₀)) ^ s * R ^ s :=
              Real.mul_rpow (pow_nonneg (inv_nonneg.2 zero_le_two) _) hR_pos.le
            _ = q₁ ^ (k - k₀) * R ^ s := by rw [hpow]
        have hinv_le : nFunctionInv Φ (a k) ≤ nFunctionInv Φ Λ :=
          hΦ.strictMonoOn_nFunctionInv.monotoneOn (ha_nn k) hΛ_pos.le (ha_le k)
        calc
          (r k) ^ s * nFunctionInv Φ (a k)
              ≤ (q₁ ^ (k - k₀) * R ^ s) * nFunctionInv Φ Λ :=
                mul_le_mul hrk_s hinv_le (hΦ.nFunctionInv_nonneg _)
                  (mul_nonneg (pow_nonneg hq₁_pos.le _) (Real.rpow_nonneg hR_pos.le _))
          _ = q₁ ^ (k - k₀) * (R ^ s * nFunctionInv Φ Λ) := by ring
      have hgeom : ∑ k ∈ S_small, q₁ ^ (k - k₀) ≤ (1 - q₁)⁻¹ := by
        calc
          ∑ k ∈ S_small, q₁ ^ (k - k₀)
              = ∑ j ∈ S_small.image (fun k ↦ k - k₀), q₁ ^ j := by
                refine (Finset.sum_image fun x hx y hy hxy ↦ ?_).symm
                have hx0 : k₀ ≤ x := Finset.min'_le S_small x hx
                have hy0 : k₀ ≤ y := Finset.min'_le S_small y hy
                omega
          _ ≤ ∑ j ∈ Finset.range N, q₁ ^ j := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ pow_nonneg hq₁_pos.le _
                intro j hj
                rcases Finset.mem_image.1 hj with ⟨k, hk, rfl⟩
                have hkN : k < N := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
                exact Finset.mem_range.2 (Nat.lt_of_le_of_lt (Nat.sub_le k k₀) hkN)
          _ ≤ (1 - q₁)⁻¹ := sum_geom_le_inv_one_sub hq₁_pos.le hq₁_lt1 N
      have hB_ge : R ^ s * nFunctionInv Φ Λ ≤ B := by
        have hbd := (hsc.fracSobolevConjugateInv_bounds hd hs hΦ hℓ hℓm hm_crit hΛ_pos).1
        have hbd' : Λ ^ (-(s / (d : ℝ))) * nFunctionInv Φ Λ ≤
            (fracSobolevConjugateExp d s ℓ)⁻¹ * fracSobolevConjugateInv d s Φ Λ := by
          rw [inv_mul_eq_div, le_div_iff₀ hExp_pos, mul_comm]
          exact hbd
        rw [hR_rpow_s, mul_assoc]
        dsimp [B]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hbd' (Real.rpow_nonneg hω.le _)
      calc
        ∑ k ∈ S_small, (r k) ^ s * nFunctionInv Φ (a k)
            ≤ ∑ k ∈ S_small, q₁ ^ (k - k₀) * (R ^ s * nFunctionInv Φ Λ) :=
              Finset.sum_le_sum hterm
        _ = (∑ k ∈ S_small, q₁ ^ (k - k₀)) * (R ^ s * nFunctionInv Φ Λ) :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ (1 - q₁)⁻¹ * B :=
              mul_le_mul hgeom hB_ge
                (mul_nonneg (Real.rpow_nonneg hR_pos.le _) (hΦ.nFunctionInv_nonneg _))
                (inv_nonneg.2 (sub_pos.2 hq₁_lt1).le)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      exact mul_nonneg (inv_nonneg.2 (sub_pos.2 hq₁_lt1).le) hB_nn
  -- Bound on large scales `r k > R`
  have hlarge : ∑ k ∈ S_large, (r k) ^ s * nFunctionInv Φ (a k) ≤ (1 - q₂)⁻¹ * B := by
    by_cases hne : S_large.Nonempty
    · set k₁ := S_large.max' hne
      have hk₁_mem : k₁ ∈ S_large := Finset.max'_mem S_large hne
      have hk₁_gtR : R < r k₁ := lt_of_not_ge (Finset.mem_filter.1 hk₁_mem).2
      set τ : ℕ → ℝ := fun k ↦ (ω * (r k) ^ d)⁻¹
      have hτ_pos : ∀ k, 0 < τ k := fun k ↦ inv_pos.2 (mul_pos hω (pow_pos (hr_pos k) d))
      have hτk₁_lt : τ k₁ < Λ := by
        have hpow_lt : R ^ d < (r k₁) ^ d := pow_lt_pow_left₀ hk₁_gtR hR_pos.le hd.ne'
        have hmul_lt : ω * R ^ d < ω * (r k₁) ^ d := mul_lt_mul_of_pos_left hpow_lt hω
        have hinv := inv_strictAnti₀ (mul_pos hω (pow_pos hR_pos d)) hmul_lt
        have hR_inv : (ω * R ^ d)⁻¹ = Λ := by
          rw [hR_pow_d, mul_inv, inv_inv, inv_mul_cancel_left₀ hω.ne']
        simpa [τ, hR_inv] using hinv
      have hterm : ∀ k ∈ S_large,
          (r k) ^ s * nFunctionInv Φ (a k) ≤
            q₂ ^ (k₁ - k) * ((r k₁) ^ s * nFunctionInv Φ (τ k₁)) := by
        intro k hk
        have hk_le : k ≤ k₁ := Finset.le_max' S_large k hk
        set j : ℕ := k₁ - k
        have hrk_eq : r k = (2 : ℝ) ^ j * r k₁ := by
          dsimp [r]
          have h1 : (2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ k₁ = (2 : ℝ)⁻¹ ^ k := by
            rw [show k₁ = j + k by omega, pow_add, ← mul_assoc, ← mul_pow,
              mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
          calc
            (2 : ℝ)⁻¹ ^ k * R₀ = ((2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ k₁) * R₀ := by rw [h1]
            _ = (2 : ℝ) ^ j * ((2 : ℝ)⁻¹ ^ k₁ * R₀) := by ring
        have hτk_eq : τ k = τ k₁ * ((2 : ℝ) ^ (-(d : ℝ))) ^ j := by
          dsimp [τ]
          rw [hrk_eq, mul_pow, show ω * (((2 : ℝ) ^ j) ^ d * (r k₁) ^ d) =
            (ω * (r k₁) ^ d) * ((2 : ℝ) ^ j) ^ d by ring, mul_inv]
          congr 1
          rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two,
            ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_mul]
          congr 1; ring
        have hu_le1 : ((2 : ℝ) ^ (-(d : ℝ))) ^ j ≤ 1 := by
          refine pow_le_one₀ (Real.rpow_nonneg zero_le_two _) ?_
          exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 hd_pos.le)
        have hinv_a : nFunctionInv Φ (a k) ≤ nFunctionInv Φ (τ k) :=
          hΦ.strictMonoOn_nFunctionInv.monotoneOn (ha_nn k) (hτ_pos k).le (ha_vol k)
        have hinv_sc : nFunctionInv Φ (τ k) ≤
            ((2 : ℝ) ^ (-(d : ℝ) / m)) ^ j * nFunctionInv Φ (τ k₁) := by
          rw [hτk_eq]
          have hsc_inv := (hsc.nFunctionInv_mul_bounds hΦ hℓ hℓm (hτ_pos k₁).le
            (pow_nonneg (Real.rpow_nonneg zero_le_two (-(d : ℝ))) j)).2
          rw [simonenkoUpper_of_le_one (one_div_pos.2 hm) (one_div_le_one_div_of_le hℓ hℓm)
            (pow_nonneg (Real.rpow_nonneg zero_le_two (-(d : ℝ))) j) hu_le1] at hsc_inv
          have hexp : (((2 : ℝ) ^ (-(d : ℝ))) ^ j) ^ (1 / m) =
              ((2 : ℝ) ^ (-(d : ℝ) / m)) ^ j := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
            congr 1; ring
          rwa [hexp] at hsc_inv
        have hrk_s : (r k) ^ s = ((2 : ℝ) ^ s) ^ j * (r k₁) ^ s := by
          rw [hrk_eq, Real.mul_rpow (pow_nonneg zero_le_two j) (hr_pos k₁).le,
            ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
          congr 2; ring
        have hq₂_eq : ((2 : ℝ) ^ s) ^ j * ((2 : ℝ) ^ (-(d : ℝ) / m)) ^ j = q₂ ^ j := by
          dsimp [q₂]
          rw [← mul_pow, ← Real.rpow_add zero_lt_two]
          congr 2; ring
        calc
          (r k) ^ s * nFunctionInv Φ (a k)
              ≤ (r k) ^ s * nFunctionInv Φ (τ k) :=
                mul_le_mul_of_nonneg_left hinv_a (Real.rpow_nonneg (hr_pos k).le _)
          _ ≤ (((2 : ℝ) ^ s) ^ j * (r k₁) ^ s) *
                (((2 : ℝ) ^ (-(d : ℝ) / m)) ^ j * nFunctionInv Φ (τ k₁)) := by
                rw [hrk_s]
                exact mul_le_mul_of_nonneg_left hinv_sc
                  (mul_nonneg (pow_nonneg (Real.rpow_nonneg zero_le_two _) j)
                    (Real.rpow_nonneg (hr_pos k₁).le _))
          _ = (((2 : ℝ) ^ s) ^ j * ((2 : ℝ) ^ (-(d : ℝ) / m)) ^ j) *
                ((r k₁) ^ s * nFunctionInv Φ (τ k₁)) := by ring
          _ = q₂ ^ j * ((r k₁) ^ s * nFunctionInv Φ (τ k₁)) := by rw [hq₂_eq]
      have hgeom : ∑ k ∈ S_large, q₂ ^ (k₁ - k) ≤ (1 - q₂)⁻¹ := by
        calc
          ∑ k ∈ S_large, q₂ ^ (k₁ - k)
              = ∑ j ∈ S_large.image (fun k ↦ k₁ - k), q₂ ^ j := by
                refine (Finset.sum_image fun x hx y hy hxy ↦ ?_).symm
                have hx1 : x ≤ k₁ := Finset.le_max' S_large x hx
                have hy1 : y ≤ k₁ := Finset.le_max' S_large y hy
                omega
          _ ≤ ∑ j ∈ Finset.range (k₁ + 1), q₂ ^ j := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ pow_nonneg hq₂_pos.le _
                intro j hj
                rcases Finset.mem_image.1 hj with ⟨k, _, rfl⟩
                exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.sub_le k₁ k))
          _ ≤ (1 - q₂)⁻¹ := sum_geom_le_inv_one_sub hq₂_pos.le hq₂_lt1 (k₁ + 1)
      have hB_ge : (r k₁) ^ s * nFunctionInv Φ (τ k₁) ≤ B := by
        have hrk₁_s : (r k₁) ^ s = ω ^ (-(s / (d : ℝ))) * (τ k₁) ^ (-(s / (d : ℝ))) := by
          have hpow : (ω * τ k₁)⁻¹ = (r k₁) ^ d := by
            dsimp [τ]
            rw [mul_inv, inv_inv, inv_mul_cancel_left₀ hω.ne']
          have h1 : r k₁ = (ω * τ k₁) ^ (-(1 / (d : ℝ))) := by
            have h2 : ((ω * τ k₁) ^ (-(1 / (d : ℝ)))) ^ (d : ℝ) = (r k₁) ^ (d : ℝ) := by
              rw [← Real.rpow_mul (mul_pos hω (hτ_pos k₁)).le, neg_mul,
                one_div_mul_cancel hd_pos.ne', Real.rpow_neg_one, Real.rpow_natCast, hpow]
            exact (Real.rpow_left_inj (hr_pos k₁).le
              (Real.rpow_nonneg (mul_pos hω (hτ_pos k₁)).le _) hd_pos.ne').1 h2.symm
          rw [h1, ← Real.rpow_mul (mul_pos hω (hτ_pos k₁)).le,
            show -(1 / (d : ℝ)) * s = -(s / (d : ℝ)) by ring,
            Real.mul_rpow hω.le (hτ_pos k₁).le]
        have hbd := (hsc.fracSobolevConjugateInv_bounds hd hs hΦ hℓ hℓm hm_crit (hτ_pos k₁)).1
        have hbd' : (τ k₁) ^ (-(s / (d : ℝ))) * nFunctionInv Φ (τ k₁) ≤
            (fracSobolevConjugateExp d s ℓ)⁻¹ * fracSobolevConjugateInv d s Φ (τ k₁) := by
          rw [inv_mul_eq_div, le_div_iff₀ hExp_pos, mul_comm]
          exact hbd
        have hmono : fracSobolevConjugateInv d s Φ (τ k₁) ≤ fracSobolevConjugateInv d s Φ Λ :=
          (strictMonoOn_fracSobolevConjugateInv hΦ hdt).monotoneOn
            (hτ_pos k₁).le hΛ_pos.le hτk₁_lt.le
        rw [hrk₁_s, mul_assoc]
        dsimp [B]
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (hbd'.trans ?_) (Real.rpow_nonneg hω.le _)
        exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 hExp_pos.le)
      calc
        ∑ k ∈ S_large, (r k) ^ s * nFunctionInv Φ (a k)
            ≤ ∑ k ∈ S_large, q₂ ^ (k₁ - k) * ((r k₁) ^ s * nFunctionInv Φ (τ k₁)) :=
              Finset.sum_le_sum hterm
        _ = (∑ k ∈ S_large, q₂ ^ (k₁ - k)) * ((r k₁) ^ s * nFunctionInv Φ (τ k₁)) :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ (1 - q₂)⁻¹ * B :=
              mul_le_mul hgeom hB_ge
                (mul_nonneg (Real.rpow_nonneg (hr_pos k₁).le _) (hΦ.nFunctionInv_nonneg _))
                (inv_nonneg.2 (sub_pos.2 hq₂_lt1).le)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      exact mul_nonneg (inv_nonneg.2 (sub_pos.2 hq₂_lt1).le) hB_nn
  rw [hsplit]
  calc
    (∑ k ∈ S_small, (r k) ^ s * nFunctionInv Φ (a k)) +
        (∑ k ∈ S_large, (r k) ^ s * nFunctionInv Φ (a k))
        ≤ (1 - q₁)⁻¹ * B + (1 - q₂)⁻¹ * B := add_le_add hsmall hlarge
    _ = ((1 - q₁)⁻¹ + (1 - q₂)⁻¹) * B := (add_mul _ _ _).symm
    _ = ((1 - q₁)⁻¹ + (1 - q₂)⁻¹) * ω ^ (-(s / (d : ℝ))) *
          (fracSobolevConjugateExp d s ℓ)⁻¹ * fracSobolevConjugateInv d s Φ Λ := by
          dsimp [B]; ring

end DyadicHedberg

/-! ### 4. Gagliardo slice measurability, Hölder average, and maximal bounds -/

section GagliardoSliceBounds

/-- `AEMeasurable` regularity of the Gagliardo slice `y ↦ (∫⁻ z in Ω, K(y, z) g(y, z))^{1/θ}`
extended by zero off `Ω`. -/
theorem aemeasurable_gagliardoSlice_rpow_inv
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (θ : ℝ)
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : AEMeasurable g ((volume.restrict Ω).prod (volume.restrict Ω))) :
    AEMeasurable
      (Ω.indicator fun y ↦ (∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume) ^ θ⁻¹)
      volume := by
  have hF : AEMeasurable (fun p ↦ twoPointGagliardoKernel d p * g p)
      ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    (measurable_twoPointGagliardoKernel d).aemeasurable.mul hg
  have hslice : AEMeasurable
      (fun y ↦ (∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume) ^ θ⁻¹)
      (volume.restrict Ω) :=
    (AEMeasurable.lintegral_prod_right' hF).pow_const θ⁻¹
  exact (aemeasurable_indicator_iff hΩ).2 hslice

private lemma inv_mul_setLIntegral_rpow_inv_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs_pos : 0 < μ s) (hs_top : μ s ≠ ∞)
    {θ : ℝ} (hθ : 1 < θ) {F : α → ℝ≥0∞} (hF : AEMeasurable F (μ.restrict s)) :
    (μ s)⁻¹ * ∫⁻ z in s, F z ^ θ⁻¹ ∂μ ≤ ((μ s)⁻¹ * ∫⁻ z in s, F z ∂μ) ^ θ⁻¹ := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  set q : ℝ := θ / (θ - 1)
  have hconj : θ.HolderConjugate q := by
    refine Real.holderConjugate_iff.2 ⟨hθ, ?_⟩
    dsimp [q]
    field_simp [hθ0.ne', (sub_pos.2 hθ).ne']
    ring
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict s) hconj
    (hF.pow_const θ⁻¹) (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have hsimp_l : ∫⁻ z in s, F z ^ θ⁻¹ * 1 ∂μ = ∫⁻ z in s, F z ^ θ⁻¹ ∂μ := by simp
  have hsimp_r1 : ∫⁻ z in s, (F z ^ θ⁻¹) ^ θ ∂μ = ∫⁻ z in s, F z ∂μ := by
    refine lintegral_congr fun z ↦ ?_
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hθ0.ne', ENNReal.rpow_one]
  have hsimp_r2 : (∫⁻ _ in s, (1 : ℝ≥0∞) ^ q ∂μ) ^ (1 / q) = (μ s) ^ q⁻¹ := by
    simp [ENNReal.one_rpow, one_div]
  dsimp only [Pi.mul_apply] at hholder
  rw [hsimp_l, hsimp_r1, hsimp_r2, one_div] at hholder
  have hpow_id : (μ s)⁻¹ * (μ s) ^ q⁻¹ = ((μ s)⁻¹) ^ θ⁻¹ := by
    conv_lhs => rw [← ENNReal.rpow_neg_one (μ s), ← ENNReal.rpow_add _ _ hs_pos.ne' hs_top]
    conv_rhs => rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg]
    congr 1
    have hq_inv : θ⁻¹ + q⁻¹ = 1 := by simpa [one_div] using hconj.inv_add_inv_eq_one
    linarith
  calc
    (μ s)⁻¹ * ∫⁻ z in s, F z ^ θ⁻¹ ∂μ
        ≤ (μ s)⁻¹ * ((∫⁻ z in s, F z ∂μ) ^ θ⁻¹ * (μ s) ^ q⁻¹) :=
          mul_le_mul_right hholder _
    _ = ((μ s)⁻¹ * (μ s) ^ q⁻¹) * (∫⁻ z in s, F z ∂μ) ^ θ⁻¹ := by ring
    _ = ((μ s)⁻¹) ^ θ⁻¹ * (∫⁻ z in s, F z ∂μ) ^ θ⁻¹ := by rw [hpow_id]
    _ = ((μ s)⁻¹ * ∫⁻ z in s, F z ∂μ) ^ θ⁻¹ :=
          (ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hθ0.le)).symm

private lemma volume_singleton_euclidean_eq_zero {d : ℕ} (hd : 0 < d)
    (y : EuclideanSpace ℝ (Fin d)) : volume ({y} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  have hbot : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := fun htop ↦ by
    have hmem : EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) ∈
        (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := htop ▸ Submodule.mem_top
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩)
      ((Submodule.mem_bot ℝ).1 hmem)
    simp at h1
  have h0 : volume ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    simpa using Measure.addHaar_submodule (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊥ hbot
  rw [show ({y} : Set (EuclideanSpace ℝ (Fin d))) = y +ᵥ ({0} : Set (EuclideanSpace ℝ (Fin d)))
      by simp, measure_vadd, h0]

private lemma volume_ball_euclidean_eq_ofReal {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) =
      ENNReal.ofReal (r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  have hball : volume (Metric.ball x r) =
      ENNReal.ofReal (r ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) x hr
  rw [hball, ENNReal.ofReal_mul (pow_nonneg hr.le d),
    Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

private lemma setLIntegral_ball_rpow_inv_le_slice_avg
    {d : ℕ} (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {θ c r : ℝ} (hθ : 1 < θ) (hc : 0 < c) (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hdens : ENNReal.ofReal c * volume (Metric.ball x r) ≤ volume (Metric.ball x r ∩ Ω))
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : AEMeasurable g ((volume.restrict Ω).prod (volume.restrict Ω))) :
    let E := Metric.ball x r ∩ Ω
    let ω := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    let h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      Ω.indicator fun y ↦ (∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume) ^ θ⁻¹
    (volume E * volume E)⁻¹ * ∫⁻ p in E ×ˢ E, g p ^ θ⁻¹ ∂(volume.prod volume) ≤
      ENNReal.ofReal (((2 : ℝ) ^ d / (c * ω)) ^ θ⁻¹) * ((volume E)⁻¹ * ∫⁻ y in E, h y ∂volume) := by
  dsimp only
  set B := Metric.ball x r
  set E := B ∩ Ω
  set ω := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  set h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    Ω.indicator fun y ↦ (∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume) ^ θ⁻¹
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hE_meas : MeasurableSet E := Metric.isOpen_ball.measurableSet.inter hΩ
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hB_pos : 0 < volume B := Metric.measure_ball_pos volume x hr
  have hE_pos : 0 < volume E :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc).ne' hB_pos.ne') hdens
  have hE_top : volume E ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
  have hB_eq : volume B = ENNReal.ofReal (r ^ d * ω) := volume_ball_euclidean_eq_ofReal x hr
  have hconst_le : (volume E)⁻¹ * ENNReal.ofReal ((2 * r) ^ d) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d / (c * ω)) := by
    have hinv_le : (volume E)⁻¹ ≤ (ENNReal.ofReal c * ENNReal.ofReal (r ^ d * ω))⁻¹ := by
      rw [← hB_eq]
      exact ENNReal.inv_le_inv.2 hdens
    calc
      (volume E)⁻¹ * ENNReal.ofReal ((2 * r) ^ d)
          ≤ (ENNReal.ofReal c * ENNReal.ofReal (r ^ d * ω))⁻¹ * ENNReal.ofReal ((2 * r) ^ d) :=
            mul_le_mul_left hinv_le _
      _ = ENNReal.ofReal ((c * (r ^ d * ω))⁻¹ * (2 * r) ^ d) := by
            rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_inv_of_pos (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((2 : ℝ) ^ d / (c * ω)) := by
            congr 1
            rw [mul_pow]
            field_simp [hc.ne', hω_pos.ne', (pow_pos hr d).ne']
  have hμ_le : (volume.restrict E).prod (volume.restrict E) ≤
      (volume.restrict Ω).prod (volume.restrict Ω) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact Measure.restrict_mono (Set.prod_mono inter_subset_right inter_subset_right) le_rfl
  have hgE : AEMeasurable g ((volume.restrict E).prod (volume.restrict E)) := hg.mono_measure hμ_le
  have hprod_eq : ∫⁻ p in E ×ˢ E, g p ^ θ⁻¹ ∂(volume.prod volume) =
      ∫⁻ y in E, (∫⁻ z in E, g (y, z) ^ θ⁻¹ ∂volume) ∂volume := by
    rw [← Measure.prod_restrict, lintegral_prod _ (hgE.pow_const θ⁻¹)]
  have hae_slice : ∀ᵐ y ∂(volume.restrict E),
      AEMeasurable (fun z ↦ g (y, z)) (volume.restrict E) := by
    have hae := Measure.ae_ae_of_ae_prod hgE.ae_eq_mk
    filter_upwards [hae] with y hy
    refine ⟨fun z ↦ hgE.mk g (y, z),
      hgE.measurable_mk.comp (measurable_const.prodMk measurable_id), hy⟩
  have hslice_le : ∀ᵐ y ∂(volume.restrict E),
      (volume E)⁻¹ * ∫⁻ z in E, g (y, z) ^ θ⁻¹ ∂volume ≤
        ENNReal.ofReal (((2 : ℝ) ^ d / (c * ω)) ^ θ⁻¹) * h y := by
    filter_upwards [ae_restrict_mem hE_meas, hae_slice] with y hyE hgy
    have h1 := inv_mul_setLIntegral_rpow_inv_le hE_pos hE_top hθ hgy
    have hae_ne : ∀ᵐ z ∂(volume.restrict E), z ∈ E ∧ y ≠ z := by
      have hne : ∀ᵐ z ∂(volume.restrict E), z ≠ y := by
        rw [ae_iff]
        have hset : {z : EuclideanSpace ℝ (Fin d) | ¬ z ≠ y} = {y} := by ext z; simp
        rw [hset]
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans
          (volume_singleton_euclidean_eq_zero hd y).le) zero_le
      filter_upwards [ae_restrict_mem hE_meas, hne] with z hz hzy
      exact ⟨hz, hzy.symm⟩
    have hinner : ∫⁻ z in E, g (y, z) ∂volume ≤
        ENNReal.ofReal ((2 * r) ^ d) *
          ∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume := by
      calc
        ∫⁻ z in E, g (y, z) ∂volume
            ≤ ∫⁻ z in E,
                ENNReal.ofReal ((2 * r) ^ d) * (twoPointGagliardoKernel d (y, z) * g (y, z))
                ∂volume := by
              refine lintegral_mono_ae (hae_ne.mono fun z ⟨hzE, hyz⟩ ↦ ?_)
              have hdist : dist y z ≤ 2 * r := by
                have hyx : dist y x < r := Metric.mem_ball.1 hyE.1
                have hzx : dist z x < r := Metric.mem_ball.1 hzE.1
                have htri := dist_triangle_right y z x
                linarith
              have hed : edist y z ≤ ENNReal.ofReal (2 * r) := by
                rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hdist
              have hed_pow : edist y z ^ (d : ℝ) ≤ ENNReal.ofReal ((2 * r) ^ d) := by
                calc
                  edist y z ^ (d : ℝ) ≤ ENNReal.ofReal (2 * r) ^ (d : ℝ) :=
                    ENNReal.rpow_le_rpow hed (Nat.cast_nonneg d)
                  _ = ENNReal.ofReal ((2 * r) ^ d) := by
                    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (by positivity)]
              have hed_pos : edist y z ^ (d : ℝ) ≠ 0 :=
                (ENNReal.rpow_pos (edist_pos.2 hyz) (edist_ne_top y z)).ne'
              have hed_top : edist y z ^ (d : ℝ) ≠ ∞ :=
                ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg d) (edist_ne_top y z)
              have hone : (1 : ℝ≥0∞) ≤
                  ENNReal.ofReal ((2 * r) ^ d) * twoPointGagliardoKernel d (y, z) := by
                rw [twoPointGagliardoKernel_of_ne hyz, ENNReal.rpow_neg]
                calc
                  (1 : ℝ≥0∞) = edist y z ^ (d : ℝ) * (edist y z ^ (d : ℝ))⁻¹ :=
                    (ENNReal.mul_inv_cancel hed_pos hed_top).symm
                  _ ≤ ENNReal.ofReal ((2 * r) ^ d) * (edist y z ^ (d : ℝ))⁻¹ :=
                    mul_le_mul_left hed_pow _
              calc
                g (y, z) = 1 * g (y, z) := (one_mul _).symm
                _ ≤ (ENNReal.ofReal ((2 * r) ^ d) * twoPointGagliardoKernel d (y, z)) * g (y, z) :=
                  mul_le_mul_left hone _
                _ = ENNReal.ofReal ((2 * r) ^ d) * (twoPointGagliardoKernel d (y, z) * g (y, z)) :=
                  mul_assoc _ _ _
        _ = ENNReal.ofReal ((2 * r) ^ d) *
              ∫⁻ z in E, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal ((2 * r) ^ d) *
              ∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume :=
              mul_le_mul_right (lintegral_mono_set inter_subset_right) _
    have h2 : (volume E)⁻¹ * ∫⁻ z in E, g (y, z) ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ d / (c * ω)) *
          ∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume := by
      calc
        (volume E)⁻¹ * ∫⁻ z in E, g (y, z) ∂volume
            ≤ (volume E)⁻¹ * (ENNReal.ofReal ((2 * r) ^ d) *
                ∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume) :=
              mul_le_mul_right hinner _
        _ = ((volume E)⁻¹ * ENNReal.ofReal ((2 * r) ^ d)) *
              ∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume :=
              (mul_assoc _ _ _).symm
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ d / (c * ω)) *
              ∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume :=
              mul_le_mul_left hconst_le _
    calc
      (volume E)⁻¹ * ∫⁻ z in E, g (y, z) ^ θ⁻¹ ∂volume
          ≤ ((volume E)⁻¹ * ∫⁻ z in E, g (y, z) ∂volume) ^ θ⁻¹ := h1
      _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ d / (c * ω)) *
            ∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume) ^ θ⁻¹ :=
            ENNReal.rpow_le_rpow h2 (inv_nonneg.2 hθ0.le)
      _ = ENNReal.ofReal (((2 : ℝ) ^ d / (c * ω)) ^ θ⁻¹) *
            (∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume) ^ θ⁻¹ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hθ0.le),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.2 hθ0.le)]
      _ = ENNReal.ofReal (((2 : ℝ) ^ d / (c * ω)) ^ θ⁻¹) * h y := by
            simp [h, hyE.2]
  rw [hprod_eq, ENNReal.mul_inv (Or.inl hE_pos.ne') (Or.inl hE_top), mul_assoc,
    ← lintegral_const_mul' (volume E)⁻¹ _ (ENNReal.inv_ne_top.2 hE_pos.ne')]
  calc
    (volume E)⁻¹ * ∫⁻ y in E, (volume E)⁻¹ * ∫⁻ z in E, g (y, z) ^ θ⁻¹ ∂volume ∂volume
        ≤ (volume E)⁻¹ *
            ∫⁻ y in E, ENNReal.ofReal (((2 : ℝ) ^ d / (c * ω)) ^ θ⁻¹) * h y ∂volume :=
          mul_le_mul_right (lintegral_mono_ae hslice_le) _
    _ = ENNReal.ofReal (((2 : ℝ) ^ d / (c * ω)) ^ θ⁻¹) * ((volume E)⁻¹ * ∫⁻ y in E, h y ∂volume) :=
        by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          ring

/-- Bound on the `L^{1/θ}` average over `(B(x, r) ∩ Ω)²` in terms of the Hardy--Littlewood
maximal function `TauCeti.maximalFunction` of the Gagliardo slice. -/
theorem setLIntegral_ball_rpow_inv_le_maximalFunction
    {d : ℕ} (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {θ c r : ℝ} (hθ : 1 < θ) (hc : 0 < c) (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hdens : ENNReal.ofReal c * volume (Metric.ball x r) ≤ volume (Metric.ball x r ∩ Ω))
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : AEMeasurable g ((volume.restrict Ω).prod (volume.restrict Ω))) :
    let E := Metric.ball x r ∩ Ω
    let ω := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    let h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      Ω.indicator fun y ↦ (∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume) ^ θ⁻¹
    (volume E * volume E)⁻¹ * ∫⁻ p in E ×ˢ E, g p ^ θ⁻¹ ∂(volume.prod volume) ≤
      ENNReal.ofReal (((2 : ℝ) ^ d / (c * ω)) ^ θ⁻¹ / c) * TauCeti.maximalFunction volume h x := by
  dsimp only
  set B := Metric.ball x r
  set E := B ∩ Ω
  set ω := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  set h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    Ω.indicator fun y ↦ (∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume) ^ θ⁻¹
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hbase := setLIntegral_ball_rpow_inv_le_slice_avg hd hΩ hθ hc hr hdens hg
  dsimp only at hbase
  have hind : ∫⁻ y in E, h y ∂volume = ∫⁻ y in B, h y ∂volume := by
    have h1 : ∫⁻ y in B, h y ∂volume = ∫⁻ y in Ω ∩ B,
        (∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume) ^ θ⁻¹ ∂volume :=
      setLIntegral_indicator hΩ _
    have h2 : ∫⁻ y in B ∩ Ω, h y ∂volume = ∫⁻ y in Ω ∩ (B ∩ Ω),
        (∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume) ^ θ⁻¹ ∂volume :=
      setLIntegral_indicator hΩ _
    rw [h1, h2, inter_comm Ω (B ∩ Ω), inter_assoc, inter_self, inter_comm B Ω]
  have hinv_le : (volume E)⁻¹ ≤ ENNReal.ofReal c⁻¹ * (volume B)⁻¹ := by
    have h1 := ENNReal.inv_le_inv.2 hdens
    rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hc).ne') (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_inv_of_pos hc] at h1
    exact h1
  have hmax : (volume B)⁻¹ * ∫⁻ y in B, h y ∂volume ≤ TauCeti.maximalFunction volume h x := by
    have havg := TauCeti.setLAverage_le_maximalFunction volume h x hr
    simpa [setLAverage_eq, div_eq_mul_inv, mul_comm] using havg
  calc
    (volume E * volume E)⁻¹ * ∫⁻ p in E ×ˢ E, g p ^ θ⁻¹ ∂(volume.prod volume)
        ≤ ENNReal.ofReal (((2 : ℝ) ^ d / (c * ω)) ^ θ⁻¹) *
            ((volume E)⁻¹ * ∫⁻ y in E, h y ∂volume) := hbase
    _ = ENNReal.ofReal (((2 : ℝ) ^ d / (c * ω)) ^ θ⁻¹) *
            ((volume E)⁻¹ * ∫⁻ y in B, h y ∂volume) := by rw [hind]
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ d / (c * ω)) ^ θ⁻¹) *
            (ENNReal.ofReal c⁻¹ * ((volume B)⁻¹ * ∫⁻ y in B, h y ∂volume)) := by
          rw [← mul_assoc (ENNReal.ofReal c⁻¹)]
          exact mul_le_mul_right (mul_le_mul_left hinv_le _) _
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ d / (c * ω)) ^ θ⁻¹) *
            (ENNReal.ofReal c⁻¹ * TauCeti.maximalFunction volume h x) :=
          mul_le_mul_right (mul_le_mul_right hmax _) _
    _ = ENNReal.ofReal (((2 : ℝ) ^ d / (c * ω)) ^ θ⁻¹ / c) *
            TauCeti.maximalFunction volume h x := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
            ← div_eq_mul_inv]

/-- Bound on the `L^{1/θ}` average over `(B(x, r) ∩ Ω)²` in terms of the total Gagliardo integral
over `Ω × Ω` and the inverse ball volume. -/
theorem setLIntegral_ball_rpow_inv_le_total
    {d : ℕ} (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {θ c r : ℝ} (hθ : 1 < θ) (hc : 0 < c) (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hdens : ENNReal.ofReal c * volume (Metric.ball x r) ≤ volume (Metric.ball x r ∩ Ω))
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : AEMeasurable g ((volume.restrict Ω).prod (volume.restrict Ω))) :
    let E := Metric.ball x r ∩ Ω
    let ω := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    (volume E * volume E)⁻¹ * ∫⁻ p in E ×ˢ E, g p ^ θ⁻¹ ∂(volume.prod volume) ≤
      ENNReal.ofReal (((2 : ℝ) ^ d / (c ^ 2 * ω)) ^ θ⁻¹) *
        (∫⁻ p in Ω ×ˢ Ω, twoPointGagliardoKernel d p * g p ∂(volume.prod volume)) ^ θ⁻¹ *
        (volume (Metric.ball x r))⁻¹ ^ θ⁻¹ := by
  dsimp only
  set B := Metric.ball x r
  set E := B ∩ Ω
  set ω := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  set H : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun y ↦ ∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hB_pos : 0 < volume B := Metric.measure_ball_pos volume x hr
  have hE_pos : 0 < volume E :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc).ne' hB_pos.ne') hdens
  have hE_top : volume E ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
  have hF : AEMeasurable (fun p ↦ twoPointGagliardoKernel d p * g p)
      ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    (measurable_twoPointGagliardoKernel d).aemeasurable.mul hg
  have hH_meas : AEMeasurable H (volume.restrict E) :=
    (AEMeasurable.lintegral_prod_right' hF).mono_measure
      (Measure.restrict_mono inter_subset_right le_rfl)
  have hbase := setLIntegral_ball_rpow_inv_le_slice_avg hd hΩ hθ hc hr hdens hg
  dsimp only at hbase
  have hE_ind : ∫⁻ y in E, Ω.indicator (fun y ↦ H y ^ θ⁻¹) y ∂volume =
      ∫⁻ y in E, H y ^ θ⁻¹ ∂volume := by
    rw [setLIntegral_indicator hΩ, show Ω ∩ E = E by ext y; simp [E, and_comm]]
  have hinv_le : (volume E)⁻¹ ≤ ENNReal.ofReal c⁻¹ * (volume B)⁻¹ := by
    have h1 := ENNReal.inv_le_inv.2 hdens
    rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hc).ne') (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_inv_of_pos hc] at h1
    exact h1
  have hfold : ∫⁻ y in Ω, H y ∂volume =
      ∫⁻ p in Ω ×ˢ Ω, twoPointGagliardoKernel d p * g p ∂(volume.prod volume) := by
    rw [← Measure.prod_restrict, lintegral_prod _ hF]
  have havg_H : (volume E)⁻¹ * ∫⁻ y in E, H y ^ θ⁻¹ ∂volume ≤
      ENNReal.ofReal (c⁻¹ ^ θ⁻¹) *
        (∫⁻ p in Ω ×ˢ Ω, twoPointGagliardoKernel d p * g p ∂(volume.prod volume)) ^ θ⁻¹ *
        (volume B)⁻¹ ^ θ⁻¹ := by
    calc
      (volume E)⁻¹ * ∫⁻ y in E, H y ^ θ⁻¹ ∂volume
          ≤ ((volume E)⁻¹ * ∫⁻ y in E, H y ∂volume) ^ θ⁻¹ :=
            inv_mul_setLIntegral_rpow_inv_le hE_pos hE_top hθ hH_meas
      _ ≤ ((ENNReal.ofReal c⁻¹ * (volume B)⁻¹) * ∫⁻ y in Ω, H y ∂volume) ^ θ⁻¹ := by
            refine ENNReal.rpow_le_rpow ?_ (inv_nonneg.2 hθ0.le)
            exact mul_le_mul' hinv_le (lintegral_mono_set inter_subset_right)
      _ = ENNReal.ofReal (c⁻¹ ^ θ⁻¹) * (volume B)⁻¹ ^ θ⁻¹ *
            (∫⁻ y in Ω, H y ∂volume) ^ θ⁻¹ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hθ0.le),
              ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hθ0.le),
              ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hc.le) (inv_nonneg.2 hθ0.le)]
      _ = ENNReal.ofReal (c⁻¹ ^ θ⁻¹) *
            (∫⁻ p in Ω ×ˢ Ω, twoPointGagliardoKernel d p * g p ∂(volume.prod volume)) ^ θ⁻¹ *
            (volume B)⁻¹ ^ θ⁻¹ := by
            rw [hfold]; ring
  calc
    (volume E * volume E)⁻¹ * ∫⁻ p in E ×ˢ E, g p ^ θ⁻¹ ∂(volume.prod volume)
        ≤ ENNReal.ofReal (((2 : ℝ) ^ d / (c * ω)) ^ θ⁻¹) *
            ((volume E)⁻¹ * ∫⁻ y in E, H y ^ θ⁻¹ ∂volume) := by
          rw [← hE_ind]; exact hbase
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ d / (c * ω)) ^ θ⁻¹) *
            (ENNReal.ofReal (c⁻¹ ^ θ⁻¹) *
              (∫⁻ p in Ω ×ˢ Ω, twoPointGagliardoKernel d p * g p ∂(volume.prod volume)) ^ θ⁻¹ *
              (volume B)⁻¹ ^ θ⁻¹) :=
          mul_le_mul_right havg_H _
    _ = ENNReal.ofReal (((2 : ℝ) ^ d / (c ^ 2 * ω)) ^ θ⁻¹) *
            (∫⁻ p in Ω ×ˢ Ω, twoPointGagliardoKernel d p * g p ∂(volume.prod volume)) ^ θ⁻¹ *
            (volume B)⁻¹ ^ θ⁻¹ := by
          have hconst : ENNReal.ofReal (((2 : ℝ) ^ d / (c * ω)) ^ θ⁻¹) *
              ENNReal.ofReal (c⁻¹ ^ θ⁻¹) =
              ENNReal.ofReal (((2 : ℝ) ^ d / (c ^ 2 * ω)) ^ θ⁻¹) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
              ← Real.mul_rpow (by positivity) (inv_nonneg.2 hc.le)]
            congr 2; ring
          rw [← mul_assoc, ← mul_assoc, hconst]

end GagliardoSliceBounds

end
end
end PaperLib.MeasureTheory
