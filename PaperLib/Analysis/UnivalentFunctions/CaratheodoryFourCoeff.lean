module

public import PaperLib.Analysis.Prestarlike.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Fourth-Order Carathéodory Coefficient Parameterization

This module develops Taylor coefficient multiplication identities at the origin via the Leibniz
rule (`Complex.taylorCoeffZero_mul_of_analyticAt`, `Complex.taylorCoeffZero_id_mul`,
`Complex.taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq`), a uniform single-step Schwarz–Möbius
decomposition (`Complex.IsSchwarzMap.exists_moebius_step`), and the fourth-order
Cho–Kowalczyk–Lecko–Śmiarowska (2019) coefficient parameterization for the normalized
Carathéodory class $\mathcal{P}$ (`Complex.IsNormalizedCaratheodory.exists_coeff_one_to_four_repr`).

## Main declarations

- `Complex.taylorCoeffZero_mul_of_analyticAt`, `Complex.taylorCoeffZero_id_mul`,
  `Complex.taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq`: Leibniz-rule product and quotient
  identities for Taylor coefficients `Complex.taylorCoeffZero` at `0`.
- `Complex.IsSchwarzMap.exists_moebius_step`: single-step Schwarz–Möbius reduction producing
  `t` with `‖t‖ ≤ 1` and `ω' ∈ IsSchwarzMap`.
- `Complex.IsNormalizedCaratheodory.exists_coeff_one_to_four_repr`: exact fourth-order
  parameterization of `c₁, c₂, c₃, c₄` for `p ∈ IsNormalizedCaratheodory` in terms of four
  parameters `t₁, t₂, t₃, t₄` in the closed unit disc.
- `Complex.isNormalizedCaratheodory_cayleyKernel_cube`: concrete non-vacuity witness
  `z ↦ (1 + z ^ 3) / (1 - z ^ 3)` attaining `(t₁, t₂, t₃, t₄) = (0, 0, 1, 0)`.

## References

* Mohsan Raza, Nikola Tuneski, *The Third Hankel determinant for inverse coefficients of bounded
  turning functions*, arXiv:2506.16212 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Leibniz-rule Taylor coefficient identities at the origin -/

section TaylorCoeffAlgebra

/-- Cauchy product identity for `Complex.taylorCoeffZero` of a product of functions analytic at
`0`. -/
theorem taylorCoeffZero_mul_of_analyticAt {D f : ℂ → ℂ} (hD : AnalyticAt ℂ D 0)
    (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorCoeffZero (fun z ↦ D z * f z) n =
      ∑ k ∈ Finset.range (n + 1), taylorCoeffZero D k * taylorCoeffZero f (n - k) := by
  rw [taylorCoeffZero_def]
  change iteratedDeriv n (D * f) 0 / (n.factorial : ℂ) = _
  rw [iteratedDeriv_mul hD.contDiffAt hf.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfac :
      ((n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ)) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hch_ne : (n.choose k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  simp only [taylorCoeffZero_def]
  rw [← hfac]
  field_simp [hn_ne, hk_ne, hnk_ne, hch_ne]

/-- Shifting Taylor coefficients by multiplication by `z`: for `ψ` analytic at `0`,
`taylorCoeffZero (fun z ↦ z * ψ z) (n + 1) = taylorCoeffZero ψ n`. -/
theorem taylorCoeffZero_id_mul {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (n : ℕ) :
    taylorCoeffZero (fun z ↦ z * ψ z) (n + 1) = taylorCoeffZero ψ n := by
  change taylorCoeffZero (fun z ↦ id z * ψ z) (n + 1) = taylorCoeffZero ψ n
  rw [taylorCoeffZero_mul_of_analyticAt analyticAt_id hψ (n + 1)]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro k _ hk1
    have hid : taylorCoeffZero (id : ℂ → ℂ) k = 0 := by
      rw [taylorCoeffZero_def]
      change iteratedDeriv k (fun a : ℂ ↦ a) 0 / (k.factorial : ℂ) = 0
      simp [iteratedDeriv_fun_id_zero, hk1]
    rw [hid, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

/-- Multiplicative recurrence solving `D * f =ᶠ[𝓝 0] N` for `taylorCoeffZero f n` when
`D 0 = 1`. -/
theorem taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq {D f N : ℂ → ℂ} (hD : AnalyticAt ℂ D 0)
    (hf : AnalyticAt ℂ f 0) (hD0 : D 0 = 1) (heq : (fun z ↦ D z * f z) =ᶠ[𝓝 (0 : ℂ)] N)
    (n : ℕ) :
    taylorCoeffZero f n =
      taylorCoeffZero N n -
        ∑ k ∈ Finset.Ico 1 (n + 1), taylorCoeffZero D k * taylorCoeffZero f (n - k) := by
  have hN : taylorCoeffZero N n = taylorCoeffZero (fun z ↦ D z * f z) n := by
    simp only [taylorCoeffZero_def, heq.iteratedDeriv_eq n]
  rw [hN, taylorCoeffZero_mul_of_analyticAt hD hf n, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  simp [taylorCoeffZero_zero, hD0]

end TaylorCoeffAlgebra

/-! ### Uniform single-step Schwarz–Möbius decomposition -/

section SchwarzMoebiusStep

private lemma isSchwarzMap_eqOn_mul_of_norm_deriv_eq_one {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (hnorm : ‖deriv ω 0‖ = 1) : Set.EqOn ω (fun z ↦ deriv ω 0 * z) (Metric.ball 0 1) := by
  let ψ : ℂ → ℂ := dslope ω 0
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
  have hψ0 : ψ 0 = deriv ω 0 := dslope_same ω 0
  have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) 0 := fun z hz ↦ by
    simp only [Function.comp_apply, hψ0, hnorm]
    exact hω.norm_dslope_le_one hz
  have hconst : Set.EqOn ψ (Function.const ℂ (ψ 0)) (Metric.ball 0 1) :=
    eq_const_of_exists_max hψ_diff (mem_ball_self one_pos) hismax
  intro z hz
  have hsub := sub_smul_dslope ω 0 z
  rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at hsub
  change z * ψ z = ω z at hsub
  dsimp only
  rw [← hsub, hconst hz, Function.const_apply, hψ0, mul_comm]

/-- Single-step Schwarz–Möbius decomposition: every `ω ∈ IsSchwarzMap` admits `t : ℂ` with
`‖t‖ ≤ 1` and `ω' ∈ IsSchwarzMap` such that `1 + conj t * ω' z ≠ 0` and
`ω z = z * (t + ω' z) / (1 + conj t * ω' z)` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzMap.exists_moebius_step {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ∃ (t : ℂ) (ω' : ℂ → ℂ), ‖t‖ ≤ 1 ∧ IsSchwarzMap ω' ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 + starRingEnd ℂ t * ω' z ≠ 0 ∧
          ω z = z * ((t + ω' z) / (1 + starRingEnd ℂ t * ω' z)) := by
  let t : ℂ := deriv ω 0
  have ht_le : ‖t‖ ≤ 1 := by
    simpa [t, dslope_same] using hω.norm_dslope_le_one (mem_ball_self one_pos)
  rcases ht_le.eq_or_lt with ht_eq | ht_lt
  · refine ⟨t, fun _ ↦ 0, ht_le, isSchwarzMap_zero, fun z hz ↦ ?_⟩
    refine ⟨by simp, ?_⟩
    have hmul := isSchwarzMap_eqOn_mul_of_norm_deriv_eq_one hω ht_eq hz
    simp only [mul_zero, add_zero, div_one]
    rw [hmul, mul_comm]
  · let ψ : ℂ → ℂ := dslope ω 0
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
      (_root_.Complex.differentiableOn_dslope
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
    have hψ0 : ψ 0 = t := dslope_same ω 0
    have hψ_maps : Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (hω.norm_dslope_le_one hz) fun hmax ↦ ?_
      have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) z := fun w hw ↦ by
        simp only [Function.comp_apply, hmax]
        exact hω.norm_dslope_le_one hw
      have hconst : Set.EqOn ψ (Function.const ℂ (ψ z)) (Metric.ball 0 1) :=
        eq_const_of_exists_max hψ_diff hz hismax
      have h0 : ‖ψ 0‖ = 1 := by rw [hconst (mem_ball_self one_pos)]; exact hmax
      rw [hψ0] at h0
      linarith
    let M : ℂ → ℂ := fun w ↦ (w - t) / (1 - starRingEnd ℂ t * w)
    let ω' : ℂ → ℂ := M ∘ ψ
    have hω' : IsSchwarzMap ω' := isSchwarzMap_iff.mpr
      ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ht_lt).comp
          hψ_diff hψ_maps,
        (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ht_lt).comp hψ_maps,
        by simp [ω', M, hψ0]⟩
    refine ⟨t, ω', ht_le, hω', fun z hz ↦ ?_⟩
    have hprod : ‖starRingEnd ℂ t * ω' z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      have hω'z : ‖ω' z‖ < 1 := mem_ball_zero_iff.mp (hω'.mapsTo hz)
      nlinarith [norm_nonneg t, norm_nonneg (ω' z)]
    have hden : 1 + starRingEnd ℂ t * ω' z ≠ 0 := by
      intro h0
      have heq : -(starRingEnd ℂ t * ω' z) = 1 := by linear_combination -h0
      have hnorm : ‖starRingEnd ℂ t * ω' z‖ = 1 := by
        simpa [norm_neg] using congrArg norm heq
      linarith
    refine ⟨hden, ?_⟩
    have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ht_lt (hψ_maps hz)
    have hψ_eq : ψ z = (t + ω' z) / (1 + starRingEnd ℂ t * ω' z) := by
      dsimp only [ω', Function.comp_apply, M] at hinv ⊢
      simp only [sub_neg_eq_add, map_neg, neg_mul] at hinv
      rw [add_comm _ t] at hinv
      exact hinv.symm
    have hsub := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at hsub
    change z * ψ z = ω z at hsub
    rw [← hsub, hψ_eq]

end SchwarzMoebiusStep

/-! ### Fourth-order Carathéodory coefficient parameterization -/

section FourthOrderParameterization

private lemma analyticAt_of_isSchwarzMap {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    AnalyticAt ℂ ω 0 :=
  hω.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))

private lemma schwarz_moebius_step_coeffs {ω ω' : ℂ → ℂ} {t : ℂ}
    (hω' : IsSchwarzMap ω')
    (hstep : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + starRingEnd ℂ t * ω' z ≠ 0 ∧ ω z = z * ((t + ω' z) / (1 + starRingEnd ℂ t * ω' z))) :
    AnalyticAt ℂ (fun z ↦ (t + ω' z) / (1 + starRingEnd ℂ t * ω' z)) 0 ∧
      (let ψ := fun z ↦ (t + ω' z) / (1 + starRingEnd ℂ t * ω' z)
       ψ 0 = t ∧
         ∀ n : ℕ, 1 ≤ n →
           taylorCoeffZero ψ n =
             taylorCoeffZero ω' n -
               ∑ k ∈ Finset.Ico 1 (n + 1),
                 (starRingEnd ℂ t * taylorCoeffZero ω' k) * taylorCoeffZero ψ (n - k)) ∧
      ∀ n : ℕ,
        taylorCoeffZero ω (n + 1) =
          taylorCoeffZero (fun z ↦ (t + ω' z) / (1 + starRingEnd ℂ t * ω' z)) n := by
  let ψ : ℂ → ℂ := fun z ↦ (t + ω' z) / (1 + starRingEnd ℂ t * ω' z)
  have hω'_an : AnalyticAt ℂ ω' 0 := analyticAt_of_isSchwarzMap hω'
  have hD_an : AnalyticAt ℂ (fun z ↦ 1 + starRingEnd ℂ t * ω' z) 0 :=
    analyticAt_const.add (analyticAt_const.mul hω'_an)
  have hN_an : AnalyticAt ℂ (fun z ↦ t + ω' z) 0 := analyticAt_const.add hω'_an
  have hD0 : (1 + starRingEnd ℂ t * ω' 0 : ℂ) = 1 := by simp [hω'.map_zero]
  have hψ_an : AnalyticAt ℂ ψ 0 := hN_an.div hD_an (by rw [hD0]; exact one_ne_zero)
  have hψ0 : ψ 0 = t := by simp [ψ, hω'.map_zero]
  have hev_mul : (fun z ↦ (1 + starRingEnd ℂ t * ω' z) * ψ z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ t + ω' z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    exact mul_div_cancel₀ _ (hstep z hz).1
  have hev_ω : ω =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z * ψ z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    exact (hstep z hz).2
  refine ⟨hψ_an, ⟨hψ0, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
  · have hrec := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hD_an hψ_an hD0 hev_mul n
    have hN_eq : taylorCoeffZero (fun z ↦ t + ω' z) n = taylorCoeffZero ω' n := by
      simp only [taylorCoeffZero_def, iteratedDeriv_const_add hn]
    have hD_eq : ∀ k : ℕ, 1 ≤ k →
        taylorCoeffZero (fun z ↦ 1 + starRingEnd ℂ t * ω' z) k =
          starRingEnd ℂ t * taylorCoeffZero ω' k := fun k hk ↦ by
      rw [taylorCoeffZero_def, iteratedDeriv_const_add hk, iteratedDeriv_const_mul_field,
        taylorCoeffZero_def]
      ring
    rw [hN_eq] at hrec
    rw [hrec]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hD_eq k (Finset.mem_Ico.mp hk).1]
  · have hev_tc : taylorCoeffZero ω (n + 1) = taylorCoeffZero (fun z ↦ z * ψ z) (n + 1) := by
      simp only [taylorCoeffZero_def, hev_ω.iteratedDeriv_eq (n + 1)]
    rw [hev_tc, taylorCoeffZero_id_mul hψ_an n]

private lemma schwarz_three_step_taylorCoeffZero {ω₀ : ℂ → ℂ} (hω₀ : IsSchwarzMap ω₀) :
    ∃ t₁ t₂ t₃ t₄ : ℂ,
      ‖t₁‖ ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧ ‖t₃‖ ≤ 1 ∧ ‖t₄‖ ≤ 1 ∧
      taylorCoeffZero ω₀ 1 = t₁ ∧
      taylorCoeffZero ω₀ 2 = (1 - t₁ * starRingEnd ℂ t₁) * t₂ ∧
      taylorCoeffZero ω₀ 3 =
        (1 - t₁ * starRingEnd ℂ t₁) * (1 - t₂ * starRingEnd ℂ t₂) * t₃ -
          starRingEnd ℂ t₁ * (1 - t₁ * starRingEnd ℂ t₁) * t₂ ^ 2 ∧
      taylorCoeffZero ω₀ 4 =
        (1 - t₁ * starRingEnd ℂ t₁) *
            ((1 - t₂ * starRingEnd ℂ t₂) * (1 - t₃ * starRingEnd ℂ t₃) * t₄ -
              starRingEnd ℂ t₂ * (1 - t₂ * starRingEnd ℂ t₂) * t₃ ^ 2) -
          starRingEnd ℂ t₁ * t₂ *
            ((1 - t₁ * starRingEnd ℂ t₁) * (1 - t₂ * starRingEnd ℂ t₂) * t₃ -
              starRingEnd ℂ t₁ * (1 - t₁ * starRingEnd ℂ t₁) * t₂ ^ 2) -
          starRingEnd ℂ t₁ * ((1 - t₂ * starRingEnd ℂ t₂) * t₃) *
            ((1 - t₁ * starRingEnd ℂ t₁) * t₂) := by
  obtain ⟨t₁, ω₁, ht₁, hω₁, hs₁⟩ := hω₀.exists_moebius_step
  obtain ⟨t₂, ω₂, ht₂, hω₂, hs₂⟩ := hω₁.exists_moebius_step
  obtain ⟨t₃, ω₃, ht₃, hω₃, hs₃⟩ := hω₂.exists_moebius_step
  let t₄ : ℂ := deriv ω₃ 0
  have ht₄ : ‖t₄‖ ≤ 1 := by
    simpa [t₄, dslope_same] using hω₃.norm_dslope_le_one (mem_ball_self one_pos)
  obtain ⟨_, ⟨hψ₂0, hψ₂_rec⟩, hω₂_shift⟩ := schwarz_moebius_step_coeffs hω₃ hs₃
  obtain ⟨_, ⟨hψ₁0, hψ₁_rec⟩, hω₁_shift⟩ := schwarz_moebius_step_coeffs hω₂ hs₂
  obtain ⟨_, ⟨hψ₀0, hψ₀_rec⟩, hω₀_shift⟩ := schwarz_moebius_step_coeffs hω₁ hs₁
  let ψ₂ := fun z ↦ (t₃ + ω₃ z) / (1 + starRingEnd ℂ t₃ * ω₃ z)
  let ψ₁ := fun z ↦ (t₂ + ω₂ z) / (1 + starRingEnd ℂ t₂ * ω₂ z)
  let ψ₀ := fun z ↦ (t₁ + ω₁ z) / (1 + starRingEnd ℂ t₁ * ω₁ z)
  have hω3_1 : taylorCoeffZero ω₃ 1 = t₄ := by simp [taylorCoeffZero_one, t₄]
  have hψ2_1 : taylorCoeffZero ψ₂ 1 = (1 - t₃ * starRingEnd ℂ t₃) * t₄ := by
    have hr := hψ₂_rec 1 le_rfl
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton] at hr
    simp only [Nat.sub_self, taylorCoeffZero_zero, hω3_1] at hr
    rw [hr]; simp [hω₃.map_zero]; ring
  have hω2_1 : taylorCoeffZero ω₂ 1 = t₃ := by
    simpa [hω₂_shift 0, taylorCoeffZero_zero] using hψ₂0
  have hω2_2 : taylorCoeffZero ω₂ 2 = (1 - t₃ * starRingEnd ℂ t₃) * t₄ := by
    rw [hω₂_shift 1, hψ2_1]
  have hψ1_1 : taylorCoeffZero ψ₁ 1 = (1 - t₂ * starRingEnd ℂ t₂) * t₃ := by
    have hr := hψ₁_rec 1 le_rfl
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton] at hr
    simp only [Nat.sub_self, taylorCoeffZero_zero, hω2_1] at hr
    rw [hr]; simp [hω₂.map_zero]; ring
  have hψ1_2 : taylorCoeffZero ψ₁ 2 =
      (1 - t₂ * starRingEnd ℂ t₂) * (1 - t₃ * starRingEnd ℂ t₃) * t₄ -
        starRingEnd ℂ t₂ * (1 - t₂ * starRingEnd ℂ t₂) * t₃ ^ 2 := by
    have hr := hψ₁_rec 2 (by decide)
    rw [show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide)] at hr
    simp only [show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, taylorCoeffZero_zero,
      hω2_1, hω2_2] at hr
    change taylorCoeffZero ψ₁ 2 = _ - (starRingEnd ℂ t₂ * t₃ * taylorCoeffZero ψ₁ 1 +
      starRingEnd ℂ t₂ * ((1 - t₃ * starRingEnd ℂ t₃) * t₄) * ψ₁ 0) at hr
    rw [hr, hψ1_1, show ψ₁ 0 = t₂ from hψ₁0]
    ring
  have hω1_1 : taylorCoeffZero ω₁ 1 = t₂ := by
    simpa [hω₁_shift 0, taylorCoeffZero_zero] using hψ₁0
  have hω1_2 : taylorCoeffZero ω₁ 2 = taylorCoeffZero ψ₁ 1 := hω₁_shift 1
  have hω1_3 : taylorCoeffZero ω₁ 3 = taylorCoeffZero ψ₁ 2 := hω₁_shift 2
  have hψ0_1 : taylorCoeffZero ψ₀ 1 = (1 - t₁ * starRingEnd ℂ t₁) * t₂ := by
    have hr := hψ₀_rec 1 le_rfl
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton] at hr
    simp only [Nat.sub_self, taylorCoeffZero_zero, hω1_1] at hr
    rw [hr]; simp [hω₁.map_zero]; ring
  have hψ0_2 : taylorCoeffZero ψ₀ 2 =
      (1 - t₁ * starRingEnd ℂ t₁) * taylorCoeffZero ψ₁ 1 -
        starRingEnd ℂ t₁ * (1 - t₁ * starRingEnd ℂ t₁) * t₂ ^ 2 := by
    have hr := hψ₀_rec 2 (by decide)
    rw [show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide)] at hr
    simp only [show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, taylorCoeffZero_zero,
      hω1_1, hω1_2] at hr
    change taylorCoeffZero ψ₀ 2 = _ - (starRingEnd ℂ t₁ * t₂ * taylorCoeffZero ψ₀ 1 +
      starRingEnd ℂ t₁ * taylorCoeffZero ψ₁ 1 * ψ₀ 0) at hr
    rw [hr, hψ0_1, show ψ₀ 0 = t₁ from hψ₀0]
    ring
  have hψ0_3 : taylorCoeffZero ψ₀ 3 =
      (1 - t₁ * starRingEnd ℂ t₁) * taylorCoeffZero ψ₁ 2 -
        starRingEnd ℂ t₁ * t₂ * taylorCoeffZero ψ₀ 2 -
        starRingEnd ℂ t₁ * taylorCoeffZero ψ₁ 1 * taylorCoeffZero ψ₀ 1 := by
    have hr := hψ₀_rec 3 (by decide)
    rw [show Finset.Ico 1 (3 + 1) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hr
    simp only [show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, Nat.sub_self,
      taylorCoeffZero_zero, hω1_1, hω1_2, hω1_3] at hr
    change taylorCoeffZero ψ₀ 3 = _ - (starRingEnd ℂ t₁ * t₂ * taylorCoeffZero ψ₀ 2 +
      (starRingEnd ℂ t₁ * taylorCoeffZero ψ₁ 1 * taylorCoeffZero ψ₀ 1 +
        starRingEnd ℂ t₁ * taylorCoeffZero ψ₁ 2 * ψ₀ 0)) at hr
    rw [hr, show ψ₀ 0 = t₁ from hψ₀0]
    ring
  refine ⟨t₁, t₂, t₃, t₄, ht₁, ht₂, ht₃, ht₄,
    by simpa [hω₀_shift 0, taylorCoeffZero_zero] using hψ₀0,
    by rw [hω₀_shift 1, hψ0_1],
    by rw [hω₀_shift 2, hψ0_2, hψ1_1]; ring,
    by rw [hω₀_shift 3, hψ0_3, hψ1_2, hψ0_2, hψ1_1, hψ0_1]; ring⟩

/-- **Fourth-order Carathéodory coefficient parameterization** (Cho–Kowalczyk–Lecko–Śmiarowska,
2019): for every `p ∈ Complex.IsNormalizedCaratheodory`, writing
`cₖ = taylorCoeffZero p k = p⁽ᵏ⁾(0) / k!`, there exist `t₁, t₂, t₃, t₄ : ℂ` with
`‖tₖ‖ ≤ 1` (`k = 1, 2, 3, 4`) expressing `c₁, c₂, c₃, c₄` explicitly. -/
theorem IsNormalizedCaratheodory.exists_coeff_one_to_four_repr {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    ∃ t₁ t₂ t₃ t₄ : ℂ,
      ‖t₁‖ ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧ ‖t₃‖ ≤ 1 ∧ ‖t₄‖ ≤ 1 ∧
      taylorCoeffZero p 1 = 2 * t₁ ∧
      taylorCoeffZero p 2 = 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ∧
      taylorCoeffZero p 3 =
        2 * t₁ ^ 3 + 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ -
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 +
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ ∧
      taylorCoeffZero p 4 =
        2 * t₁ ^ 4 +
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) *
            (3 * t₁ ^ 2 + starRingEnd ℂ t₁ ^ 2 * t₂ ^ 2 -
              3 * ((‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ + t₂) * t₂ +
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) *
            (2 * t₁ - 2 * starRingEnd ℂ t₁ * t₂ - starRingEnd ℂ t₂ * t₃) * t₃ +
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) *
            ((1 - ‖t₃‖ ^ 2 : ℝ) : ℂ) * t₄ := by
  obtain ⟨hω0_diff, hω0_0, hω0_norm, hp_eq⟩ := hp.cayleySchwarzMap_spec
  let ω₀ : ℂ → ℂ := cayleySchwarzMap p
  have hω₀ : IsSchwarzMap ω₀ := isSchwarzMap_iff.mpr
    ⟨hω0_diff,
      fun z hz ↦ mem_ball_zero_iff.mpr ((hω0_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)),
      hω0_0⟩
  obtain ⟨t₁, t₂, t₃, t₄, ht₁, ht₂, ht₃, ht₄, hω0_1, hω0_2, hω0_3, hω0_4⟩ :=
    schwarz_three_step_taylorCoeffZero hω₀
  have hp_an : AnalyticAt ℂ p 0 :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hω₀_an : AnalyticAt ℂ ω₀ 0 := analyticAt_of_isSchwarzMap hω₀
  have hD_an : AnalyticAt ℂ (fun z ↦ 1 - ω₀ z) 0 := analyticAt_const.sub hω₀_an
  have hD0 : (1 - ω₀ 0 : ℂ) = 1 := by simp [hω₀.map_zero]
  have hev_p : (fun z ↦ (1 - ω₀ z) * p z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω₀ z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have h1ω : 1 - ω₀ z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω₀.mapsTo hz))).ne_zero
    rw [hp_eq z hz, mul_div_cancel₀ _ h1ω]
  have hp0 : taylorCoeffZero p 0 = 1 := by
    simp [taylorCoeffZero_zero, (isNormalizedCaratheodory_iff.mp hp).2]
  have hN_eq : ∀ n : ℕ, 1 ≤ n →
      taylorCoeffZero (fun z ↦ 1 + ω₀ z) n = taylorCoeffZero ω₀ n := fun n hn ↦ by
    simp only [taylorCoeffZero_def, iteratedDeriv_const_add hn]
  have hD_eq : ∀ k : ℕ, 1 ≤ k →
      taylorCoeffZero (fun z ↦ 1 - ω₀ z) k = -taylorCoeffZero ω₀ k := fun k hk ↦ by
    simp only [taylorCoeffZero_def, sub_eq_add_neg, iteratedDeriv_const_add hk,
      iteratedDeriv_fun_neg]
    ring
  have hp_rec : ∀ n : ℕ, 1 ≤ n →
      taylorCoeffZero p n =
        taylorCoeffZero ω₀ n +
          ∑ k ∈ Finset.Ico 1 (n + 1), taylorCoeffZero ω₀ k * taylorCoeffZero p (n - k) := by
    intro n hn
    have hr := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hD_an hp_an hD0 hev_p n
    rw [hN_eq n hn] at hr
    rw [hr, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hD_eq k (Finset.mem_Ico.mp hk).1, neg_mul, neg_neg]
  have hc1 : taylorCoeffZero p 1 = 2 * t₁ := by
    have hr := hp_rec 1 le_rfl
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton] at hr
    simp only [Nat.sub_self, hp0, hω0_1] at hr
    rw [hr]; ring
  have hc2 : taylorCoeffZero p 2 =
      2 * t₁ ^ 2 + 2 * (1 - t₁ * starRingEnd ℂ t₁) * t₂ := by
    have hr := hp_rec 2 (by decide)
    rw [show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide)] at hr
    simp only [show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, hp0, hω0_1, hω0_2, hc1] at hr
    rw [hr]; ring
  have hc3 : taylorCoeffZero p 3 =
      2 * t₁ ^ 3 + 4 * (1 - t₁ * starRingEnd ℂ t₁) * t₁ * t₂ -
        2 * (1 - t₁ * starRingEnd ℂ t₁) * starRingEnd ℂ t₁ * t₂ ^ 2 +
        2 * (1 - t₁ * starRingEnd ℂ t₁) * (1 - t₂ * starRingEnd ℂ t₂) * t₃ := by
    have hr := hp_rec 3 (by decide)
    rw [show Finset.Ico 1 (3 + 1) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hr
    simp only [show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, Nat.sub_self, hp0,
      hω0_1, hω0_2, hω0_3, hc1, hc2] at hr
    rw [hr]; ring
  have hc4 : taylorCoeffZero p 4 =
      2 * t₁ ^ 4 +
        2 * (1 - t₁ * starRingEnd ℂ t₁) *
          (3 * t₁ ^ 2 + starRingEnd ℂ t₁ ^ 2 * t₂ ^ 2 -
            3 * (t₁ * starRingEnd ℂ t₁) * t₂ + t₂) * t₂ +
        2 * (1 - t₁ * starRingEnd ℂ t₁) * (1 - t₂ * starRingEnd ℂ t₂) *
          (2 * t₁ - 2 * starRingEnd ℂ t₁ * t₂ - starRingEnd ℂ t₂ * t₃) * t₃ +
        2 * (1 - t₁ * starRingEnd ℂ t₁) * (1 - t₂ * starRingEnd ℂ t₂) *
          (1 - t₃ * starRingEnd ℂ t₃) * t₄ := by
    have hr := hp_rec 4 (by decide)
    rw [show Finset.Ico 1 (4 + 1) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at hr
    simp only [show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl,
      show (4 - 3 : ℕ) = 1 by rfl, Nat.sub_self, hp0, hω0_1, hω0_2, hω0_3, hω0_4,
      hc1, hc2, hc3] at hr
    rw [hr]; ring
  refine ⟨t₁, t₂, t₃, t₄, ht₁, ht₂, ht₃, ht₄, hc1, ?_, ?_, ?_⟩
  · rw [hc2, show ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) = 1 - t₁ * starRingEnd ℂ t₁ by
      push_cast; rw [mul_comm, conj_mul']]
  · rw [hc3, show ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) = 1 - t₁ * starRingEnd ℂ t₁ by
        push_cast; rw [mul_comm, conj_mul'],
      show ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) = 1 - t₂ * starRingEnd ℂ t₂ by
        push_cast; rw [mul_comm, conj_mul']]
  · rw [hc4, show ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) = 1 - t₁ * starRingEnd ℂ t₁ by
        push_cast; rw [mul_comm, conj_mul'],
      show ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) = 1 - t₂ * starRingEnd ℂ t₂ by
        push_cast; rw [mul_comm, conj_mul'],
      show ((1 - ‖t₃‖ ^ 2 : ℝ) : ℂ) = 1 - t₃ * starRingEnd ℂ t₃ by
        push_cast; rw [mul_comm, conj_mul'],
      show ((‖t₁‖ ^ 2 : ℝ) : ℂ) = t₁ * starRingEnd ℂ t₁ by push_cast; rw [mul_comm, conj_mul']]

/-- Concrete witness: `z ↦ (1 + z ^ 3) / (1 - z ^ 3)` belongs to
`Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_cayleyKernel_cube :
    IsNormalizedCaratheodory (fun z : ℂ ↦ (1 + z ^ 3) / (1 - z ^ 3)) := by
  have hfun : (fun z : ℂ ↦ (1 + z ^ 3) / (1 - z ^ 3)) =
      fun z ↦ cayleyCaratheodoryKernel (z ^ 3) := by
    ext z; simp [cayleyCaratheodoryKernel_apply]
  rw [hfun]
  refine isNormalizedCaratheodory_iff.mpr ⟨?_, by simp⟩
  have hmaps : Set.MapsTo (fun z : ℂ ↦ z ^ 3) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)
  exact isCaratheodoryOnDisc_cayleyCaratheodoryKernel.comp_mapsTo (differentiableOn_pow 3) hmaps

end FourthOrderParameterization

end Complex
