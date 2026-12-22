/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.DivergenceStrongDuality

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.Real

/-!
# Extended-Real Jensen Inequality, Dual Threshold, and Strict Risk Gap for $f$-Divergence Risks

This module provides the foundational analytic tools for Dommel--Pichler primal attainment on
arbitrary probability spaces $(\Omega, P)$:

* `ProbabilityTheory.divBiconjugate_eq_iSup_rat` and
  `ProbabilityTheory.convex_lsc_ereal_integral_le`: countable rational Fenchel biconjugacy envelope
  and general 1D Jensen inequality for nonnegative convex lower-semicontinuous extended-real
  generators on $[0, \infty)$ (no interior continuity needed at boundary endpoints).
* `ProbabilityTheory.maxDualThreshold`, `ProbabilityTheory.maxDualThreshold_def`, and
  `ProbabilityTheory.maxDualThreshold_add_linear`: tail-probability threshold
  $\bar{\alpha}(\phi, \delta) = \sup\{\alpha \in [0, 1) \mid
  \alpha \phi(0) + (1 - \alpha)\phi((1 - \alpha)^{-1}) \le \delta\}$
  and its invariance under affine probability shifts $\phi(z) \mapsto \phi(z) + C(z - 1)$.
* `ProbabilityTheory.fDivRisk_lt_essSup_of_prob_lt`: strict risk gap
  `fDivRisk P φ δ X < (M : EReal)` whenever $\delta > 0$, $1 \in \mathrm{int}(\mathrm{dom}(\phi))$,
  $X \le M$ $P$-a.e., and $P(X \ge M) < 1 - \bar{\alpha}(\phi, \delta)$.

## Main declarations

* `ProbabilityTheory.divBiconjugate_eq_iSup_rat`
* `ProbabilityTheory.convex_lsc_ereal_integral_le`
* `ProbabilityTheory.maxDualThreshold`
* `ProbabilityTheory.maxDualThreshold_add_linear`
* `ProbabilityTheory.fDivRisk_lt_essSup_of_prob_lt`

## References

* Rui Ding, *f-Betas and Portfolio Optimization with f-Divergence induced Risk Measures*,
  arXiv:2302.00452 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Countable rational Fenchel envelope and 1D extended-real Jensen inequality -/

section RationalEnvelopeAndJensen

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Countable rational biconjugacy envelope**: for any convex, lower semicontinuous, nonnegative
generator `φ : ℝ → EReal` with `φ 1 = 0` and `∀ z < 0, φ z = ⊤`, `φ z` equals the countable
supremum over rationals `q` with `divConjugate φ q ≠ ⊤` of `q * z - divConjugate φ q`. -/
theorem divBiconjugate_eq_iSup_rat {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) (hnn : ∀ z, 0 ≤ φ z) (z : ℝ) :
    φ z = ⨆ q : {q : ℚ // divConjugate φ (q : ℝ) ≠ ⊤},
      (((q.val : ℝ) * z : ℝ) : EReal) - divConjugate φ (q.val : ℝ) := by
  let ψ := divConjugate φ
  have hψ_bot : ∀ y, ψ y ≠ ⊥ := fun y ↦ divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) y
  have hψ0 : ψ 0 = 0 := by
    refine le_antisymm ?_ ?_
    · rw [divConjugate_le_iff]; intro w; simpa using EReal.sub_le_sub (le_refl (0 : EReal)) (hnn w)
    · simpa using id_le_divConjugate h1 0
  have hψ_mono : Monotone ψ := monotone_divConjugate hneg
  have hB : ∀ ℓ : ℝ →L[ℝ] ℝ, ∃ y : ℝ, ∀ x : ℝ, (LinearMap.mul ℝ ℝ) x y = ℓ x := fun ℓ ↦
    ⟨ℓ 1, fun x ↦ by
      change x * ℓ 1 = ℓ x
      rw [← smul_eq_mul, ← ℓ.map_smul, smul_eq_mul, mul_one]⟩
  have hbic := congrFun (TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hB hconv hlsc hbot) z
  rw [← hbic, TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun y ↦ ?_) (iSup_le fun q ↦ le_iSup_of_le (q.val : ℝ) (by
    simp only [LinearMap.flip_apply, LinearMap.mul_apply', mul_comm, ← divConjugate_def]
    rfl))
  simp only [LinearMap.flip_apply, LinearMap.mul_apply', mul_comm z y, ← divConjugate_def]
  set S : EReal := ⨆ q : {q : ℚ // ψ (q : ℝ) ≠ ⊤},
    (((q.val : ℝ) * z : ℝ) : EReal) - ψ (q.val : ℝ)
  by_cases hy_top : ψ y = ⊤
  · change ((y * z : ℝ) : EReal) - ψ y ≤ S
    rw [hy_top, EReal.sub_top]; exact bot_le
  · set ry := (ψ y).toReal
    have hry : ψ y = (ry : EReal) := (EReal.coe_toReal hy_top (hψ_bot y)).symm
    change ((y * z : ℝ) : EReal) - ψ y ≤ S
    rw [hry, ← EReal.coe_sub]
    by_contra! hlt
    have hS_ge0 : (0 : EReal) ≤ S := by
      refine le_iSup_of_le ⟨0, by simp [hψ0]⟩ ?_
      simp [hψ0]
    have hS_bot : S ≠ ⊥ := (EReal.bot_lt_coe 0 |>.trans_le hS_ge0).ne'
    have hS_top : S ≠ ⊤ := (hlt.trans (EReal.coe_lt_top _)).ne
    have hS_coe : S = ((S.toReal : ℝ) : EReal) := (EReal.coe_toReal hS_top hS_bot).symm
    rw [hS_coe, EReal.coe_lt_coe_iff] at hlt
    set ε := y * z - ry - S.toReal
    have hε : 0 < ε := sub_pos.mpr hlt
    set δ₀ := ε / (|z| + 1)
    have hδ₀ : 0 < δ₀ := div_pos hε (by positivity)
    obtain ⟨q, _, hq_hi⟩ := exists_rat_btwn (sub_lt_self y hδ₀)
    have hq_le : ψ (q : ℝ) ≤ ψ y := hψ_mono hq_hi.le
    have hq_top : ψ (q : ℝ) ≠ ⊤ := fun htop ↦ by
      rw [htop, hry] at hq_le
      exact EReal.coe_ne_top ry (top_le_iff.mp hq_le)
    set rq := (ψ (q : ℝ)).toReal
    have hrq : ψ (q : ℝ) = (rq : EReal) := (EReal.coe_toReal hq_top (hψ_bot _)).symm
    have hrq_le : rq ≤ ry := by rw [hrq, hry, EReal.coe_le_coe_iff] at hq_le; exact hq_le
    have hdiff_z : y * z - (q : ℝ) * z < ε := by
      have h1' : y * z - (q : ℝ) * z ≤ |y - (q : ℝ)| * |z| := by
        rw [← sub_mul]; calc (y - (q : ℝ)) * z ≤ |(y - (q : ℝ)) * z| := le_abs_self _
          _ = |y - (q : ℝ)| * |z| := abs_mul _ _
      have h2' : |y - (q : ℝ)| < δ₀ := by rw [abs_of_pos (sub_pos.mpr hq_hi)]; linarith
      have h3' : |y - (q : ℝ)| * |z| < δ₀ * (|z| + 1) := by
        nlinarith [abs_nonneg z, abs_nonneg (y - (q : ℝ))]
      have h4' : δ₀ * (|z| + 1) = ε := by dsimp [δ₀]; field_simp [(by positivity : |z| + 1 ≠ 0)]
      linarith
    have hlt_q : S.toReal < (q : ℝ) * z - rq := by dsimp [ε] at hdiff_z; linarith
    have hle_S : (((q : ℝ) * z - rq : ℝ) : EReal) ≤ S := by
      refine le_iSup_of_le ⟨q, hq_top⟩ ?_
      rw [hrq, ← EReal.coe_sub]
    rw [hS_coe, EReal.coe_le_coe_iff] at hle_S
    linarith

/-- **One-dimensional Jensen inequality** for nonnegative convex lower-semicontinuous extended-real
generators `φ : ℝ → EReal` without interior continuity assumptions at endpoint `0`: for any
probability measure `μ` and integrable `Z : Ω → ℝ`, if `φ (Z ω) ≠ ⊤` `μ`-a.e. and
`ω ↦ (φ (Z ω)).toReal` is `μ`-integrable, then `φ (∫ ω, Z ω ∂μ) ≤ ∫ ω, (φ (Z ω)).toReal ∂μ`. -/
theorem convex_lsc_ereal_integral_le {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) (hnn : ∀ z, 0 ≤ φ z)
    {Z : Ω → ℝ} (hZ_int : Integrable Z μ) (hφZ_top : ∀ᵐ ω ∂μ, φ (Z ω) ≠ ⊤)
    (hφZ_int : Integrable (fun ω ↦ (φ (Z ω)).toReal) μ) :
    φ (∫ ω, Z ω ∂μ) ≤ ((∫ ω, (φ (Z ω)).toReal ∂μ : ℝ) : EReal) := by
  rw [divBiconjugate_eq_iSup_rat hconv hlsc hbot hneg h1 hnn]
  refine iSup_le fun q ↦ ?_
  have hbot_ψ : divConjugate φ (q.val : ℝ) ≠ ⊥ :=
    divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) (q.val : ℝ)
  set rq := (divConjugate φ (q.val : ℝ)).toReal
  have hrq : divConjugate φ (q.val : ℝ) = (rq : EReal) := (EReal.coe_toReal q.property hbot_ψ).symm
  rw [hrq, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hae : ∀ᵐ ω ∂μ, (q.val : ℝ) * Z ω - rq ≤ (φ (Z ω)).toReal := by
    filter_upwards [hφZ_top] with ω hω
    have hsub := sub_le_divConjugate φ (Z ω) (q.val : ℝ)
    rw [← EReal.coe_toReal hω (hbot (Z ω)), hrq, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
    linarith
  have hint := integral_mono_ae ((hZ_int.const_mul (q.val : ℝ)).sub (integrable_const rq))
    hφZ_int hae
  change ∫ ω, (q.val : ℝ) * Z ω - rq ∂μ ≤ ∫ ω, (φ (Z ω)).toReal ∂μ at hint
  rwa [integral_sub (hZ_int.const_mul (q.val : ℝ)) (integrable_const rq), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hint

end RationalEnvelopeAndJensen

/-! ### Dual threshold $\bar{\alpha}(\phi, \delta)$ and strict risk gap below essential supremum -/

section DualThresholdAndRiskGap

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma coe_mul_ne_bot {a : ℝ} (ha : 0 ≤ a) {x : EReal} (hx : x ≠ ⊥) :
    (a : EReal) * x ≠ ⊥ := by
  induction x with
  | bot => exact absurd rfl hx
  | top =>
    rcases ha.eq_or_lt with rfl | hpos
    · simp
    · rw [EReal.coe_mul_top_of_pos hpos]; exact top_ne_bot
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _

/-- Maximum tail probability threshold
$\bar{\alpha}(\phi, \delta) = \sup\{\alpha \in [0, 1) \mid
\alpha \phi(0) + (1 - \alpha)\phi((1 - \alpha)^{-1}) \le \delta\}$
governing when the primal infimum defining `fDivRisk P φ δ X` is attained at a strictly
positive scale $t^\star > 0$. -/
noncomputable def maxDualThreshold (φ : ℝ → EReal) (δ : ℝ) : ℝ :=
  sSup {α : ℝ | α ∈ Set.Ico 0 1 ∧
    (α : EReal) * φ 0 + ((1 - α : ℝ) : EReal) * φ (1 - α)⁻¹ ≤ (δ : EReal)}

/-- Definitional equality for `ProbabilityTheory.maxDualThreshold`. -/
lemma maxDualThreshold_def (φ : ℝ → EReal) (δ : ℝ) :
    maxDualThreshold φ δ =
      sSup {α : ℝ | α ∈ Set.Ico 0 1 ∧
        (α : EReal) * φ 0 + ((1 - α : ℝ) : EReal) * φ (1 - α)⁻¹ ≤ (δ : EReal)} := by rfl

/-- `maxDualThreshold` is invariant under affine probability-conservation shifts
$\phi(z) \mapsto \phi(z) + C(z - 1)$. -/
theorem maxDualThreshold_add_linear {φ : ℝ → EReal} (hbot : ∀ z, φ z ≠ ⊥)
    (h1 : φ 1 = 0) (C δ : ℝ) :
    maxDualThreshold (fun z ↦ φ z + ((C * (z - 1) : ℝ) : EReal)) δ =
      maxDualThreshold φ δ := by
  let φ' : ℝ → EReal := fun z ↦ φ z + ((C * (z - 1) : ℝ) : EReal)
  have heq : {α : ℝ | α ∈ Set.Ico 0 1 ∧
      (α : EReal) * φ' 0 + ((1 - α : ℝ) : EReal) * φ' (1 - α)⁻¹ ≤ (δ : EReal)} =
      {α : ℝ | α ∈ Set.Ico 0 1 ∧
        (α : EReal) * φ 0 + ((1 - α : ℝ) : EReal) * φ (1 - α)⁻¹ ≤ (δ : EReal)} := by
    ext α
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro hα
    have h1a : 0 < 1 - α := sub_pos.mpr hα.2
    rcases hα.1.eq_or_lt with rfl | hα_pos
    · simp only [φ', sub_zero, inv_one, sub_self, mul_zero, EReal.coe_zero, add_zero, h1,
        EReal.zero_mul, EReal.coe_one]
    · suffices hsum : (α : EReal) * φ' 0 + ((1 - α : ℝ) : EReal) * φ' (1 - α)⁻¹ =
          (α : EReal) * φ 0 + ((1 - α : ℝ) : EReal) * φ (1 - α)⁻¹ by rw [hsum]
      induction h0 : φ 0 with
      | bot => exact absurd h0 (hbot 0)
      | top =>
        have hbot1 : ((1 - α : ℝ) : EReal) * φ' (1 - α)⁻¹ ≠ ⊥ :=
          coe_mul_ne_bot h1a.le (EReal.add_ne_bot_iff.mpr ⟨hbot _, EReal.coe_ne_bot _⟩)
        have hbot2 : ((1 - α : ℝ) : EReal) * φ (1 - α)⁻¹ ≠ ⊥ :=
          coe_mul_ne_bot h1a.le (hbot _)
        dsimp only [φ']
        rw [h0, EReal.top_add_coe, EReal.coe_mul_top_of_pos hα_pos, EReal.top_add_of_ne_bot hbot1,
          EReal.top_add_of_ne_bot hbot2]
      | coe r0 =>
        induction h1' : φ (1 - α)⁻¹ with
        | bot => exact absurd h1' (hbot _)
        | top =>
          have hbot1 : (α : EReal) * φ' 0 ≠ ⊥ := by
            dsimp only [φ']; rw [h0, ← EReal.coe_add, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
          have hbot2 : (α : EReal) * (r0 : EReal) ≠ ⊥ := by
            rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
          dsimp only [φ']
          rw [h1', EReal.top_add_coe, EReal.coe_mul_top_of_pos h1a,
            EReal.add_top_of_ne_bot hbot1, EReal.add_top_of_ne_bot hbot2]
        | coe r1 =>
          dsimp only [φ']
          rw [h0, h1', ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul,
            ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
            EReal.coe_eq_coe_iff]
          field_simp [h1a.ne']
          ring
  rw [maxDualThreshold_def, maxDualThreshold_def, heq]

private lemma cond_prob_measure_jensen {P : Measure Ω} [IsProbabilityMeasure P]
    {φ₀ : ℝ → EReal} (hconv₀ : Convex ℝ {p : ℝ × ℝ | φ₀ p.1 ≤ (p.2 : EReal)})
    (hlsc₀ : LowerSemicontinuous φ₀) (hbot₀ : ∀ z, φ₀ z ≠ ⊥)
    (hneg₀ : ∀ z < 0, φ₀ z = ⊤) (h1₀ : φ₀ 1 = 0) (hnn₀ : ∀ z, 0 ≤ φ₀ z)
    {s : Set Ω} (hs_pos : 0 < P.real s)
    {Z : Ω → ℝ} (hZ_int : Integrable Z P) (hφZ_top : ∀ᵐ ω ∂P, φ₀ (Z ω) ≠ ⊤)
    (hφZ_int : Integrable (fun ω ↦ (φ₀ (Z ω)).toReal) P) :
    ((P.real s : ℝ) : EReal) * φ₀ ((∫ ω in s, Z ω ∂P) / P.real s) ≤
      ((∫ ω in s, (φ₀ (Z ω)).toReal ∂P : ℝ) : EReal) := by
  have hs_ne0 : P s ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hs_pos
  let Q : Measure Ω := (P s)⁻¹ • P.restrict s
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hs_ne0 (measure_ne_top P s)⟩
  have hφZ_top_Q : ∀ᵐ ω ∂Q, φ₀ (Z ω) ≠ ⊤ :=
    Measure.ae_smul_measure (ae_restrict_of_ae hφZ_top) (P s)⁻¹
  have hZ_Q : Integrable Z Q :=
    hZ_int.integrableOn.smul_measure (by simp [hs_ne0])
  have hφ_Q : Integrable (fun ω ↦ (φ₀ (Z ω)).toReal) Q :=
    hφZ_int.integrableOn.smul_measure (by simp [hs_ne0])
  have hj := convex_lsc_ereal_integral_le hconv₀ hlsc₀ hbot₀ hneg₀ h1₀ hnn₀ hZ_Q
    hφZ_top_Q hφ_Q
  have h1' : ∫ ω, Z ω ∂Q = (∫ ω in s, Z ω ∂P) / P.real s := by
    simp only [Q, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, measureReal_def,
      div_eq_inv_mul]
  have h2' : ∫ ω, (φ₀ (Z ω)).toReal ∂Q = (∫ ω in s, (φ₀ (Z ω)).toReal ∂P) / P.real s := by
    simp only [Q, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, measureReal_def,
      div_eq_inv_mul]
  rw [h1', h2'] at hj
  have hmul := mul_le_mul_of_nonneg_left hj (EReal.coe_nonneg.mpr hs_pos.le)
  rwa [← EReal.coe_mul, mul_div_cancel₀ _ hs_pos.ne'] at hmul

private lemma lsc_weighted_pair_le {φ₀ : ℝ → EReal} (hlsc₀ : LowerSemicontinuous φ₀)
    (hnn₀ : ∀ z, 0 ≤ φ₀ z) {p₀ p₁ δ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp_sum : p₀ + p₁ = 1)
    {z₀ z₁ : ℕ → ℝ} {a₀ a₁ : ℝ}
    (hz₀ : Tendsto z₀ atTop (𝓝 a₀)) (hz₁ : Tendsto z₁ atTop (𝓝 a₁))
    (hle : ∀ n, (p₀ : EReal) * φ₀ (z₀ n) + (p₁ : EReal) * φ₀ (z₁ n) ≤ (δ : EReal)) :
    (p₀ : EReal) * φ₀ a₀ + (p₁ : EReal) * φ₀ a₁ ≤ (δ : EReal) := by
  by_contra! hgt
  obtain ⟨c₀, c₁, hc₀, hc₁, hc_sum⟩ :
      ∃ c₀ c₁ : ℝ, (c₀ : EReal) < φ₀ a₀ ∧ (c₁ : EReal) < φ₀ a₁ ∧ δ < p₀ * c₀ + p₁ * c₁ := by
    induction ha₀ : φ₀ a₀ with
    | bot => exact absurd (ha₀ ▸ hnn₀ a₀) (not_le_of_gt (EReal.bot_lt_coe 0))
    | top =>
      refine ⟨(δ + p₁ + 1) / p₀, -1, EReal.coe_lt_top _,
        (EReal.coe_lt_coe_iff.mpr (by norm_num) : ((-1 : ℝ) : EReal) < (0 : EReal)).trans_le
          (hnn₀ a₁), ?_⟩
      rw [mul_div_cancel₀ _ hp₀.ne']; linarith
    | coe r0 =>
      induction ha₁ : φ₀ a₁ with
      | bot => exact absurd (ha₁ ▸ hnn₀ a₁) (not_le_of_gt (EReal.bot_lt_coe 0))
      | top =>
        refine ⟨r0 - 1, (δ - p₀ * (r0 - 1) + 1) / p₁,
          EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _, ?_⟩
        rw [mul_div_cancel₀ _ hp₁.ne']; linarith
      | coe r1 =>
        rw [ha₀, ha₁, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
          EReal.coe_lt_coe_iff] at hgt
        set eps := (p₀ * r0 + p₁ * r1 - δ) / 2
        have heps : 0 < eps := by dsimp [eps]; linarith
        refine ⟨r0 - eps, r1 - eps, EReal.coe_lt_coe_iff.mpr (by linarith),
          EReal.coe_lt_coe_iff.mpr (by linarith), ?_⟩
        have heq : p₀ * (r0 - eps) + p₁ * (r1 - eps) = p₀ * r0 + p₁ * r1 - eps * (p₀ + p₁) := by
          ring
        rw [heq, hp_sum, mul_one]; dsimp [eps]; linarith
  have hev₀ : ∀ᶠ n in atTop, (c₀ : EReal) < φ₀ (z₀ n) := hz₀ (hlsc₀ a₀ (c₀ : EReal) hc₀)
  have hev₁ : ∀ᶠ n in atTop, (c₁ : EReal) < φ₀ (z₁ n) := hz₁ (hlsc₀ a₁ (c₁ : EReal) hc₁)
  obtain ⟨n, hn₀, hn₁⟩ := (hev₀.and hev₁).exists
  have hm₀ : ((p₀ * c₀ : ℝ) : EReal) ≤ (p₀ : EReal) * φ₀ (z₀ n) := by
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left hn₀.le (EReal.coe_nonneg.mpr hp₀.le)
  have hm₁ : ((p₁ * c₁ : ℝ) : EReal) ≤ (p₁ : EReal) * φ₀ (z₁ n) := by
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left hn₁.le (EReal.coe_nonneg.mpr hp₁.le)
  have hcomb := (add_le_add hm₀ hm₁).trans (hle n)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hcomb
  linarith

/-- **Strict risk gap below essential supremum**: under `0 < δ`, `1 ∈ int(dom(φ))`, `X ≤ M`
`P`-a.e., and `P.real {ω | M ≤ X ω} < 1 - maxDualThreshold φ δ`, the risk satisfies
`fDivRisk P φ δ X < (M : EReal)`. -/
theorem fDivRisk_lt_essSup_of_prob_lt {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0)
    (hz₁ : ∃ z₁ < 1, φ z₁ ≠ ⊤) (hz₂ : ∃ z₂ > 1, φ z₂ ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) {X : Ω → ℝ} (hX : Integrable X P) {M : ℝ}
    (hM_ub : ∀ᵐ ω ∂P, X ω ≤ M)
    (hpM : P.real {ω | M ≤ X ω} < 1 - maxDualThreshold φ δ) :
    fDivRisk P φ δ X < (M : EReal) := by
  set X₀ : Ω → ℝ := hX.aestronglyMeasurable.mk X
  have hX₀_meas : Measurable X₀ := hX.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hX_eq : X =ᵐ[P] X₀ := hX.aestronglyMeasurable.ae_eq_mk
  have hX₀_int : Integrable X₀ P := hX.congr hX_eq
  have hM₀_ub : ∀ᵐ ω ∂P, X₀ ω ≤ M := hM_ub.congr (hX_eq.mono fun ω h ↦ by simp [h])
  have hpM₀ : P.real {ω | M ≤ X₀ ω} < 1 - maxDualThreshold φ δ := by
    have hcongr : {ω | M ≤ X ω} =ᵐ[P] {ω | M ≤ X₀ ω} := by
      filter_upwards [hX_eq] with ω hω
      simp [hω]
    rwa [← measureReal_congr hcongr]
  have hinter : (⋂ n : ℕ, {ω | M - 1 / ((n : ℝ) + 1) ≤ X₀ ω}) = {ω | M ≤ X₀ ω} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
      have hn' : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have := mul_lt_mul_of_pos_right (hn.trans (lt_add_one (n : ℝ))) hε
        rwa [one_div_mul_cancel hε.ne', mul_comm] at this
      linarith [h n]
    · intro h n
      have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hanti : Antitone (fun n : ℕ ↦ {ω | M - 1 / ((n : ℝ) + 1) ≤ X₀ ω}) := by
    intro m n hmn ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have htend := tendsto_measure_iInter_atTop
    (fun n ↦ (measurableSet_le measurable_const hX₀_meas).nullMeasurableSet) hanti
    ⟨0, measure_ne_top P _⟩
  rw [hinter] at htend
  have htend_real : Tendsto (fun n : ℕ ↦ P.real {ω | M - 1 / ((n : ℝ) + 1) ≤ X₀ ω}) atTop
      (𝓝 (P.real {ω | M ≤ X₀ ω})) :=
    ((ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto).comp htend
  obtain ⟨N, hN⟩ := (htend_real.eventually (eventually_lt_nhds hpM₀)).exists
  set ε : ℝ := 1 / ((N : ℝ) + 1)
  have hε : 0 < ε := by positivity
  set s₁ : Set Ω := {ω | M - ε ≤ X₀ ω}
  set s₀ : Set Ω := s₁ᶜ
  have hs₁_meas : MeasurableSet s₁ := measurableSet_le measurable_const hX₀_meas
  have hs₀_meas : MeasurableSet s₀ := hs₁_meas.compl
  set p₁ : ℝ := P.real s₁
  set p₀ : ℝ := P.real s₀
  have hp_sum : p₀ + p₁ = 1 := by
    rw [add_comm]; exact (measureReal_add_measureReal_compl (μ := P) hs₁_meas).trans probReal_univ
  have hp₀_gt : maxDualThreshold φ δ < p₀ := by linarith
  rw [fDivRisk_congr_ae φ δ hX_eq]
  rcases (measureReal_nonneg (μ := P) (s := s₁)).eq_or_lt with hp₁_zero | hp₁_pos
  · have hs₁_null : P s₁ = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P s₁)).mp hp₁_zero.symm
    have hX₀_lt : ∀ᵐ ω ∂P, X₀ ω ≤ M - ε := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs₁_null] with ω hω
      exact (not_le.mp hω).le
    have hrisk_le := fDivRisk_mono_ae hneg h1 δ hX₀_int (integrable_const (M - ε)) hX₀_lt
    rw [fDivRisk_const hconv hlsc hbot h1 hδ.le (M - ε)] at hrisk_le
    exact hrisk_le.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  · obtain ⟨a, ha⟩ := exists_subgrad_one_of_interior hconv hbot h1 hz₁ hz₂
    let φ₀ : ℝ → EReal := fun z ↦ φ z + (((-a) * (z - 1) : ℝ) : EReal)
    have hconv₀ : Convex ℝ {p : ℝ × ℝ | φ₀ p.1 ≤ (p.2 : EReal)} :=
      convex_epigraph_ereal_add_linear hconv (-a)
    have hlsc₀ : LowerSemicontinuous φ₀ := lowerSemicontinuous_ereal_add_linear hlsc hbot (-a)
    have hbot₀ : ∀ z, φ₀ z ≠ ⊥ := fun z ↦ EReal.add_ne_bot_iff.mpr ⟨hbot z, EReal.coe_ne_bot _⟩
    have hneg₀ : ∀ z < 0, φ₀ z = ⊤ := fun z hz ↦ by
      dsimp only [φ₀]; rw [hneg z hz]; exact EReal.top_add_coe _
    have h1₀ : φ₀ 1 = 0 := by
      dsimp only [φ₀]; rw [h1, sub_self, mul_zero, EReal.coe_zero, add_zero]
    have hnn₀ : ∀ z, 0 ≤ φ₀ z := fun z ↦ by
      induction hfz : φ z with
      | bot => exact absurd hfz (hbot z)
      | top => dsimp only [φ₀]; rw [hfz]; exact (EReal.top_add_coe _).symm ▸ le_top
      | coe r =>
        have hle := ha z
        rw [hfz, EReal.coe_le_coe_iff] at hle
        dsimp only [φ₀]; rw [hfz, ← EReal.coe_add, EReal.coe_nonneg]; linarith
    have hthresh_nn : 0 ≤ maxDualThreshold φ δ :=
      le_csSup ⟨1, fun _ h ↦ h.1.2.le⟩ ⟨⟨le_rfl, zero_lt_one⟩, by simp [h1, hδ.le]⟩
    have hp₀_pos : 0 < p₀ := hthresh_nn.trans_lt hp₀_gt
    have hX₀_f_le : fDivRisk P φ₀ δ X₀ ≤ (M : EReal) := by
      have h1' := fDivRisk_mono_ae hneg₀ h1₀ δ hX₀_int (integrable_const M) hM₀_ub
      rwa [fDivRisk_const hconv₀ hlsc₀ hbot₀ h1₀ hδ.le M] at h1'
    by_contra! hge
    rw [← fDivRisk_add_linear_eq P φ (-a) δ X₀] at hge
    have heq_M : fDivRisk P φ₀ δ X₀ = (M : EReal) := le_antisymm hX₀_f_le hge
    set f₀ : Lp ℝ 1 P := (memLp_one_iff_integrable.mpr hX₀_int).toLp X₀
    have hf₀_ae : (f₀ : Ω → ℝ) =ᵐ[P] X₀ := MemLp.coeFn_toLp _
    rcases hz₁ with ⟨z₁, hz₁_lt, hz₁_top⟩
    rcases hz₂ with ⟨z₂, hz₂_gt, hz₂_top⟩
    have hdual := fDivRisk_eq_iSup_density_of_pos_delta hconv₀ hlsc₀ hbot₀ hneg₀ h1₀
      ⟨z₁, hz₁_lt, EReal.add_ne_top hz₁_top (EReal.coe_ne_top _)⟩
      ⟨z₂, hz₂_gt, EReal.add_ne_top hz₂_top (EReal.coe_ne_top _)⟩ hδ f₀
    rw [fDivRisk_congr_ae φ₀ δ hf₀_ae, heq_M] at hdual
    have hex_Z : ∀ n : ℕ, ∃ Z ∈ {Z ∈ fDivDensityBall P φ₀ δ | MemLp Z ∞ P},
        M - 1 / ((n : ℝ) + 1) < ∫ ω, (f₀ : Ω → ℝ) ω * Z ω ∂P := by
      intro n
      by_contra! hnot
      have hle : (⨆ Z ∈ {Z ∈ fDivDensityBall P φ₀ δ | MemLp Z ∞ P},
          ((∫ ω, (f₀ : Ω → ℝ) ω * Z ω ∂P : ℝ) : EReal)) ≤
          ((M - 1 / ((n : ℝ) + 1) : ℝ) : EReal) :=
        iSup₂_le fun Z hZ ↦ EReal.coe_le_coe_iff.mpr (hnot Z hZ)
      rw [← hdual, EReal.coe_le_coe_iff] at hle
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    choose Z hZ_mem hZ_gt using hex_Z
    set z₀ : ℕ → ℝ := fun n ↦ (∫ ω in s₀, Z n ω ∂P) / p₀
    set z₁ : ℕ → ℝ := fun n ↦ (∫ ω in s₁, Z n ω ∂P) / p₁
    have hsplit (n : ℕ) : p₀ * z₀ n + p₁ * z₁ n = 1 := by
      rcases (mem_fDivDensityBall_iff.mp (hZ_mem n).1) with ⟨hZ_int, _, hZ_one, _⟩
      have hsum_int : ∫ ω in s₀, Z n ω ∂P + ∫ ω in s₁, Z n ω ∂P = ∫ ω, Z n ω ∂P := by
        rw [add_comm, ← setIntegral_union disjoint_compl_right hs₀_meas hZ_int.integrableOn
          hZ_int.integrableOn, Set.union_compl_self, setIntegral_univ]
      rw [mul_div_cancel₀ _ hp₀_pos.ne', mul_div_cancel₀ _ hp₁_pos.ne', hsum_int, hZ_one]
    have hz₀_nn (n : ℕ) : 0 ≤ z₀ n := by
      rcases (mem_fDivDensityBall_iff.mp (hZ_mem n).1) with ⟨_, hZ_nn, _⟩
      exact div_nonneg (setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae hZ_nn)) hp₀_pos.le
    have hz₀_ub (n : ℕ) : z₀ n < 1 / (((n : ℝ) + 1) * ε * p₀) := by
      rcases (mem_fDivDensityBall_iff.mp (hZ_mem n).1) with ⟨hZ_int, hZ_nn, _⟩
      have hlt_ess : eLpNormEssSup (Z n) P < ⊤ := by
        have he := (hZ_mem n).2.eLpNorm_lt_top
        rwa [eLpNorm_exponent_top (hZ_mem n).2.aestronglyMeasurable] at he
      rw [eLpNormEssSup_lt_top_iff_isBoundedUnder] at hlt_ess
      rcases hlt_ess with ⟨C, hC⟩
      have hXZ_int : Integrable (fun ω ↦ X₀ ω * Z n ω) P := by
        refine (hX₀_int.abs.const_mul (C : ℝ)).mono'
          (hX₀_meas.aestronglyMeasurable.mul (hZ_mem n).2.aestronglyMeasurable) ?_
        filter_upwards [eventually_map.mp hC] with ω hω
        have hZ_le : |Z n ω| ≤ (C : ℝ) := by
          simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using hω
        rw [Real.norm_eq_abs, abs_mul, mul_comm (C : ℝ)]
        exact mul_le_mul_of_nonneg_left hZ_le (abs_nonneg (X₀ ω))
      have hint_eq : ∫ ω, (f₀ : Ω → ℝ) ω * Z n ω ∂P = ∫ ω, X₀ ω * Z n ω ∂P :=
        integral_congr_ae (hf₀_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
      have hXZ_gt : M - 1 / ((n : ℝ) + 1) < ∫ ω, X₀ ω * Z n ω ∂P := hint_eq ▸ hZ_gt n
      have hXZ_split : ∫ ω, X₀ ω * Z n ω ∂P =
          ∫ ω in s₀, X₀ ω * Z n ω ∂P + ∫ ω in s₁, X₀ ω * Z n ω ∂P := by
        rw [add_comm, ← setIntegral_union disjoint_compl_right hs₀_meas hXZ_int.integrableOn
          hXZ_int.integrableOn, Set.union_compl_self, setIntegral_univ]
      have hs₀_ub : ∫ ω in s₀, X₀ ω * Z n ω ∂P ≤ (M - ε) * (p₀ * z₀ n) := by
        rw [show (M - ε) * (p₀ * z₀ n) = ∫ ω in s₀, (M - ε) * Z n ω ∂P by
          rw [integral_const_mul, mul_div_cancel₀ _ hp₀_pos.ne']]
        refine integral_mono_ae hXZ_int.integrableOn (hZ_int.const_mul _).integrableOn ?_
        filter_upwards [ae_restrict_mem hs₀_meas, ae_restrict_of_ae hZ_nn] with ω hω_mem hω_nn
        exact mul_le_mul_of_nonneg_right (not_le.mp hω_mem).le hω_nn
      have hs₁_ub : ∫ ω in s₁, X₀ ω * Z n ω ∂P ≤ M * (p₁ * z₁ n) := by
        rw [show M * (p₁ * z₁ n) = ∫ ω in s₁, M * Z n ω ∂P by
          rw [integral_const_mul, mul_div_cancel₀ _ hp₁_pos.ne']]
        refine setIntegral_mono_ae hXZ_int.integrableOn (hZ_int.const_mul _).integrableOn ?_
        filter_upwards [hM₀_ub, hZ_nn] with ω hX_ω hZ_ω
        exact mul_le_mul_of_nonneg_right hX_ω hZ_ω
      have hcomb : M - 1 / ((n : ℝ) + 1) < M - ε * p₀ * z₀ n := by
        have hid : (M - ε) * (p₀ * z₀ n) + M * (p₁ * z₁ n) =
            M * (p₀ * z₀ n + p₁ * z₁ n) - ε * p₀ * z₀ n := by ring
        rw [hsplit n, mul_one] at hid
        linarith
      have hden : 0 < ((n : ℝ) + 1) * ε * p₀ := by positivity
      rw [lt_div_iff₀ hden]
      have hmul := mul_lt_mul_of_pos_left
        (show ε * p₀ * z₀ n < 1 / ((n : ℝ) + 1) by linarith)
        (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      have hinv : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 :=
        mul_one_div_cancel (by positivity : (n : ℝ) + 1 ≠ 0)
      linarith
    have hz₀_lim : Tendsto z₀ atTop (𝓝 0) := by
      have htop : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (ε * p₀)⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (ε * p₀)⁻¹
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop hz₀_nn fun n ↦ ?_
      have hlt := (hz₀_ub n).le
      rwa [show 1 / (((n : ℝ) + 1) * ε * p₀) = (1 / ((n : ℝ) + 1)) * (ε * p₀)⁻¹ by
        field_simp] at hlt
    have hz₁_lim : Tendsto z₁ atTop (𝓝 (1 - p₀)⁻¹) := by
      have hz₁_eq : z₁ = fun n ↦ (1 - p₀ * z₀ n) / p₁ := funext fun n ↦ by
        have := hsplit n; rw [eq_div_iff hp₁_pos.ne']; linarith
      rw [hz₁_eq, show (1 - p₀)⁻¹ = (1 - p₀ * 0) / p₁ by
        rw [mul_zero, sub_zero, show 1 - p₀ = p₁ by linarith, one_div]]
      exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul hz₀_lim)).div_const p₁
    have hpair_le (n : ℕ) : (p₀ : EReal) * φ₀ (z₀ n) + (p₁ : EReal) * φ₀ (z₁ n) ≤ (δ : EReal) := by
      rcases (mem_fDivDensityBall_iff.mp (hZ_mem n).1) with
        ⟨hZ_int, _, _, hφZ_top, hφZ_int, hφZ_le⟩
      have hJ₀ := cond_prob_measure_jensen hconv₀ hlsc₀ hbot₀ hneg₀ h1₀ hnn₀ hp₀_pos
        hZ_int hφZ_top hφZ_int
      have hJ₁ := cond_prob_measure_jensen hconv₀ hlsc₀ hbot₀ hneg₀ h1₀ hnn₀ hp₁_pos
        hZ_int hφZ_top hφZ_int
      have hsum_φ : ∫ ω in s₀, (φ₀ (Z n ω)).toReal ∂P + ∫ ω in s₁, (φ₀ (Z n ω)).toReal ∂P =
          ∫ ω, (φ₀ (Z n ω)).toReal ∂P := by
        rw [add_comm, ← setIntegral_union disjoint_compl_right hs₀_meas hφZ_int.integrableOn
          hφZ_int.integrableOn, Set.union_compl_self, setIntegral_univ]
      calc (p₀ : EReal) * φ₀ (z₀ n) + (p₁ : EReal) * φ₀ (z₁ n)
          ≤ ((∫ ω in s₀, (φ₀ (Z n ω)).toReal ∂P : ℝ) : EReal) +
              ((∫ ω in s₁, (φ₀ (Z n ω)).toReal ∂P : ℝ) : EReal) := add_le_add hJ₀ hJ₁
        _ = ((∫ ω, (φ₀ (Z n ω)).toReal ∂P : ℝ) : EReal) := by rw [← EReal.coe_add, hsum_φ]
        _ ≤ (δ : EReal) := EReal.coe_le_coe_iff.mpr hφZ_le
    have hlim_pair := lsc_weighted_pair_le hlsc₀ hnn₀ hp₀_pos hp₁_pos hp_sum hz₀_lim hz₁_lim
      hpair_le
    rw [show P.real s₁ = 1 - p₀ by linarith] at hlim_pair
    have hp₀_le_sup : p₀ ≤ maxDualThreshold φ₀ δ :=
      le_csSup ⟨1, fun _ h ↦ h.1.2.le⟩ ⟨⟨hp₀_pos.le, by linarith⟩, hlim_pair⟩
    rw [maxDualThreshold_add_linear hbot h1 (-a) δ] at hp₀_le_sup
    linarith

end DualThresholdAndRiskGap

end ProbabilityTheory
