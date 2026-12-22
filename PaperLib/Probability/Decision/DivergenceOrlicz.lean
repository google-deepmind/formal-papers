/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.DivergenceDuality

import PaperLib.Data.EReal.Scaling
import TauCeti.Data.EReal.Operations

/-!
# Orlicz Spaces, $L^p$ Coherence, and Density Balls for $f$-Divergence Risk Measures

This module extends the primal and discrete theory of $f$-divergence induced risk measures from
`PaperLib.Probability.Decision.DivergenceRisk` and
`PaperLib.Probability.Decision.DivergenceDuality` to arbitrary probability spaces $(\Omega, P)$:

* **Divergence Orlicz space $L^\psi$**: `ProbabilityTheory.MemDivOrlicz` defining
  $\{X \in L^0(P) : \exists t > 0,\; \mathbb{E}_P[\psi(t |X|)] < \infty\}$, vector-space closure,
  $L^1(P)$ containment, bounded containment, and finiteness of `fDivRisk P φ δ X` on $L^\psi$.
* **$L^1(P)$ and $L^\infty(P)$ coherence**: `ProbabilityTheory.l1FDivRisk` (extended-real coherent
  risk axioms on `Lp ℝ 1 P`) and `ProbabilityTheory.lInftyFDivRisk` (`IsCoherentRiskMeasure` on
  `Lp ℝ ∞ P` via `ProbabilityTheory.isCoherentRiskMeasure_lInftyFDivRisk`).
* **Density balls, weak duality, and pushforward invariance**: `ProbabilityTheory.fDivDensityBall`,
  `ProbabilityTheory.integrable_mul_of_memDivOrlicz_of_mem_fDivDensityBall`,
  `ProbabilityTheory.integral_mul_le_fDivRisk_of_mem_fDivDensityBall`, and
  `ProbabilityTheory.fDivRisk_comp_measurable`.

## Main declarations

* `ProbabilityTheory.MemDivOrlicz`, `ProbabilityTheory.fDivRisk_lt_top_of_memDivOrlicz`
* `ProbabilityTheory.l1FDivRisk`, `ProbabilityTheory.lInftyFDivRisk`,
  `ProbabilityTheory.isCoherentRiskMeasure_lInftyFDivRisk`
* `ProbabilityTheory.fDivDensityBall`, `ProbabilityTheory.mem_fDivDensityBall_self`,
  `ProbabilityTheory.integrable_mul_of_memDivOrlicz_of_mem_fDivDensityBall`,
  `ProbabilityTheory.integral_mul_le_fDivRisk_of_mem_fDivDensityBall`,
  `ProbabilityTheory.fDivRisk_comp_measurable`

## References

* Rui Ding, *f-Betas and Portfolio Optimization with f-Divergence induced Risk Measures*,
  arXiv:2302.00452 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set InformationTheory Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Divergence Orlicz spaces $L^\psi(P)$ -/

section OrliczSpace

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Membership in the divergence Orlicz space $L^\psi(P)$ associated with divergence generator
`φ : ℝ → EReal` (conjugate `ψ = divConjugate φ`): `X` is a.e. strongly measurable and there
exists `t > 0` such that `divConjugate φ (t * |X ω|)` is `P`-a.e. finite and its real part is
`P`-integrable. -/
def MemDivOrlicz (P : Measure Ω) (φ : ℝ → EReal) (X : Ω → ℝ) : Prop :=
  AEStronglyMeasurable X P ∧ ∃ t : ℝ, 0 < t ∧
    (∀ᵐ ω ∂P, divConjugate φ (t * |X ω|) ≠ ⊤) ∧
    Integrable (fun ω ↦ (divConjugate φ (t * |X ω|)).toReal) P

/-- Definitional equality for `ProbabilityTheory.MemDivOrlicz`. -/
lemma memDivOrlicz_def (P : Measure Ω) (φ : ℝ → EReal) (X : Ω → ℝ) :
    MemDivOrlicz P φ X = (AEStronglyMeasurable X P ∧ ∃ t : ℝ, 0 < t ∧
      (∀ᵐ ω ∂P, divConjugate φ (t * |X ω|) ≠ ⊤) ∧
      Integrable (fun ω ↦ (divConjugate φ (t * |X ω|)).toReal) P) := by rfl

/-- Equivalence characterization for `ProbabilityTheory.MemDivOrlicz`. -/
@[simp, grind =]
lemma memDivOrlicz_iff {P : Measure Ω} {φ : ℝ → EReal} {X : Ω → ℝ} :
    MemDivOrlicz P φ X ↔ AEStronglyMeasurable X P ∧ ∃ t : ℝ, 0 < t ∧
      (∀ᵐ ω ∂P, divConjugate φ (t * |X ω|) ≠ ⊤) ∧
      Integrable (fun ω ↦ (divConjugate φ (t * |X ω|)).toReal) P := by rfl

/-- Any function in `MemDivOrlicz P φ` is a.e. strongly measurable. -/
lemma MemDivOrlicz.aestronglyMeasurable {P : Measure Ω} {φ : ℝ → EReal} {X : Ω → ℝ}
    (hX : MemDivOrlicz P φ X) : AEStronglyMeasurable X P := hX.1

/-- `MemDivOrlicz` is invariant under `P`-almost-everywhere equality. -/
theorem MemDivOrlicz.congr_ae {P : Measure Ω} {φ : ℝ → EReal} {X Y : Ω → ℝ}
    (hX : MemDivOrlicz P φ X) (hXY : X =ᵐ[P] Y) : MemDivOrlicz P φ Y := by
  rcases hX with ⟨hm, t, ht, hfin, hint⟩
  refine ⟨hm.congr hXY, t, ht, ?_, hint.congr (hXY.mono fun ω hω ↦ by dsimp only; rw [hω])⟩
  filter_upwards [hfin, hXY] with ω hω heq
  simpa only [heq] using hω

/-- Every element of $L^\psi(P)$ is `P`-integrable when `φ 1 = 0`. -/
theorem MemDivOrlicz.integrable {P : Measure Ω} {φ : ℝ → EReal} (h1 : φ 1 = 0)
    {X : Ω → ℝ} (hX : MemDivOrlicz P φ X) : Integrable X P := by
  rcases hX with ⟨hm, t, ht, hfin, hint⟩
  have hbot : ∀ y, divConjugate φ y ≠ ⊥ := fun y ↦
    divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) y
  refine (hint.const_mul t⁻¹).mono' hm ?_
  filter_upwards [hfin] with ω hω
  have hle := id_le_divConjugate h1 (t * |X ω|)
  rw [← EReal.coe_toReal hω (hbot _), EReal.coe_le_coe_iff] at hle
  rw [Real.norm_eq_abs]
  have h1' : |X ω| = t⁻¹ * (t * |X ω|) := by field_simp [ht.ne']
  conv_lhs => rw [h1']
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht.le)

/-- `MemDivOrlicz` is invariant under negation. -/
theorem MemDivOrlicz.neg {P : Measure Ω} {φ : ℝ → EReal} {X : Ω → ℝ}
    (hX : MemDivOrlicz P φ X) : MemDivOrlicz P φ (-X) := by
  rcases hX with ⟨hm, t, ht, hfin, hint⟩
  refine ⟨hm.neg, t, ht, hfin.mono fun ω hω ↦ ?_,
    hint.congr (ae_of_all _ fun ω ↦ by simp)⟩
  simpa [abs_neg] using hω

/-- Zero belongs to `MemDivOrlicz P φ` whenever `divConjugate φ 0 ≠ ⊤`. -/
theorem MemDivOrlicz.zero {P : Measure Ω} [IsFiniteMeasure P] {φ : ℝ → EReal}
    (h0 : divConjugate φ 0 ≠ ⊤) : MemDivOrlicz P φ (0 : Ω → ℝ) :=
  ⟨aestronglyMeasurable_zero, 1, zero_lt_one, ae_of_all _ fun _ ↦ by simpa using h0,
    (integrable_const (divConjugate φ 0).toReal).congr (ae_of_all _ fun _ ↦ by simp)⟩

/-- Every bounded a.e. strongly measurable function belongs to `MemDivOrlicz` whenever there exists
`y₁ > 0` with `divConjugate φ y₁ ≠ ⊤`. -/
theorem MemDivOrlicz.of_bdd {P : Measure Ω} [IsFiniteMeasure P] {φ : ℝ → EReal}
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {y₁ : ℝ} (hy₁_pos : 0 < y₁)
    (hy₁ : divConjugate φ y₁ ≠ ⊤) {X : Ω → ℝ} (hm : AEStronglyMeasurable X P)
    {M : ℝ} (hXM : ∀ᵐ ω ∂P, |X ω| ≤ M) : MemDivOrlicz P φ X := by
  set M' := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set t := y₁ / M'
  have ht : 0 < t := div_pos hy₁_pos hM'_pos
  have hbot : ∀ y, divConjugate φ y ≠ ⊥ := fun y ↦
    divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) y
  have hle_y₁ : ∀ᵐ ω ∂P, t * |X ω| ≤ y₁ := by
    filter_upwards [hXM] with ω hω
    calc t * |X ω| ≤ t * M' := mul_le_mul_of_nonneg_left (hω.trans (le_max_left M 1)) ht.le
      _ = y₁ := by dsimp [t]; field_simp [hM'_pos.ne']
  have hfin : ∀ᵐ ω ∂P, divConjugate φ (t * |X ω|) ≠ ⊤ := by
    filter_upwards [hle_y₁] with ω hω htop
    have hm_le := monotone_divConjugate hneg hω
    rw [htop] at hm_le
    exact hy₁ (top_le_iff.mp hm_le)
  refine ⟨hm, t, ht, hfin, ?_⟩
  have hm_conj : AEStronglyMeasurable (fun ω ↦ (divConjugate φ (t * |X ω|)).toReal) P :=
    ((lowerSemicontinuous_divConjugate φ).measurable.ereal_toReal.comp_aemeasurable
      (hm.norm.aemeasurable.const_mul t)).aestronglyMeasurable
  set C := max |(divConjugate φ y₁).toReal| 0
  refine Integrable.of_bound hm_conj C ?_
  filter_upwards [hfin, hle_y₁] with ω hω hle
  have h1_le := id_le_divConjugate h1 (t * |X ω|)
  have h2_le := monotone_divConjugate hneg hle
  rw [← EReal.coe_toReal hω (hbot _), EReal.coe_le_coe_iff] at h1_le
  rw [← EReal.coe_toReal hω (hbot _), ← EReal.coe_toReal hy₁ (hbot _), EReal.coe_le_coe_iff]
    at h2_le
  have hnn : 0 ≤ (divConjugate φ (t * |X ω|)).toReal :=
    (mul_nonneg ht.le (abs_nonneg _)).trans h1_le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact h2_le.trans ((le_abs_self _).trans (le_max_left _ _))

/-- Scalar multiplication preserves `MemDivOrlicz P φ` when `divConjugate φ 0 ≠ ⊤` (or `c ≠ 0`). -/
theorem MemDivOrlicz.const_smul {P : Measure Ω} [IsFiniteMeasure P] {φ : ℝ → EReal}
    (h0 : divConjugate φ 0 ≠ ⊤) (c : ℝ) {X : Ω → ℝ}
    (hX : MemDivOrlicz P φ X) : MemDivOrlicz P φ (c • X) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]
    exact MemDivOrlicz.zero h0
  · rcases hX with ⟨hm, t, ht, hfin, hint⟩
    refine ⟨hm.const_smul c, t / |c|, div_pos ht (abs_pos.mpr hc), ?_, ?_⟩
    · filter_upwards [hfin] with ω hω
      have heq : (t / |c|) * |(c • X) ω| = t * |X ω| := by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
        field_simp [(abs_pos.mpr hc).ne']
      rwa [heq]
    · refine hint.congr (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      have heq : (t / |c|) * |(c • X) ω| = t * |X ω| := by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
        field_simp [(abs_pos.mpr hc).ne']
      rw [heq]

/-- Addition preserves `MemDivOrlicz P φ` when `φ` is `⊤` on `(-∞, 0)` and `φ 1 = 0`. -/
theorem MemDivOrlicz.add {P : Measure Ω} {φ : ℝ → EReal}
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {X Y : Ω → ℝ}
    (hX : MemDivOrlicz P φ X) (hY : MemDivOrlicz P φ Y) : MemDivOrlicz P φ (X + Y) := by
  rcases hX with ⟨hmX, t₁, ht₁, hfin₁, hint₁⟩
  rcases hY with ⟨hmY, t₂, ht₂, hfin₂, hint₂⟩
  have hbot : ∀ y, divConjugate φ y ≠ ⊥ := fun y ↦
    divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) y
  set t := (t₁⁻¹ + t₂⁻¹)⁻¹
  have hsum_pos : 0 < t₁⁻¹ + t₂⁻¹ := by positivity
  have ht : 0 < t := inv_pos.mpr hsum_pos
  set a := t / t₁
  set b := t / t₂
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hab : a + b = 1 := by
    dsimp [a, b, t]
    field_simp [ht₁.ne', ht₂.ne']
  have hle_pt : ∀ ω, t * |(X + Y) ω| ≤ a * (t₁ * |X ω|) + b * (t₂ * |Y ω|) := fun ω ↦ by
    have htri : |(X + Y) ω| ≤ |X ω| + |Y ω| := abs_add_le (X ω) (Y ω)
    have hm := mul_le_mul_of_nonneg_left htri ht.le
    have hid : t * (|X ω| + |Y ω|) = a * (t₁ * |X ω|) + b * (t₂ * |Y ω|) := by
      dsimp [a, b]
      field_simp [ht₁.ne', ht₂.ne']
    exact hm.trans_eq hid
  have hfin : ∀ᵐ ω ∂P, divConjugate φ (t * |(X + Y) ω|) ≠ ⊤ := by
    filter_upwards [hfin₁, hfin₂] with ω h1_top h2_top htop
    have hmono := monotone_divConjugate hneg (hle_pt ω)
    have hcvx := divConjugate_convex_le ha hb hab (hbot (t₁ * |X ω|)) (hbot (t₂ * |Y ω|))
    have hle_top := hmono.trans hcvx
    rw [htop] at hle_top
    rw [← EReal.coe_toReal h1_top (hbot _), ← EReal.coe_toReal h2_top (hbot _),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hle_top
    exact EReal.coe_ne_top _ (top_le_iff.mp hle_top)
  refine ⟨hmX.add hmY, t, ht, hfin, ?_⟩
  have hm_sum : AEStronglyMeasurable (fun ω ↦ (divConjugate φ (t * |(X + Y) ω|)).toReal) P :=
    ((lowerSemicontinuous_divConjugate φ).measurable.ereal_toReal.comp_aemeasurable
      ((hmX.add hmY).norm.aemeasurable.const_mul t)).aestronglyMeasurable
  refine ((hint₁.const_mul a).add (hint₂.const_mul b)).mono' hm_sum ?_
  filter_upwards [hfin, hfin₁, hfin₂] with ω hω h1_top h2_top
  have h0_le : 0 ≤ (divConjugate φ (t * |(X + Y) ω|)).toReal := by
    have hle := id_le_divConjugate h1 (t * |(X + Y) ω|)
    rw [← EReal.coe_toReal hω (hbot _), EReal.coe_le_coe_iff] at hle
    exact (mul_nonneg ht.le (abs_nonneg _)).trans hle
  have hle_comb := (monotone_divConjugate hneg (hle_pt ω)).trans
    (divConjugate_convex_le ha hb hab (hbot (t₁ * |X ω|)) (hbot (t₂ * |Y ω|)))
  rw [← EReal.coe_toReal hω (hbot _), ← EReal.coe_toReal h1_top (hbot _),
    ← EReal.coe_toReal h2_top (hbot _), ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_comb
  rw [Real.norm_eq_abs, abs_of_nonneg h0_le]
  exact hle_comb

/-- Every random variable in `MemDivOrlicz P φ` has finite `fDivRisk P φ δ X < ⊤` whenever `φ` is
`⊤` on `(-∞, 0)` and `φ 1 = 0`. -/
theorem fDivRisk_lt_top_of_memDivOrlicz {P : Measure Ω}
    {φ : ℝ → EReal} (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) (δ : ℝ)
    {X : Ω → ℝ} (hX : MemDivOrlicz P φ X) : fDivRisk P φ δ X < ⊤ := by
  have hX_int : Integrable X P := hX.integrable h1
  rcases hX with ⟨_, t₀, ht₀, hfin, hint⟩
  have hbot : ∀ y, divConjugate φ y ≠ ⊥ := fun y ↦
    divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) y
  set t := t₀⁻¹
  have ht : 0 < t := inv_pos.mpr ht₀
  refine (fDivRisk_le_obj P φ δ X ht 0).trans_lt ?_
  rw [fDivRiskObj_of_integrable φ δ hX_int]
  refine EReal.add_lt_top (EReal.coe_lt_top _).ne ?_
  rw [ne_eq, EReal.coe_ennreal_eq_top_iff]
  refine (ENNReal.mul_lt_top_iff.mpr (Or.inl ⟨ENNReal.ofReal_lt_top, ?_⟩)).ne
  have hle_abs : ∀ ω, X ω / t - 0 ≤ t₀ * |X ω| := fun ω ↦ by
    rw [sub_zero, show X ω / t = t₀ * X ω by dsimp [t]; rw [div_inv_eq_mul, mul_comm]]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) ht₀.le
  have hpt : ∀ᵐ ω ∂P, divConjugateExcess φ (X ω / t - 0) ≤
      ENNReal.ofReal ((divConjugate φ (t₀ * |X ω|)).toReal - t₀ * X ω) := by
    filter_upwards [hfin] with ω hω
    have heq_t : X ω / t - 0 = t₀ * X ω := by dsimp [t]; rw [sub_zero, div_inv_eq_mul, mul_comm]
    rw [divConjugateExcess_def, heq_t]
    have hm := monotone_divConjugate hneg (by simpa only [heq_t] using hle_abs ω :
      t₀ * X ω ≤ t₀ * |X ω|)
    rw [← EReal.coe_toReal hω (hbot _)] at hm
    have hsub := EReal.sub_le_sub hm (le_refl ((t₀ * X ω : ℝ) : EReal))
    rw [← EReal.coe_sub] at hsub
    exact (EReal.toENNReal_le_toENNReal hsub).trans_eq (EReal.real_coe_toENNReal _)
  have hint_ub : Integrable (fun ω ↦ (divConjugate φ (t₀ * |X ω|)).toReal - t₀ * X ω) P :=
    hint.sub (hX_int.const_mul t₀)
  have hnn_ub : ∀ᵐ ω ∂P, 0 ≤ (divConjugate φ (t₀ * |X ω|)).toReal - t₀ * X ω := by
    filter_upwards [hfin] with ω hω
    have h1' := id_le_divConjugate h1 (t₀ * X ω)
    have h2' := monotone_divConjugate hneg (by
      exact mul_le_mul_of_nonneg_left (le_abs_self (X ω)) ht₀.le)
    have hc := h1'.trans h2'
    rw [← EReal.coe_toReal hω (hbot _), EReal.coe_le_coe_iff] at hc
    linarith
  calc ∫⁻ ω, divConjugateExcess φ (X ω / t - 0) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((divConjugate φ (t₀ * |X ω|)).toReal - t₀ * X ω) ∂P :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal (∫ ω, ((divConjugate φ (t₀ * |X ω|)).toReal - t₀ * X ω) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hint_ub hnn_ub).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

end OrliczSpace

/-! ### Bundled $L^1(P)$ and $L^\infty(P)$ Coherence Axioms -/

section LpCoherence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Extended-real $f$-divergence induced risk measure on `Lp ℝ 1 P`. -/
noncomputable def l1FDivRisk (P : Measure Ω) (φ : ℝ → EReal) (δ : ℝ) (f : Lp ℝ 1 P) : EReal :=
  fDivRisk P φ δ f

/-- Definitional equality for `ProbabilityTheory.l1FDivRisk`. -/
lemma l1FDivRisk_def (P : Measure Ω) (φ : ℝ → EReal) (δ : ℝ) :
    l1FDivRisk P φ δ = fun f : Lp ℝ 1 P ↦ fDivRisk P φ δ f := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.l1FDivRisk`. -/
@[simp, grind =]
lemma l1FDivRisk_apply (P : Measure Ω) (φ : ℝ → EReal) (δ : ℝ) (f : Lp ℝ 1 P) :
    l1FDivRisk P φ δ f = fDivRisk P φ δ f := by rfl

/-- **Monotonicity on `Lp ℝ 1 P`**: `f ≤ g → l1FDivRisk P φ δ f ≤ l1FDivRisk P φ δ g`. -/
theorem l1FDivRisk_mono {P : Measure Ω} {φ : ℝ → EReal}
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) (δ : ℝ) {f g : Lp ℝ 1 P} (hfg : f ≤ g) :
    l1FDivRisk P φ δ f ≤ l1FDivRisk P φ δ g :=
  fDivRisk_mono_ae hneg h1 δ (L1.integrable_coeFn f) (L1.integrable_coeFn g)
    ((Lp.coeFn_le f g).mpr hfg)

/-- **Cash-translation equivariance on `Lp ℝ 1 P`**:
`l1FDivRisk P φ δ (f + c • Lp.const 1 P 1) = l1FDivRisk P φ δ f + c`. -/
theorem l1FDivRisk_add_const {P : Measure Ω} [IsProbabilityMeasure P] (φ : ℝ → EReal)
    (δ : ℝ) (f : Lp ℝ 1 P) (c : ℝ) :
    l1FDivRisk P φ δ (f + c • Lp.const 1 P (1 : ℝ)) = l1FDivRisk P φ δ f + (c : EReal) := by
  have hae : ((f + c • Lp.const 1 P (1 : ℝ) : Lp ℝ 1 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ f ω + c := by
    filter_upwards [Lp.coeFn_add f (c • Lp.const 1 P (1 : ℝ)),
      Lp.coeFn_smul c (Lp.const 1 P (1 : ℝ)), Lp.coeFn_const 1 P (1 : ℝ)]
      with ω hadd hsmul hconst
    simp only [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hconst, Function.const_apply,
      smul_eq_mul, mul_one]
  rw [l1FDivRisk_apply, l1FDivRisk_apply, fDivRisk_congr_ae φ δ hae,
    fDivRisk_add_const φ δ (L1.integrable_coeFn f) c]

/-- **Positive homogeneity on `Lp ℝ 1 P`** for `0 ≤ c` and `0 ≤ δ`. -/
theorem l1FDivRisk_const_smul_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥) (h1 : φ 1 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) {c : ℝ} (hc : 0 ≤ c) (f : Lp ℝ 1 P) :
    l1FDivRisk P φ δ (c • f) = (c : EReal) * l1FDivRisk P φ δ f := by
  rw [l1FDivRisk_apply, l1FDivRisk_apply, fDivRisk_congr_ae φ δ (Lp.coeFn_smul c f)]
  exact fDivRisk_const_mul_of_nonneg hconv hlsc hbot h1 hδ (L1.integrable_coeFn f) hc

/-- **Subadditivity on `Lp ℝ 1 P`** for `0 ≤ δ`. -/
theorem l1FDivRisk_add_le {P : Measure Ω} {φ : ℝ → EReal}
    (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ) (f g : Lp ℝ 1 P) :
    l1FDivRisk P φ δ (f + g) ≤ l1FDivRisk P φ δ f + l1FDivRisk P φ δ g := by
  rw [l1FDivRisk_apply, l1FDivRisk_apply, l1FDivRisk_apply,
    fDivRisk_congr_ae φ δ (Lp.coeFn_add f g)]
  exact fDivRisk_add_le h1 hδ (L1.integrable_coeFn f) (L1.integrable_coeFn g)

/-- Real-valued $f$-divergence induced risk measure on essentially bounded losses `Lp ℝ ∞ P`. -/
noncomputable def lInftyFDivRisk (P : Measure Ω) (φ : ℝ → EReal) (δ : ℝ)
    (f : Lp ℝ ∞ P) : ℝ :=
  (fDivRisk P φ δ f).toReal

/-- Definitional equality for `ProbabilityTheory.lInftyFDivRisk`. -/
lemma lInftyFDivRisk_def (P : Measure Ω) (φ : ℝ → EReal) (δ : ℝ) :
    lInftyFDivRisk P φ δ = fun f : Lp ℝ ∞ P ↦ (fDivRisk P φ δ f).toReal := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.lInftyFDivRisk`. -/
@[simp, grind =]
lemma lInftyFDivRisk_apply (P : Measure Ω) (φ : ℝ → EReal) (δ : ℝ) (f : Lp ℝ ∞ P) :
    lInftyFDivRisk P φ δ f = (fDivRisk P φ δ f).toReal := by rfl

private lemma memLp_top_integrable_and_bdd {P : Measure Ω} [IsFiniteMeasure P] (f : Lp ℝ ∞ P) :
    Integrable (f : Ω → ℝ) P ∧ ∃ M : ℝ, ∀ᵐ ω ∂P, |f ω| ≤ M := by
  have hmem := Lp.memLp f
  have hint : Integrable (f : Ω → ℝ) P := hmem.integrable le_top
  have hlt : eLpNormEssSup (f : Ω → ℝ) P < ⊤ := by
    have he := hmem.eLpNorm_lt_top
    rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at he
  rw [eLpNormEssSup_lt_top_iff_isBoundedUnder] at hlt
  rcases hlt with ⟨C, hC⟩
  refine ⟨hint, (C : ℝ), ?_⟩
  filter_upwards [eventually_map.mp hC] with ω hω
  have hω' : (‖f ω‖₊ : ℝ) ≤ C := hω
  rwa [coe_nnNorm, Real.norm_eq_abs] at hω'

/-- **Coherence of $f$-divergence risk measures on $L^\infty(P)$**: without topological
hypotheses on $\Omega$, `lInftyFDivRisk P φ δ` satisfies
`IsCoherentRiskMeasure (Lp.const ∞ P 1)`. -/
theorem isCoherentRiskMeasure_lInftyFDivRisk {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsCoherentRiskMeasure (Lp.const ∞ P (1 : ℝ)) (lInftyFDivRisk P φ δ) := by
  obtain ⟨y₀, hy₀⟩ := exists_divConjugate_ne_top hconv hlsc hbot h1
  have hfin : ∀ f : Lp ℝ ∞ P, fDivRisk P φ δ f ≠ ⊤ ∧ fDivRisk P φ δ f ≠ ⊥ := fun f ↦ by
    obtain ⟨hint, M, hM⟩ := memLp_top_integrable_and_bdd f
    exact ⟨(fDivRisk_lt_top_of_bddAbove hneg h1 hy₀ δ hint
      (hM.mono fun _ hω ↦ (le_abs_self _).trans hω)).ne, fDivRisk_ne_bot P φ hδ f⟩
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun f g hfg ↦ ?_, fun f c ↦ ?_⟩, fun c hc f ↦ ?_, fun f g ↦ ?_⟩
  · exact EReal.toReal_le_toReal
      (fDivRisk_mono_ae hneg h1 δ (memLp_top_integrable_and_bdd f).1
        (memLp_top_integrable_and_bdd g).1 ((Lp.coeFn_le f g).mpr hfg))
      (hfin f).2 (hfin g).1
  · have hae : ((f + c • Lp.const ∞ P (1 : ℝ) : Lp ℝ ∞ P) : Ω → ℝ) =ᵐ[P] fun ω ↦ f ω + c := by
      filter_upwards [Lp.coeFn_add f (c • Lp.const ∞ P (1 : ℝ)),
        Lp.coeFn_smul c (Lp.const ∞ P (1 : ℝ)), Lp.coeFn_const ∞ P (1 : ℝ)]
        with ω hadd hsmul hconst
      simp only [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hconst, Function.const_apply,
        smul_eq_mul, mul_one]
    rw [lInftyFDivRisk_apply, lInftyFDivRisk_apply, fDivRisk_congr_ae φ δ hae,
      fDivRisk_add_const φ δ (memLp_top_integrable_and_bdd f).1 c,
      EReal.toReal_add (hfin f).1 (hfin f).2 (EReal.coe_ne_top c) (EReal.coe_ne_bot c),
      EReal.toReal_coe]
  · have hae : ((c • f : Lp ℝ ∞ P) : Ω → ℝ) =ᵐ[P] fun ω ↦ c * f ω := Lp.coeFn_smul c f
    rw [lInftyFDivRisk_apply, lInftyFDivRisk_apply, fDivRisk_congr_ae φ δ hae,
      fDivRisk_const_mul_of_nonneg hconv hlsc hbot h1 hδ
        (memLp_top_integrable_and_bdd f).1 hc,
      EReal.toReal_mul, EReal.toReal_coe]
  · have hae : ((f + g : Lp ℝ ∞ P) : Ω → ℝ) =ᵐ[P] (f : Ω → ℝ) + (g : Ω → ℝ) := Lp.coeFn_add f g
    have hfin_fg : fDivRisk P φ δ ((f : Ω → ℝ) + (g : Ω → ℝ)) ≠ ⊤ ∧
        fDivRisk P φ δ ((f : Ω → ℝ) + (g : Ω → ℝ)) ≠ ⊥ := by
      rw [← fDivRisk_congr_ae φ δ hae]
      exact hfin (f + g)
    rw [lInftyFDivRisk_apply, lInftyFDivRisk_apply, lInftyFDivRisk_apply,
      fDivRisk_congr_ae φ δ hae]
    have hadd := fDivRisk_add_le h1 hδ (memLp_top_integrable_and_bdd f).1
      (memLp_top_integrable_and_bdd g).1
    exact (EReal.toReal_le_toReal hadd hfin_fg.2
      (EReal.add_ne_top (hfin f).1 (hfin g).1)).trans_eq
      (EReal.toReal_add (hfin f).1 (hfin f).2 (hfin g).1 (hfin g).2)

end LpCoherence

/-! ### General-space density balls and weak duality -/

section GeneralDensityBall

variable {Ω : Type*} [MeasurableSpace Ω]

/-- General-space $f$-divergence Radon--Nikodym density ball $M_{\phi,\delta}(P)$ of probability
densities $Z \in L^1(P)$ satisfying $Z \ge 0$ a.e., $\int Z\,dP = 1$, $\phi(Z) < \infty$ a.e.,
and $\int \phi(Z)\,dP \le \delta$. -/
def fDivDensityBall (P : Measure Ω) (φ : ℝ → EReal) (δ : ℝ) : Set (Ω → ℝ) :=
  {Z : Ω → ℝ | Integrable Z P ∧ (∀ᵐ ω ∂P, 0 ≤ Z ω) ∧ ∫ ω, Z ω ∂P = 1 ∧
    (∀ᵐ ω ∂P, φ (Z ω) ≠ ⊤) ∧ Integrable (fun ω ↦ (φ (Z ω)).toReal) P ∧
    ∫ ω, (φ (Z ω)).toReal ∂P ≤ δ}

/-- Equivalence characterization for `ProbabilityTheory.fDivDensityBall`. -/
@[simp, grind =]
lemma mem_fDivDensityBall_iff {P : Measure Ω} {φ : ℝ → EReal} {δ : ℝ} {Z : Ω → ℝ} :
    Z ∈ fDivDensityBall P φ δ ↔
      Integrable Z P ∧ (∀ᵐ ω ∂P, 0 ≤ Z ω) ∧ ∫ ω, Z ω ∂P = 1 ∧
        (∀ᵐ ω ∂P, φ (Z ω) ≠ ⊤) ∧ Integrable (fun ω ↦ (φ (Z ω)).toReal) P ∧
        ∫ ω, (φ (Z ω)).toReal ∂P ≤ δ := by rfl

/-- The constant unit density `1` belongs to `fDivDensityBall P φ δ` whenever `φ 1 = 0` and
`0 ≤ δ`. -/
theorem mem_fDivDensityBall_self {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    (fun _ : Ω ↦ (1 : ℝ)) ∈ fDivDensityBall P φ δ := by
  refine ⟨integrable_const 1, ae_of_all _ fun _ ↦ zero_le_one, by simp,
    ae_of_all _ fun _ ↦ by simp [h1], ?_, ?_⟩
  · simp [h1]
  · simp [h1, hδ]

/-- Every `X ∈ MemDivOrlicz P φ` pairs integrably with every `Z ∈ fDivDensityBall P φ δ`. -/
theorem integrable_mul_of_memDivOrlicz_of_mem_fDivDensityBall {P : Measure Ω}
    {φ : ℝ → EReal} (hbot : ∀ z, φ z ≠ ⊥) (h1 : φ 1 = 0) {δ : ℝ}
    {X Z : Ω → ℝ} (hX : MemDivOrlicz P φ X) (hZ : Z ∈ fDivDensityBall P φ δ) :
    Integrable (fun ω ↦ X ω * Z ω) P := by
  rcases hX with ⟨hmX, t₀, ht₀, hfinX, hintX⟩
  rcases hZ with ⟨hZ_int, hZ_nn, _, hφZ_top, hφZ_int, _⟩
  have hbot_ψ : ∀ y, divConjugate φ y ≠ ⊥ := fun y ↦
    divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) y
  have hmXZ : AEStronglyMeasurable (fun ω ↦ X ω * Z ω) P := hmX.mul hZ_int.aestronglyMeasurable
  refine ((hφZ_int.add hintX).const_mul t₀⁻¹).mono' hmXZ ?_
  filter_upwards [hZ_nn, hφZ_top, hfinX] with ω hω_nn hω_φ hω_ψ
  have hfy := mul_le_add_divConjugate (hbot (Z ω)) (hbot_ψ (t₀ * |X ω|))
  rw [← EReal.coe_toReal hω_φ (hbot _), ← EReal.coe_toReal hω_ψ (hbot_ψ _),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hfy
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hω_nn]
  have h1' : |X ω| * Z ω = t₀⁻¹ * (Z ω * (t₀ * |X ω|)) := by field_simp [ht₀.ne']
  rw [h1']
  exact mul_le_mul_of_nonneg_left hfy (inv_nonneg.mpr ht₀.le)

/-- General weak duality over `fDivDensityBall P φ δ`. -/
theorem integral_mul_le_fDivRisk_of_mem_fDivDensityBall {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hbot : ∀ z, φ z ≠ ⊥) (h1 : φ 1 = 0) (δ : ℝ)
    {X Z : Ω → ℝ} (hX : MemDivOrlicz P φ X) (hZ : Z ∈ fDivDensityBall P φ δ) :
    ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal) ≤ fDivRisk P φ δ X :=
  integral_mul_le_fDivRisk h1 hbot δ (hX.integrable h1) hZ.1
    (integrable_mul_of_memDivOrlicz_of_mem_fDivDensityBall hbot h1 hX hZ)
    hZ.2.2.1 hZ.2.2.2.1 hZ.2.2.2.2.1 hZ.2.2.2.2.2

/-- Pushforward invariance of `fDivRisk` under any `AEMeasurable` map `π : Ω → Ω'`. -/
theorem fDivRisk_comp_measurable {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω}
    {π : Ω → Ω'} (hπ : AEMeasurable π P) (φ : ℝ → EReal) (δ : ℝ) {c : Ω' → ℝ}
    (hc_meas : AEStronglyMeasurable c (P.map π)) :
    fDivRisk (P.map π) φ δ c = fDivRisk P φ δ (c ∘ π) := by
  by_cases hc : Integrable c (P.map π)
  · have hcπ : Integrable (c ∘ π) P := (integrable_map_measure hc_meas hπ).mp hc
    rw [fDivRisk_def, fDivRisk_def]
    refine iInf_congr fun (t : {t : ℝ // 0 < t}) ↦ iInf_congr fun (μ : ℝ) ↦ ?_
    have hlin : ∫⁻ ω', divConjugateExcess φ (c ω' / t.val - μ) ∂P.map π =
        ∫⁻ ω, divConjugateExcess φ ((c ∘ π) ω / t.val - μ) ∂P :=
      lintegral_map' ((measurable_divConjugateExcess φ).comp_aemeasurable
        ((hc_meas.aemeasurable.div_const t.val).sub_const μ)) hπ
    rw [fDivRiskObj_of_integrable φ δ hc, fDivRiskObj_of_integrable φ δ hcπ,
      integral_map hπ hc_meas, hlin]
    rfl
  · have hcπ : ¬ Integrable (c ∘ π) P := fun h ↦
      hc ((integrable_map_measure hc_meas hπ).mpr h)
    rw [fDivRisk_of_not_integrable φ δ hc, fDivRisk_of_not_integrable φ δ hcπ]

end GeneralDensityBall

end ProbabilityTheory
