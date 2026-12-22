/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.DivergenceStrongDuality

import PaperLib.Data.EReal.Lattice
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density

/-!
# Strong Duality on Divergence Orlicz Spaces and `fDiv` Measure Balls

This module completes the Dommel--Pichler strong duality theory on arbitrary probability spaces
$(\Omega, P)$ across the divergence Orlicz space $L^\psi(P)$ and canonical `InformationTheory.fDiv`
measure balls:

* `ProbabilityTheory.fDivRisk_eq_iSup_density_of_memDivOrlicz`: exact strong duality
  $\rho_{\phi,\delta}(X) = \sup_{Z \in M_{\phi,\delta}(P)} \mathbb{E}_P[X Z]$ for every
  `X ∈ MemDivOrlicz P φ` and every $\delta \ge 0$, assuming
  `(∃ z₁ < 1, φ z₁ ≠ ⊤) ∨ (∀ z > 1, φ z = ⊤)` (handling $\delta = 0$ both for bounded conjugates
  and for unbounded conjugates via truncation and dominated convergence).
* `ProbabilityTheory.integrable_of_fDiv_le_of_memDivOrlicz` and
  `ProbabilityTheory.fDivRisk_eq_iSup_fDiv_le`: Orlicz integrability across an `fDiv` ball and
  canonical measure-ball strong duality
  $\rho_{\widehat{f},\delta}(X) = \sup_{Q : D_f(Q \,\|\, P) \le \delta} \mathbb{E}_Q[X]$.

## Main declarations

* `ProbabilityTheory.fDivRisk_eq_iSup_density_of_memDivOrlicz`
* `ProbabilityTheory.integrable_of_fDiv_le_of_memDivOrlicz`
* `ProbabilityTheory.fDivRisk_eq_iSup_fDiv_le`

## References

* Rui Ding, *f-Betas and Portfolio Optimization with f-Divergence induced Risk Measures*,
  arXiv:2302.00452 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set InformationTheory Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section OrliczAndMeasureDuality

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma trunc_diff_le_abs (n : ℕ) (x : ℝ) :
    |x - max (-(n : ℝ)) (min (n : ℝ) x)| ≤ |x| := by
  rcases le_total x (-(n : ℝ)) with hlo | hlo
  · rw [min_eq_right (hlo.trans (by linarith [Nat.cast_nonneg (α := ℝ) n])),
      max_eq_left hlo, sub_neg_eq_add]
    have hx_nonpos : x ≤ 0 := hlo.trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [abs_of_nonpos hx_nonpos, abs_of_nonpos (by linarith)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · rcases le_total x (n : ℝ) with hmid | hhi
    · rw [min_eq_right hmid, max_eq_right hlo, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left hhi, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) n])]
      have hx_nn : 0 ≤ x := (Nat.cast_nonneg (α := ℝ) n).trans hhi
      rw [abs_of_nonneg hx_nn, abs_of_nonneg (sub_nonneg.mpr hhi)]
      linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma fDivRisk_eq_iSup_density_zero_unbounded {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0)
    (hz₁ : ∃ z₁ < 1, φ z₁ ≠ ⊤) (hz₂ : ∃ z₂ > 1, φ z₂ ≠ ⊤)
    (hconj_fin : ∀ y : ℝ, divConjugate φ y ≠ ⊤)
    {X : Ω → ℝ} (hX : MemDivOrlicz P φ X) :
    fDivRisk P φ 0 X ≤
      ⨆ Z ∈ fDivDensityBall P φ 0, ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal) := by
  set S : EReal := ⨆ Z ∈ fDivDensityBall P φ 0, ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal)
  have hS_ge : ((∫ ω, X ω ∂P : ℝ) : EReal) ≤ S := by
    have h1' := le_iSup₂_of_le
      (f := fun Z (_ : Z ∈ fDivDensityBall P φ 0) ↦ ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal))
      (fun _ : Ω ↦ (1 : ℝ)) (mem_fDivDensityBall_self h1 le_rfl) le_rfl
    simpa only [mul_one] using h1'
  by_cases hS_top : S = ⊤
  · rw [hS_top]; exact le_top
  have hS_bot : S ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe _) hS_ge).ne'
  have hS_coe : S = (S.toReal : EReal) := (EReal.coe_toReal hS_top hS_bot).symm
  obtain ⟨a, ha⟩ := exists_subgrad_one_of_interior hconv hbot h1 hz₁ hz₂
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
  have hconj₀_eq : ∀ y : ℝ, divConjugate φ₀ y = divConjugate φ (y + a) - (a : EReal) := fun y ↦ by
    simpa [φ₀, sub_neg_eq_add, sub_eq_add_neg] using divConjugate_add_linear φ (-a) y
  have hconj₀_0 : divConjugate φ₀ 0 = 0 := by
    refine le_antisymm ?_ ?_
    · rw [divConjugate_le_iff]; intro z; simpa using EReal.sub_le_sub (le_refl 0) (hnn₀ z)
    · simpa using id_le_divConjugate h1₀ 0
  have hbot_ψ : ∀ y, divConjugate φ y ≠ ⊥ := fun y ↦
    divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) y
  have hbot_ψ₀ : ∀ y, divConjugate φ₀ y ≠ ⊥ := fun y ↦
    divConjugate_ne_bot (by simp [h1₀] : φ₀ 1 ≠ ⊤) y
  have hconj₀_fin : ∀ y : ℝ, divConjugate φ₀ y ≠ ⊤ := fun y ↦ by
    rw [hconj₀_eq, sub_eq_add_neg, ← EReal.coe_neg]
    exact EReal.add_ne_top (hconj_fin _) (EReal.coe_ne_top _)
  have hX_int : Integrable X P := hX.integrable h1
  rw [memDivOrlicz_iff] at hX
  rcases hX with ⟨hmX, t₀, ht₀, hfinX, hintX⟩
  set X₀ : Ω → ℝ := hmX.mk X
  have hX₀_meas : Measurable X₀ := hmX.stronglyMeasurable_mk.measurable
  have hX_ae_X₀ : X =ᵐ[P] X₀ := hmX.ae_eq_mk
  have hX₀_int : Integrable X₀ P := hX_int.congr hX_ae_X₀
  set Xn : ℕ → Ω → ℝ := fun n ω ↦ max (-(n : ℝ)) (min (n : ℝ) (X₀ ω))
  set Yn : ℕ → Ω → ℝ := fun n ω ↦ |X₀ ω - Xn n ω|
  have hXn_meas (n : ℕ) : Measurable (Xn n) :=
    measurable_const.max (measurable_const.min hX₀_meas)
  have hYn_meas (n : ℕ) : Measurable (Yn n) :=
    continuous_abs.measurable.comp (hX₀_meas.sub (hXn_meas n))
  have hYn_le_abs (n : ℕ) (ω : Ω) : Yn n ω ≤ |X₀ ω| := trunc_diff_le_abs n (X₀ ω)
  have hYn_int (n : ℕ) : Integrable (Yn n) P :=
    hX₀_int.abs.mono' (hYn_meas n).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hYn_le_abs n ω)
  have hXn_int (n : ℕ) : Integrable (Xn n) P :=
    Integrable.of_bound (hXn_meas n).aestronglyMeasurable n (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩)
  have hYn_tendsto_pt : ∀ ω, ∀ᶠ n in atTop, Yn n ω = 0 := fun ω ↦ by
    filter_upwards [eventually_ge_atTop (Nat.ceil |X₀ ω|)] with n hn
    have hle : |X₀ ω| ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    rcases abs_le.mp hle with ⟨h1', h2'⟩
    dsimp [Yn, Xn]; rw [min_eq_right h2', max_eq_right h1', sub_self, abs_zero]
  set t := 2 / t₀
  have ht : 0 < t := div_pos zero_lt_two ht₀
  set F : ℕ → Ω → ℝ := fun n ω ↦ (divConjugateExcess φ₀ (Yn n ω / t - 0)).toReal
  set boundF : Ω → ℝ := fun ω ↦
    (1 / 2 : ℝ) * (divConjugate φ (t₀ * |X ω|)).toReal +
      (1 / 2 : ℝ) * (divConjugate φ (2 * a)).toReal - a
  have hboundF_int : Integrable boundF P :=
    ((hintX.const_mul (1 / 2)).add (integrable_const _)).sub (integrable_const a)
  have hdom_F (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ divConjugate φ₀ (Yn n ω / t - 0) ∧
      (divConjugate φ₀ (Yn n ω / t - 0)).toReal ≤ boundF ω := by
    filter_upwards [hfinX, hX_ae_X₀] with ω hfin_ω heq_ω
    have harg : Yn n ω / t - 0 = (t₀ / 2) * Yn n ω := by
      rw [sub_zero]; dsimp only [t]; rw [div_div_eq_mul_div, mul_comm]; ring
    have hle_dom : (t₀ / 2) * Yn n ω ≤ (t₀ / 2) * |X ω| := by
      rw [heq_ω]; exact mul_le_mul_of_nonneg_left (hYn_le_abs n ω) (by positivity)
    have hmono := monotone_divConjugate hneg₀ (harg ▸ hle_dom)
    have h0_le : (0 : EReal) ≤ divConjugate φ₀ (Yn n ω / t - 0) :=
      hconj₀_0 ▸ monotone_divConjugate hneg₀ (by rw [harg]; positivity)
    have hcvx_mid : (t₀ / 2) * |X ω| + a = (1 / 2 : ℝ) * (t₀ * |X ω|) + (1 / 2 : ℝ) * (2 * a) := by
      ring
    have hcvx := divConjugate_convex_le (φ := φ) (y₁ := t₀ * |X ω|) (y₂ := 2 * a)
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (hbot_ψ _) (hbot_ψ _)
    rw [← hcvx_mid] at hcvx
    have htop1 : divConjugate φ (t₀ * |X ω|) ≠ ⊤ := hfin_ω
    have htop2 : divConjugate φ (2 * a) ≠ ⊤ := hconj_fin _
    have hle_b := hmono.trans ((hconj₀_eq _).trans_le (EReal.sub_le_sub hcvx (le_refl (a : EReal))))
    rw [← EReal.coe_toReal (hconj₀_fin _) (hbot_ψ₀ _), ← EReal.coe_toReal htop1 (hbot_ψ _),
      ← EReal.coe_toReal htop2 (hbot_ψ _), ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle_b
    exact ⟨h0_le, hle_b⟩
  have hex_le (n : ℕ) (ω : Ω) :
      divConjugateExcess φ₀ (Yn n ω / t - 0) ≤
        ENNReal.ofReal (divConjugate φ₀ (Yn n ω / t - 0)).toReal := by
    rw [divConjugateExcess_def]
    have h1' : divConjugate φ₀ (Yn n ω / t - 0) =
        ((divConjugate φ₀ (Yn n ω / t - 0)).toReal : EReal) :=
      (EReal.coe_toReal (hconj₀_fin _) (hbot_ψ₀ _)).symm
    have h2' : ((0 : ℝ) : EReal) ≤ ((Yn n ω / t - 0 : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (sub_nonneg.mpr (div_nonneg (abs_nonneg _) ht.le))
    have hr : ((divConjugate φ₀ (Yn n ω / t - 0)).toReal : EReal) - ((0 : ℝ) : EReal) =
        ((divConjugate φ₀ (Yn n ω / t - 0)).toReal : EReal) := by
      rw [EReal.coe_zero, sub_zero]
    have hsub := (EReal.sub_le_sub (h1'.le) h2').trans_eq hr
    exact (EReal.toENNReal_le_toENNReal hsub).trans_eq (EReal.real_coe_toENNReal _)
  have hint_Yn_lim : Tendsto (fun n ↦ ∫ ω, Yn n ω ∂P) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P by simp]
    exact tendsto_integral_of_dominated_convergence (fun ω ↦ |X₀ ω|)
      (fun n ↦ (hYn_meas n).aestronglyMeasurable) hX₀_int.abs
      (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hYn_le_abs n ω)
      (ae_of_all _ fun ω ↦
        tendsto_const_nhds.congr' ((hYn_tendsto_pt ω).mono fun _ hn ↦ hn.symm))
  have hint_F_lim : Tendsto (fun n ↦ ∫ ω, F n ω ∂P) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P by simp]
    refine tendsto_integral_of_dominated_convergence boundF
      (fun n ↦ ((measurable_divConjugateExcess φ₀).comp_aemeasurable
        (((hYn_meas n).aemeasurable.div_const t).sub_const 0)).ennreal_toReal.aestronglyMeasurable)
      hboundF_int (fun n ↦ ?_) ?_
    · filter_upwards [hdom_F n] with ω ⟨hnn_ω, hle_ω⟩
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      have htoReal_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hex_le n ω)
      rw [ENNReal.toReal_ofReal (EReal.toReal_nonneg hnn_ω)] at htoReal_le
      exact htoReal_le.trans hle_ω
    · refine ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [hYn_tendsto_pt ω] with n hn
      simp [F, hn, divConjugateExcess_def, hconj₀_0]
  have hrisk_Yn_le (n : ℕ) :
      fDivRisk P φ₀ 0 (Yn n) ≤ ((∫ ω, Yn n ω ∂P + t * ∫ ω, F n ω ∂P : ℝ) : EReal) := by
    have hobj := fDivRisk_le_obj P φ₀ 0 (Yn n) ht 0
    rw [fDivRiskObj_of_integrable φ₀ 0 (hYn_int n), mul_zero, add_zero] at hobj
    have hfin_ex : ∀ᵐ ω ∂P, divConjugateExcess φ₀ (Yn n ω / t - 0) ≠ ⊤ := by
      filter_upwards with ω
      exact ((hex_le n ω).trans_lt ENNReal.ofReal_lt_top).ne
    have hlint_eq : ∫⁻ ω, divConjugateExcess φ₀ (Yn n ω / t - 0) ∂P =
        ENNReal.ofReal (∫ ω, F n ω ∂P) := by
      have hF_int : Integrable (F n) P := by
        refine hboundF_int.mono'
          (((measurable_divConjugateExcess φ₀).comp_aemeasurable
            (((hYn_meas n).aemeasurable.div_const t).sub_const
              0)).ennreal_toReal.aestronglyMeasurable)
          ?_
        filter_upwards [hdom_F n] with ω ⟨hnn_ω, hle_ω⟩
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        have htoReal_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hex_le n ω)
        rw [ENNReal.toReal_ofReal (EReal.toReal_nonneg hnn_ω)] at htoReal_le
        exact htoReal_le.trans hle_ω
      have heq_ae : (fun ω ↦ divConjugateExcess φ₀ (Yn n ω / t - 0)) =ᵐ[P]
          fun ω ↦ ENNReal.ofReal (F n ω) :=
        hfin_ex.mono fun ω hω ↦ (ENNReal.ofReal_toReal hω).symm
      rw [lintegral_congr_ae heq_ae]
      exact (ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ fun _ ↦
        ENNReal.toReal_nonneg)).symm
    rw [hlint_eq, ← ENNReal.ofReal_mul ht.le, EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg ht.le (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)),
      ← EReal.coe_add] at hobj
    exact hobj
  have hXn_le_S (n : ℕ) :
      fDivRisk P φ₀ 0 (Xn n) ≤ (S.toReal : EReal) + fDivRisk P φ₀ 0 (Yn n) := by
    have hbdd := fDivRisk_eq_iSup_density_of_bdd (P := P) hconv₀ hlsc₀ hbot₀ hneg₀ h1₀ le_rfl
      (hXn_meas n).aestronglyMeasurable (M := (n : ℝ)) (ae_of_all _ fun ω ↦ by
        rw [abs_le]
        exact ⟨le_max_left _ _,
          max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩)
    rw [hbdd]
    refine iSup₂_le fun Z hZ₀ ↦ ?_
    have hZ : Z ∈ fDivDensityBall P φ 0 := by
      rwa [show fDivDensityBall P φ₀ 0 = fDivDensityBall P φ 0 from
        fDivDensityBall_add_linear P φ hbot (-a) 0] at hZ₀
    rw [mem_fDivDensityBall_iff] at hZ hZ₀
    have hXZ_int : Integrable (fun ω ↦ X ω * Z ω) P :=
      integrable_mul_of_memDivOrlicz_of_mem_fDivDensityBall hbot h1
        ((memDivOrlicz_iff).mpr ⟨hmX, t₀, ht₀, hfinX, hintX⟩)
        ((mem_fDivDensityBall_iff).mpr hZ)
    have hX₀Z_int : Integrable (fun ω ↦ X₀ ω * Z ω) P :=
      hXZ_int.congr (hX_ae_X₀.mono fun ω hω ↦ by dsimp only; rw [hω])
    have hZ_nn : ∀ᵐ ω ∂P, 0 ≤ Z ω := hZ.2.1
    have hYnZ_int : Integrable (fun ω ↦ Yn n ω * Z ω) P := by
      refine hX₀Z_int.abs.mono' ((hYn_meas n).aestronglyMeasurable.mul hZ.1.aestronglyMeasurable)
        ?_
      filter_upwards [hZ_nn] with ω hω
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_nonneg hω]
      exact mul_le_mul_of_nonneg_right (hYn_le_abs n ω) hω
    have hXnZ_int : Integrable (fun ω ↦ Xn n ω * Z ω) P := by
      refine (hZ.1.const_mul (n : ℝ)).mono'
        ((hXn_meas n).aestronglyMeasurable.mul hZ.1.aestronglyMeasurable) ?_
      filter_upwards [hZ_nn] with ω hω
      have hXn_le : |Xn n ω| ≤ (n : ℝ) := abs_le.mpr
        ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hω, mul_comm (n : ℝ)]
      exact (mul_le_mul_of_nonneg_right hXn_le hω).trans_eq (mul_comm _ _)
    have hdiffZ_int : Integrable (fun ω ↦ (Xn n ω - X₀ ω) * Z ω) P :=
      (hXnZ_int.sub hX₀Z_int).congr (ae_of_all _ fun ω ↦ by simp [sub_mul])
    have hsplit : ∫ ω, Xn n ω * Z ω ∂P =
        ∫ ω, X₀ ω * Z ω ∂P + ∫ ω, (Xn n ω - X₀ ω) * Z ω ∂P := by
      rw [← integral_add hX₀Z_int hdiffZ_int]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      ring
    have hle_diff : ∫ ω, (Xn n ω - X₀ ω) * Z ω ∂P ≤ ∫ ω, Yn n ω * Z ω ∂P := by
      refine integral_mono_ae hdiffZ_int hYnZ_int ?_
      filter_upwards [hZ_nn] with ω hω
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (abs_sub_comm _ _)) hω
    have hS_bd : ((∫ ω, X₀ ω * Z ω ∂P : ℝ) : EReal) ≤ (S.toReal : EReal) := by
      have heq : ∫ ω, X₀ ω * Z ω ∂P = ∫ ω, X ω * Z ω ∂P :=
        integral_congr_ae (hX_ae_X₀.mono fun ω hω ↦ by dsimp only; rw [hω.symm])
      rw [heq, ← hS_coe]
      exact le_iSup₂_of_le
        (f := fun Z (_ : Z ∈ fDivDensityBall P φ 0) ↦ ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal))
        Z ((mem_fDivDensityBall_iff).mpr hZ) le_rfl
    have hYn_bd : ((∫ ω, Yn n ω * Z ω ∂P : ℝ) : EReal) ≤ fDivRisk P φ₀ 0 (Yn n) :=
      integral_mul_le_fDivRisk h1₀ hbot₀ 0 (hYn_int n) hZ₀.1 hYnZ_int hZ₀.2.2.1
        hZ₀.2.2.2.1 hZ₀.2.2.2.2.1 hZ₀.2.2.2.2.2
    rw [EReal.coe_le_coe_iff] at hS_bd
    have hadd := add_le_add (le_refl (S.toReal : EReal)) hYn_bd
    have hle_real : ((∫ ω, Xn n ω * Z ω ∂P : ℝ) : EReal) ≤
        ((S.toReal + ∫ ω, Yn n ω * Z ω ∂P : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (by linarith)
    exact hle_real.trans (by rwa [EReal.coe_add])
  have hX_le_n (n : ℕ) :
      fDivRisk P φ 0 X ≤ ((S.toReal + 2 * (∫ ω, Yn n ω ∂P + t * ∫ ω, F n ω ∂P) : ℝ) : EReal) := by
    rw [← fDivRisk_add_linear_eq P φ (-a) 0 X, fDivRisk_congr_ae φ₀ 0 hX_ae_X₀]
    have hsum : fDivRisk P φ₀ 0 X₀ ≤ fDivRisk P φ₀ 0 (Xn n) + fDivRisk P φ₀ 0 (X₀ - Xn n) := by
      have heq : X₀ = Xn n + (X₀ - Xn n) := by ext ω; simp
      conv_lhs => rw [heq]
      exact fDivRisk_add_le h1₀ le_rfl (hXn_int n) (hX₀_int.sub (hXn_int n))
    have hdiff_le : fDivRisk P φ₀ 0 (X₀ - Xn n) ≤ fDivRisk P φ₀ 0 (Yn n) :=
      fDivRisk_mono hneg₀ h1₀ 0 (hX₀_int.sub (hXn_int n)) (hYn_int n) fun ω ↦ le_abs_self _
    have hcomb := hsum.trans (add_le_add (hXn_le_S n) hdiff_le)
    have htot := hcomb.trans (add_le_add (add_le_add (le_refl (S.toReal : EReal)) (hrisk_Yn_le n))
      (hrisk_Yn_le n))
    refine htot.trans_eq ?_
    rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  have hlim_rhs : Tendsto (fun n ↦ S.toReal + 2 * (∫ ω, Yn n ω ∂P + t * ∫ ω, F n ω ∂P))
      atTop (𝓝 S.toReal) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (hint_Yn_lim.add
      (tendsto_const_nhds.mul hint_F_lim)))
  rw [hS_coe]
  induction hrx : fDivRisk P φ 0 X with
  | bot => exact absurd hrx (fDivRisk_ne_bot P φ le_rfl X)
  | top =>
    have h0' := hX_le_n 0
    rw [hrx] at h0'
    exact absurd (top_le_iff.mp h0') (EReal.coe_ne_top _)
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    exact ge_of_tendsto hlim_rhs (Eventually.of_forall fun n ↦ by
      have hn' := hX_le_n n
      rwa [hrx, EReal.coe_le_coe_iff] at hn')

/-- **General-space strong duality on divergence Orlicz spaces $L^\psi(P)$**: for every
`X ∈ MemDivOrlicz P φ` and every `0 ≤ δ`, assuming `(∃ z₁ < 1, φ z₁ ≠ ⊤) ∨ (∀ z > 1, φ z = ⊤)`,
`fDivRisk P φ δ X = ⨆ Z ∈ fDivDensityBall P φ δ, ∫ ω, X ω * Z ω ∂P`. -/
theorem fDivRisk_eq_iSup_density_of_memDivOrlicz {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0)
    (hor : (∃ z₁ < 1, φ z₁ ≠ ⊤) ∨ (∀ z > 1, φ z = ⊤))
    {δ : ℝ} (hδ : 0 ≤ δ) {X : Ω → ℝ} (hX : MemDivOrlicz P φ X) :
    fDivRisk P φ δ X =
      ⨆ Z ∈ fDivDensityBall P φ δ, ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun Z hZ ↦
    integral_mul_le_fDivRisk_of_mem_fDivDensityBall hbot h1 δ hX hZ)
  by_cases hgt : ∀ z > 1, φ z = ⊤
  · rw [fDivRisk_eq_integral_of_forall_gt_one_eq_top hconv hlsc hbot hneg h1 hgt hδ
      (hX.integrable h1)]
    have h1' := le_iSup₂_of_le
      (f := fun Z (_ : Z ∈ fDivDensityBall P φ δ) ↦ ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal))
      (fun _ : Ω ↦ (1 : ℝ)) (mem_fDivDensityBall_self h1 hδ) le_rfl
    simpa only [mul_one] using h1'
  · push Not at hgt
    have hz₁ : ∃ z₁ < 1, φ z₁ ≠ ⊤ := hor.elim id fun h ↦ by
      rcases hgt with ⟨z, hz, hne⟩; exact absurd (h z hz) hne
    rcases hδ.eq_or_lt with rfl | hδ_pos
    · by_cases hconj_top : ∃ Y₀ : ℝ, divConjugate φ Y₀ = ⊤
      · rcases hconj_top with ⟨Y₀, hY₀⟩
        have hX' := hX
        rw [memDivOrlicz_iff] at hX'
        rcases hX' with ⟨hmX, t₀, ht₀, hfinX, _⟩
        have hX_bdd : ∀ᵐ ω ∂P, |X ω| ≤ max (Y₀ / t₀) 0 := by
          refine hfinX.mono fun ω hω ↦ ?_
          have hlt : t₀ * |X ω| < Y₀ := by
            by_contra! hge
            exact hω (top_le_iff.mp (hY₀ ▸ monotone_divConjugate hneg hge))
          exact le_max_of_le_left ((le_div_iff₀ ht₀).mpr (by linarith))
        exact (fDivRisk_eq_iSup_density_of_bdd hconv hlsc hbot hneg h1 le_rfl hmX hX_bdd).le
      · push Not at hconj_top
        exact fDivRisk_eq_iSup_density_zero_unbounded hconv hlsc hbot hneg h1 hz₁ hgt
          hconj_top hX
    · set f : Lp ℝ 1 P := (memLp_one_iff_integrable.mpr (hX.integrable h1)).toLp X
      have hf_ae : (f : Ω → ℝ) =ᵐ[P] X := MemLp.coeFn_toLp _
      rw [← fDivRisk_congr_ae φ δ hf_ae,
        fDivRisk_eq_iSup_density_of_pos_delta hconv hlsc hbot hneg h1 hz₁ hgt hδ_pos f]
      refine iSup₂_le fun Z ⟨hZ, _⟩ ↦ ?_
      have heq : ∫ ω, (f : Ω → ℝ) ω * Z ω ∂P = ∫ ω, X ω * Z ω ∂P :=
        integral_congr_ae (hf_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
      rw [heq]
      exact le_iSup₂_of_le
        (f := fun Z (_ : Z ∈ fDivDensityBall P φ δ) ↦ ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal))
        Z hZ le_rfl

private lemma rnDeriv_toReal_mem_fDivDensityBall {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hfDiv : InformationTheory.fDiv f Q P ≤ ENNReal.ofReal δ) :
    (fun ω ↦ (Q.rnDeriv P ω).toReal) ∈ fDivDensityBall P (fDivExtension f) δ := by
  have hQP : Q ≪ P := by
    by_contra hnot
    rw [InformationTheory.fDiv_of_not_ac f hnot] at hfDiv
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hfDiv)
  set a := InformationTheory.fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
  let φ₀ : ℝ → EReal := fun z ↦ fDivExtension f z + (((-a) * (z - 1) : ℝ) : EReal)
  have hφ₀_eq (z : ℝ) : φ₀ z = fDivExtension f z - ((a * (z - 1) : ℝ) : EReal) := by
    simp only [φ₀, sub_eq_add_neg, ← EReal.coe_neg]; congr 2; ring
  have hφ₀_nn {r : ℝ} (hr : 0 ≤ r) : 0 ≤ φ₀ r := by
    rw [hφ₀_eq, EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _))]
    rcases hr.eq_or_lt with rfl | hr_pos
    · rw [fDivExtension_zero]; simpa using neg_coe_le_fDivAtZero hf ha
    · rw [fDivExtension_of_pos f hr_pos, EReal.coe_le_coe_iff]; exact ha r hr_pos
  have hφ₀_enn {r : ℝ} (hr : 0 ≤ r) : (φ₀ r).toENNReal = fDivShifted f a r := by
    rw [hφ₀_eq, fDivShifted_eq_toENNReal_fDivExtension_sub hf hf1 ha hr]
  set Z : Ω → ℝ := fun ω ↦ (Q.rnDeriv P ω).toReal
  have hZ_int : Integrable Z P := Measure.integrable_toReal_rnDeriv
  have hZ_one : ∫ ω, Z ω ∂P = 1 := by
    simpa only [Z, smul_eq_mul, mul_one, integral_const, probReal_univ] using
      integral_rnDeriv_smul hQP (f := fun _ : Ω ↦ (1 : ℝ))
  have hfDiv_eq : InformationTheory.fDiv f Q P = ∫⁻ ω, (φ₀ (Z ω)).toENNReal ∂P := by
    rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hf hf1 ha hQP]
    exact lintegral_congr fun ω ↦ (hφ₀_enn ENNReal.toReal_nonneg).symm
  have hl_ne_top : ∫⁻ ω, (φ₀ (Z ω)).toENNReal ∂P ≠ ⊤ :=
    (hfDiv_eq ▸ hfDiv).trans_lt ENNReal.ofReal_lt_top |>.ne
  have hmeas_φZ : AEMeasurable (fun ω ↦ (φ₀ (Z ω)).toENNReal) P := by
    rw [show (fun ω ↦ (φ₀ (Z ω)).toENNReal) = fun ω ↦ fDivShifted f a (Z ω) from
      funext fun _ ↦ hφ₀_enn ENNReal.toReal_nonneg]
    exact (measurable_fDivShifted hf a).comp_aemeasurable hZ_int.aemeasurable
  have hφZ_top : ∀ᵐ ω ∂P, φ₀ (Z ω) ≠ ⊤ := by
    filter_upwards [ae_lt_top' hmeas_φZ hl_ne_top] with ω hω htop
    rw [htop, EReal.toENNReal_top] at hω; exact lt_irrefl _ hω
  have hφZ_int : Integrable (fun ω ↦ (φ₀ (Z ω)).toReal) P := by
    rw [show (fun ω ↦ (φ₀ (Z ω)).toReal) = fun ω ↦ ((φ₀ (Z ω)).toENNReal).toReal from
      funext fun _ ↦ (EReal.toReal_toENNReal (hφ₀_nn ENNReal.toReal_nonneg)).symm]
    exact integrable_toReal_of_lintegral_ne_top hmeas_φZ hl_ne_top
  have hφZ_le : ∫ ω, (φ₀ (Z ω)).toReal ∂P ≤ δ := by
    have heq_ae : (fun ω ↦ ENNReal.ofReal (φ₀ (Z ω)).toReal) =ᵐ[P]
        fun ω ↦ (φ₀ (Z ω)).toENNReal :=
      hφZ_top.mono fun _ htop ↦ (EReal.toENNReal_of_ne_top htop).symm
    have hof : ENNReal.ofReal (∫ ω, (φ₀ (Z ω)).toReal ∂P) = ∫⁻ ω, (φ₀ (Z ω)).toENNReal ∂P :=
      (ofReal_integral_eq_lintegral_ofReal hφZ_int
        (ae_of_all _ fun _ ↦ EReal.toReal_nonneg (hφ₀_nn ENNReal.toReal_nonneg))).trans
          (lintegral_congr_ae heq_ae)
    rw [← hfDiv_eq] at hof
    rw [← ENNReal.ofReal_le_ofReal_iff hδ, hof]; exact hfDiv
  rw [← fDivDensityBall_add_linear P (fDivExtension f) (fDivExtension_ne_bot hf) (-a) δ,
    mem_fDivDensityBall_iff]
  exact ⟨hZ_int, ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg, hZ_one, hφZ_top, hφZ_int, hφZ_le⟩

/-- **Orlicz integrability across an `fDiv` ambiguity ball**: if
`X ∈ MemDivOrlicz P (fDivExtension f)` and `InformationTheory.fDiv f Q P ≤ ENNReal.ofReal δ`,
then `X` is `Q`-integrable. -/
theorem integrable_of_fDiv_le_of_memDivOrlicz {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hfDiv : InformationTheory.fDiv f Q P ≤ ENNReal.ofReal δ)
    {X : Ω → ℝ} (hX : MemDivOrlicz P (fDivExtension f) X) : Integrable X Q := by
  have hQP : Q ≪ P := by
    by_contra hnot
    rw [InformationTheory.fDiv_of_not_ac f hnot] at hfDiv
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hfDiv)
  have hZ_mem := rnDeriv_toReal_mem_fDivDensityBall hf hf1 hδ hfDiv
  have hXZ_int := integrable_mul_of_memDivOrlicz_of_mem_fDivDensityBall
    (fDivExtension_ne_bot hf) (fDivExtension_one hf1) hX hZ_mem
  exact (integrable_rnDeriv_smul_iff hQP).mp
    (by simpa only [smul_eq_mul, mul_comm] using hXZ_int)

/-- **Measure-ball strong duality over `InformationTheory.fDiv`**: for any convex
`f : (0, ∞) → ℝ` with `f 1 = 0`, any `δ ≥ 0`, and any `X ∈ MemDivOrlicz P (fDivExtension f)`,
`fDivRisk P (fDivExtension f) δ X = ⨆ (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
(_ : InformationTheory.fDiv f Q P ≤ ENNReal.ofReal δ), ∫ ω, X ω ∂Q`. -/
theorem fDivRisk_eq_iSup_fDiv_le {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) {X : Ω → ℝ} (hX : MemDivOrlicz P (fDivExtension f) X) :
    fDivRisk P (fDivExtension f) δ X =
      ⨆ (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
        (_ : InformationTheory.fDiv f Q P ≤ ENNReal.ofReal δ),
        ((∫ ω, X ω ∂Q : ℝ) : EReal) := by
  refine le_antisymm ?_ (iSup_le fun Q ↦ iSup_le fun hQ ↦ iSup_le fun hfDiv ↦ ?_)
  · have hconv := convex_epigraph_fDivExtension hf
    have hlsc := lowerSemicontinuous_fDivExtension hf
    have hbot := fDivExtension_ne_bot hf
    have hneg : ∀ z < 0, fDivExtension f z = ⊤ := fun z hz ↦ fDivExtension_of_neg f hz
    have h1 := fDivExtension_one hf1
    have hor : (∃ z₁ < 1, fDivExtension f z₁ ≠ ⊤) ∨ (∀ z > 1, fDivExtension f z = ⊤) :=
      Or.inl ⟨1 / 2, by norm_num, by
        rw [fDivExtension_of_pos f (by norm_num)]; exact EReal.coe_ne_top _⟩
    rw [fDivRisk_eq_iSup_density_of_memDivOrlicz hconv hlsc hbot hneg h1 hor hδ hX]
    refine iSup₂_le fun Z hZ ↦ ?_
    rw [mem_fDivDensityBall_iff] at hZ
    rcases hZ with ⟨hZ_int, hZ_nn, hZ_one, hφZ_top, hφZ_int, hφZ_le⟩
    set Z₀ : Ω → ℝ := hZ_int.aestronglyMeasurable.mk Z
    have hZ₀_meas : Measurable Z₀ := hZ_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hZ_eq : Z =ᵐ[P] Z₀ := hZ_int.aestronglyMeasurable.ae_eq_mk
    have hZ₀_nn : 0 ≤ᵐ[P] Z₀ := by
      filter_upwards [hZ_nn, hZ_eq] with ω hnn heq
      rwa [← heq]
    let Q : Measure Ω := P.withDensity (fun ω ↦ ENNReal.ofReal (Z₀ ω))
    have hQ_prob : IsProbabilityMeasure Q := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hZ_int.congr hZ_eq) hZ₀_nn,
        ← integral_congr_ae hZ_eq, hZ_one, ENNReal.ofReal_one]
    have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
    have hQ_rn : Q.rnDeriv P =ᵐ[P] fun ω ↦ ENNReal.ofReal (Z₀ ω) :=
      Measure.rnDeriv_withDensity P hZ₀_meas.ennreal_ofReal
    have hfDiv_Q : InformationTheory.fDiv f Q P ≤ ENNReal.ofReal δ := by
      set a := InformationTheory.fDivSubgrad f
      have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦
        InformationTheory.fDivSubgrad_spec hf hf1 ht
      rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hf hf1 ha hQP]
      have hcongr_shift : (fun ω ↦ fDivShifted f a (Q.rnDeriv P ω).toReal) =ᵐ[P]
          fun ω ↦ (fDivExtension f (Z ω) - ((a * (Z ω - 1) : ℝ) : EReal)).toENNReal := by
        filter_upwards [hQ_rn, hZ_eq, hZ₀_nn, hZ_nn] with ω hrn heq hnn₀ hnn
        rw [hrn, ENNReal.toReal_ofReal hnn₀, ← heq,
          fDivShifted_eq_toENNReal_fDivExtension_sub hf hf1 ha hnn]
      rw [lintegral_congr_ae hcongr_shift]
      have hsub_ae : (fun ω ↦
          (fDivExtension f (Z ω) - ((a * (Z ω - 1) : ℝ) : EReal)).toENNReal) =ᵐ[P]
          fun ω ↦ ENNReal.ofReal ((fDivExtension f (Z ω)).toReal - a * (Z ω - 1)) := by
        filter_upwards [hφZ_top] with ω hω
        have h1' : fDivExtension f (Z ω) = ((fDivExtension f (Z ω)).toReal : EReal) :=
          (EReal.coe_toReal hω (hbot _)).symm
        conv_lhs => rw [h1', ← EReal.coe_sub, EReal.real_coe_toENNReal]
      rw [lintegral_congr_ae hsub_ae]
      have ha_int : Integrable (fun ω ↦ a * (Z ω - 1)) P :=
        (hZ_int.sub (integrable_const 1)).const_mul a
      have ha_eq : ∫ ω, a * (Z ω - 1) ∂P = 0 := by
        rw [integral_const_mul, integral_sub hZ_int (integrable_const 1), hZ_one, integral_const,
          probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
      have hsub_int : Integrable (fun ω ↦ (fDivExtension f (Z ω)).toReal - a * (Z ω - 1)) P :=
        hφZ_int.sub ha_int
      have hsub_nn : 0 ≤ᵐ[P] fun ω ↦ (fDivExtension f (Z ω)).toReal - a * (Z ω - 1) := by
        filter_upwards [hZ_nn, hφZ_top] with ω hnn hω
        have hle : a * (Z ω - 1) ≤ (fDivExtension f (Z ω)).toReal := by
          have h1' : ((a * (Z ω - 1) : ℝ) : EReal) ≤ fDivExtension f (Z ω) := by
            rcases hnn.eq_or_lt with h0 | hpos
            · rw [← h0, fDivExtension_zero]; simpa using neg_coe_le_fDivAtZero hf ha
            · rw [fDivExtension_of_pos f hpos, EReal.coe_le_coe_iff]; exact ha (Z ω) hpos
          rwa [← EReal.coe_toReal hω (hbot _), EReal.coe_le_coe_iff] at h1'
        change 0 ≤ (fDivExtension f (Z ω)).toReal - a * (Z ω - 1)
        linarith
      rw [← ofReal_integral_eq_lintegral_ofReal hsub_int hsub_nn,
        integral_sub hφZ_int ha_int, ha_eq, sub_zero]
      exact ENNReal.ofReal_le_ofReal hφZ_le
    have hXZ_eq : ∫ ω, X ω * Z ω ∂P = ∫ ω, X ω ∂Q := by
      have h1' :=
        TauCeti.MeasureTheory.integral_withDensity_ofReal hZ₀_meas.aemeasurable hZ₀_nn X
      simp only [smul_eq_mul] at h1'
      rw [h1']
      exact integral_congr_ae (hZ_eq.mono fun ω hω ↦ by dsimp only; rw [hω, mul_comm])
    rw [hXZ_eq]
    exact le_iSup_of_le Q (le_iSup_of_le hQ_prob (le_iSup_of_le hfDiv_Q le_rfl))
  · have := hQ
    exact integral_le_fDivRisk_of_fDiv_le hf hf1 hδ hfDiv (hX.integrable (fDivExtension_one hf1))
      (integrable_of_fDiv_le_of_memDivOrlicz hf hf1 hδ hfDiv hX)

end OrliczAndMeasureDuality

end ProbabilityTheory
