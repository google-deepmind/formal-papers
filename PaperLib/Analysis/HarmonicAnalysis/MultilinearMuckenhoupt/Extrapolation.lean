module

public import PaperLib.Analysis.HarmonicAnalysis.MultilinearMuckenhoupt.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
public import PaperLib.Analysis.HarmonicAnalysis.RubioDeFrancia

import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Multilinear One-Variable-at-a-Time Upward Extrapolation

One-variable-at-a-time upward extrapolation for multilinear Muckenhoupt weights
$A_{\vec{p}, \vec{q}}(\mu)$ on doubling metric measure spaces and `(ℝ, volume)`.

## Main declarations

* `MeasureTheory.multilinearStepConst`, `MeasureTheory.multilinearStepConst_mono`,
  `MeasureTheory.multilinearStepBound`, `MeasureTheory.multilinearStepBound_mono`: explicit
  monotone characteristic and norm bounds for a single-coordinate upward step.
* `MeasureTheory.multilinear_extrapolation_step`: single-coordinate upward extrapolation step.
* `MeasureTheory.multilinear_extrapolation_of_le`: full multi-coordinate upward extrapolation.
* `MeasureTheory.multilinear_extrapolation_of_le_real`: specialization to `(ℝ, volume)`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Quantitative Step Bounds and Monotonicity -/

section StepBounds

variable {m : ℕ}

private lemma muckenhouptMaximalBound_mono_both {D₁ D₂ : ℝ≥0} (hD : D₁ ≤ D₂) {p : ℝ}
    {κ₁ κ₂ : ℝ≥0} (hκ : κ₁ ≤ κ₂) :
    muckenhouptMaximalBound D₁ p κ₁ ≤ muckenhouptMaximalBound D₂ p κ₂ := by
  rw [muckenhouptMaximalBound_def, muckenhouptMaximalBound_def]; split_ifs with hp
  · have := zero_lt_one.trans hp; have := sub_pos.mpr hp; dsimp only; gcongr
  · exact le_rfl

/-- Explicit characteristic bound controlling $[w']_{A_{\vec{p}', \vec{q}}(\mu)}$ in terms of
$[w]_{A_{\vec{p}, \vec{q}}(\mu)} \le \kappa$ for a single-coordinate upward step in `i₀`. -/
noncomputable def multilinearStepConst (D : ℝ≥0) (p p' q : Fin m → ℝ) (rMax : ℝ)
    (i₀ : Fin m) (κ : ℝ≥0) : ℝ≥0 :=
  let θ := multilinearTheta q rMax; let α₀ := multilinearAlphaZero p q rMax
  let α₀' := multilinearAlphaZero p' q rMax; let S := α₀ + multilinearAlphaCoord p q rMax i₀
  let K_u : ℝ≥0 := max κ 1 ^ max (θ / α₀) 0
  let B : ℝ≥0 := muckenhouptMaximalBound
    (max κ 1 ^ max (θ / S) 0 * max D 1 ^ max (3 / S) 0) (S / α₀) K_u + 1
  ((2 * B) ^ max (S / α₀' - S / α₀) 0 * K_u) ^ max (α₀' / θ) 0 * max κ 1

/-- Definitional unfolding of `MeasureTheory.multilinearStepConst`. -/
theorem multilinearStepConst_def (D : ℝ≥0) (p p' q : Fin m → ℝ) (rMax : ℝ)
    (i₀ : Fin m) (κ : ℝ≥0) :
    multilinearStepConst D p p' q rMax i₀ κ =
      let θ := multilinearTheta q rMax; let α₀ := multilinearAlphaZero p q rMax
      let α₀' := multilinearAlphaZero p' q rMax; let S := α₀ + multilinearAlphaCoord p q rMax i₀
      let K_u : ℝ≥0 := max κ 1 ^ max (θ / α₀) 0
      let B : ℝ≥0 := muckenhouptMaximalBound
        (max κ 1 ^ max (θ / S) 0 * max D 1 ^ max (3 / S) 0) (S / α₀) K_u + 1
      ((2 * B) ^ max (S / α₀' - S / α₀) 0 * K_u) ^ max (α₀' / θ) 0 * max κ 1 := rfl

/-- Monotonicity of `multilinearStepConst D p p' q rMax i₀` in `κ : ℝ≥0`. -/
theorem multilinearStepConst_mono (D : ℝ≥0) (p p' q : Fin m → ℝ) (rMax : ℝ) (i₀ : Fin m) :
    Monotone (multilinearStepConst D p p' q rMax i₀) := fun κ₁ κ₂ hκ ↦ by
  rw [multilinearStepConst_def, multilinearStepConst_def]; dsimp only
  let S := multilinearAlphaZero p q rMax + multilinearAlphaCoord p q rMax i₀
  have hm : max κ₁ 1 ≤ max κ₂ 1 := max_le_max_right 1 hκ
  have hKu := NNReal.rpow_le_rpow hm
    (le_max_right (multilinearTheta q rMax / multilinearAlphaZero p q rMax) 0)
  have hB := add_le_add_left (muckenhouptMaximalBound_mono_both
    (p := S / multilinearAlphaZero p q rMax)
    (mul_le_mul_left (NNReal.rpow_le_rpow hm (le_max_right (multilinearTheta q rMax / S) 0))
      (max D 1 ^ max (3 / S) 0)) hKu) 1
  exact mul_le_mul (NNReal.rpow_le_rpow (mul_le_mul
    (NNReal.rpow_le_rpow (mul_le_mul_right hB 2) (le_max_right _ _)) hKu zero_le zero_le)
    (le_max_right _ _)) hm zero_le zero_le

/-- Explicit norm bound for a single-coordinate upward extrapolation step. -/
noncomputable def multilinearStepBound (D : ℝ≥0) (p p' q : Fin m → ℝ) (rMax : ℝ)
    (i₀ : Fin m) (Φ : ℝ≥0 → ℝ≥0) (κ : ℝ≥0) : ℝ≥0 :=
  let s := (multilinearAlphaZero p q rMax + multilinearAlphaCoord p q rMax i₀) /
    multilinearAlphaZero p q rMax
  (4 : ℝ≥0) ^ max (s * ((multilinearHarmonicExp p)⁻¹ - (multilinearHarmonicExp p')⁻¹)) 0 *
    Φ (multilinearStepConst D p p' q rMax i₀ κ)

/-- Definitional unfolding of `MeasureTheory.multilinearStepBound`. -/
theorem multilinearStepBound_def (D : ℝ≥0) (p p' q : Fin m → ℝ) (rMax : ℝ)
    (i₀ : Fin m) (Φ : ℝ≥0 → ℝ≥0) (κ : ℝ≥0) :
    multilinearStepBound D p p' q rMax i₀ Φ κ =
      let s := (multilinearAlphaZero p q rMax + multilinearAlphaCoord p q rMax i₀) /
        multilinearAlphaZero p q rMax
      (4 : ℝ≥0) ^ max (s * ((multilinearHarmonicExp p)⁻¹ - (multilinearHarmonicExp p')⁻¹)) 0 *
        Φ (multilinearStepConst D p p' q rMax i₀ κ) := rfl

/-- Monotonicity of `multilinearStepBound D p p' q rMax i₀ Φ` whenever `Φ` is monotone. -/
theorem multilinearStepBound_mono (D : ℝ≥0) (p p' q : Fin m → ℝ) (rMax : ℝ)
    (i₀ : Fin m) {Φ : ℝ≥0 → ℝ≥0} (hΦ : Monotone Φ) :
    Monotone (multilinearStepBound D p p' q rMax i₀ Φ) := fun _ _ hκ ↦
  mul_le_mul_right (hΦ (multilinearStepConst_mono D p p' q rMax i₀ hκ)) _

end StepBounds

/-! ### 2. Measure, Power, and $A_1$-Perturbation Helpers -/

section GeneralHelpers

private lemma rpow_pos_lt_top_e {a : ℝ≥0∞} (ha0 : 0 < a) (ht : a < ∞) (r : ℝ) :
    0 < a ^ r ∧ a ^ r < ∞ :=
  ⟨ENNReal.rpow_pos ha0 ht.ne, by
    rcases le_or_gt 0 r with hr | hr
    · exact ENNReal.rpow_lt_top_of_nonneg hr ht.ne
    · rw [← neg_neg r, ENNReal.rpow_neg]
      exact ENNReal.inv_lt_top.mpr (ENNReal.rpow_pos ha0 ht.ne)⟩

private lemma toNNReal_le_of_le_coe {a : ℝ≥0∞} {c : ℝ≥0} (ha : a ≠ ∞) (h : a ≤ c) :
    a.toNNReal ≤ c :=
  ((ENNReal.toNNReal_le_toNNReal ha ENNReal.coe_ne_top).mpr h).trans_eq (ENNReal.toNNReal_coe _)

private lemma finset_prod_pos_lt_top_e {ι : Type*} (s : Finset ι) {f : ι → ℝ≥0∞}
    (hf : ∀ i ∈ s, 0 < f i ∧ f i < ∞) : 0 < (∏ i ∈ s, f i) ∧ (∏ i ∈ s, f i) < ∞ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha]
    exact ⟨ENNReal.mul_pos h1.1.ne' h2.1.ne', ENNReal.mul_lt_top h1.2 h2.2⟩

private lemma finset_prod_rpow_nonneg_e {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {r : ℝ} (hr : 0 ≤ r) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hr, ih, Finset.prod_insert ha]

private lemma finset_prod_rpow_pos_e {ι : Type*} (s : Finset ι) {f : ι → ℝ≥0∞}
    (hf : ∀ i ∈ s, 0 < f i ∧ f i < ∞) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | insert a t ha ih =>
    have ht := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, ENNReal.mul_rpow_of_ne_zero (hf a (Finset.mem_insert_self a t)).1.ne'
      (finset_prod_pos_lt_top_e t ht).1.ne', ih ht, Finset.prod_insert ha]

private lemma setLAverage_congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f g : α → ℝ≥0∞} (h : f =ᵐ[μ.restrict s] g) : ⨍⁻ y in s, f y ∂μ = ⨍⁻ y in s, g y ∂μ := by
  rw [setLAverage_eq, lintegral_congr_ae h, ← setLAverage_eq]

private lemma setLAverage_two_rpow_le {α : Type*} [MeasurableSpace α] (ν : Measure α) (s : Set α)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f (ν.restrict s)) (hg : AEMeasurable g (ν.restrict s)) :
    ⨍⁻ y in s, f y ^ a * g y ^ b ∂ν ≤ (⨍⁻ y in s, f y ∂ν) ^ a * (⨍⁻ y in s, g y ∂ν) ^ b := by
  simpa only [Fintype.prod_bool, Bool.cond_true, Bool.cond_false] using
    setLAverage_prod_rpow_le ν s (s := (Finset.univ : Finset Bool))
      (β := fun c ↦ cond c a b) (fun c _ ↦ by cases c; exacts [hb, ha]) (by simp [hab])
      (g := fun c ↦ cond c f g) (fun c _ ↦ by cases c; exacts [hg, hf])

private lemma lintegral_mul_le_Lp_mul_Lq_right_pos {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {p q : ℝ} (hpq : p.HolderConjugate q) (f : α → ℝ≥0∞) {g : α → ℝ≥0∞}
    (hg : AEMeasurable g ν) (hg_pos : ∀ᵐ a ∂ν, 0 < g a ∧ g a < ∞) :
    ∫⁻ a, f a * g a ∂ν ≤ (∫⁻ a, f a ^ p ∂ν) ^ (1 / p) * (∫⁻ a, g a ^ q ∂ν) ^ (1 / q) := by
  obtain ⟨u, hum, hule, hueq⟩ := exists_measurable_le_lintegral_eq ν (fun a ↦ f a * g a)
  let f₀ : α → ℝ≥0∞ := fun a ↦ u a * (g a)⁻¹
  have hu : u =ᵐ[ν] f₀ * g := hg_pos.mono fun a ⟨h0, ht⟩ ↦ by
    dsimp [f₀]; rw [mul_assoc, ENNReal.inv_mul_cancel h0.ne' ht.ne, mul_one]
  have hf₀ : ∀ᵐ a ∂ν, f₀ a ^ p ≤ f a ^ p := hg_pos.mono fun a ⟨h0, ht⟩ ↦
    ENNReal.rpow_le_rpow ((mul_le_mul_left (hule a) _).trans_eq <| by
      rw [mul_assoc, ENNReal.mul_inv_cancel h0.ne' ht.ne, mul_one]) hpq.nonneg
  exact (hueq.trans (lintegral_congr_ae hu)).trans_le <|
    (ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq (hum.aemeasurable.mul hg.inv) hg).trans <|
      mul_le_mul_left (ENNReal.rpow_le_rpow (lintegral_mono_ae hf₀) (by positivity [hpq.pos])) _

private lemma ac_withDensity_of_ae_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ≥0∞} (hg_m : AEMeasurable g μ) (hg_pos : ∀ᵐ x ∂μ, 0 < g x) :
    μ ≪ μ.withDensity g := fun s hs ↦ by
  obtain ⟨t, hst, ht_m, ht0⟩ := exists_measurable_superset_of_null hs
  rw [withDensity_apply g ht_m, lintegral_eq_zero_iff' hg_m.restrict] at ht0
  have hnot : ∀ᵐ x ∂μ, x ∉ t := by
    filter_upwards [(ae_restrict_iff' ht_m).mp ht0, hg_pos] with x hxt hgx hm using hgx.ne' (hxt hm)
  exact measure_mono_null hst (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnot)

private lemma setLAverage_ball_ne {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {G : X → ℝ≥0∞} {x : X} {ρ : ℝ}
    (hB0 : μ (ball x ρ) ≠ 0) (hBt : μ (ball x ρ) ≠ ∞)
    (hG0 : (μ.withDensity G) (ball x ρ) ≠ 0) (hGt : (μ.withDensity G) (ball x ρ) ≠ ∞) :
    (⨍⁻ y in ball x ρ, G y ∂μ) ≠ 0 ∧ (⨍⁻ y in ball x ρ, G y ∂μ) ≠ ∞ := by
  rw [setLAverage_eq, ← withDensity_apply G measurableSet_ball]
  exact ⟨(ENNReal.div_pos hG0 hBt).ne', ENNReal.div_ne_top hGt hB0⟩

private lemma setLAverage_withDensity_mul_eq {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {G : X → ℝ≥0∞}
    (hG_m : AEMeasurable G μ) (hG_top : ∀ᵐ x ∂μ, G x < ∞) (h : X → ℝ≥0∞) {x : X} {ρ : ℝ}
    (hG0 : (μ.withDensity G) (ball x ρ) ≠ 0) (hGt : (μ.withDensity G) (ball x ρ) ≠ ∞) :
    (⨍⁻ y in ball x ρ, h y ∂(μ.withDensity G)) * (⨍⁻ y in ball x ρ, G y ∂μ) =
      ⨍⁻ y in ball x ρ, G y * h y ∂μ := by
  have hi := setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ (s := ball x ρ)
    hG_m.restrict h measurableSet_ball (ae_restrict_of_ae hG_top)
  rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, hi, ← withDensity_apply G measurableSet_ball,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    mul_comm ((μ (ball x ρ))⁻¹), ← mul_assoc, mul_right_comm ((μ.withDensity G) (ball x ρ))⁻¹,
    ENNReal.inv_mul_cancel hG0 hGt, one_mul, mul_comm]; rfl

private lemma setLAverage_withDensity_eq_div {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {G : X → ℝ≥0∞}
    (hG_m : AEMeasurable G μ) (hG_top : ∀ᵐ x ∂μ, G x < ∞) (h : X → ℝ≥0∞) {x : X} {ρ : ℝ}
    (hB0 : μ (ball x ρ) ≠ 0) (hBt : μ (ball x ρ) ≠ ∞)
    (hG0 : (μ.withDensity G) (ball x ρ) ≠ 0) (hGt : (μ.withDensity G) (ball x ρ) ≠ ∞) :
    ⨍⁻ y in ball x ρ, h y ∂(μ.withDensity G) =
      (⨍⁻ y in ball x ρ, G y * h y ∂μ) / (⨍⁻ y in ball x ρ, G y ∂μ) := by
  have hne := setLAverage_ball_ne hB0 hBt hG0 hGt
  rw [← setLAverage_withDensity_mul_eq hG_m hG_top h hG0 hGt,
    ENNReal.mul_div_cancel_right hne.1 hne.2]

private lemma slice_dual_eq {g a b : ℝ≥0∞} (ha0 : 0 < a) (hat : a < ∞) (hb0 : 0 < b) (hbt : b < ∞)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hg : g = a ^ (α / (α + β)) * b ^ (β / (α + β))) :
    g * (a * g⁻¹) ^ (-(1 / ((α + β) / α - 1))) = b := by
  have hS := add_pos hα hβ; have ha' := rpow_pos_lt_top_e ha0 hat (α / (α + β))
  have hb' := rpow_pos_lt_top_e hb0 hbt (β / (α + β))
  have hgp : 0 < g ∧ g < ∞ :=
    hg ▸ ⟨ENNReal.mul_pos ha'.1.ne' hb'.1.ne', ENNReal.mul_lt_top ha'.2 hb'.2⟩
  have hg1 : g * g ^ (α / β) = g ^ (1 + α / β) := by
    rw [ENNReal.rpow_add _ _ hgp.1.ne' hgp.2.ne, ENNReal.rpow_one]
  rw [show -(1 / ((α + β) / α - 1)) = -(α / β) by field_simp [hα.ne', hβ.ne']; ring,
    ENNReal.mul_rpow_of_ne_zero ha0.ne' (ENNReal.inv_ne_zero.mpr hgp.2.ne),
    ← ENNReal.rpow_neg_one g, ← ENNReal.rpow_mul, neg_one_mul, neg_neg, mul_left_comm, hg1, hg,
    ENNReal.mul_rpow_of_ne_zero ha'.1.ne' hb'.1.ne', ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show α / (α + β) * (1 + α / β) = α / β by field_simp [hS.ne', hβ.ne']; ring,
    show β / (α + β) * (1 + α / β) = 1 by field_simp [hS.ne', hβ.ne']; ring,
    ENNReal.rpow_one, ← mul_assoc, ← ENNReal.rpow_add _ _ ha0.ne' hat.ne,
    neg_add_cancel, ENNReal.rpow_zero, one_mul]

private lemma muckenhouptConst_rpow_A1_mul_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} {s s' : ℝ}
    (hs : 1 < s) (hss' : s < s') {u H : X → ℝ≥0∞} (hu : IsMuckenhouptWeight ν s u)
    (hH_m : AEMeasurable H ν) (hH_pos : ∀ᵐ x ∂ν, 0 < H x ∧ H x < ∞) {C_H : ℝ≥0}
    (hH_A1 : IsMuckenhouptOneWith C_H ν H) :
    IsMuckenhouptWeight ν s' (fun x ↦ H x ^ (s - s') * u x) ∧
      muckenhouptConst ν s' (fun x ↦ H x ^ (s - s') * u x) ≤
        (C_H : ℝ≥0∞) ^ (s' - s) * muckenhouptConst ν s u := by
  have hs1 := sub_pos.mpr hs; have hs'1 := sub_pos.mpr (hs.trans hss'); have hd := sub_pos.mpr hss'
  have hconst : muckenhouptConst ν s' (fun x ↦ H x ^ (s - s') * u x) ≤
      (C_H : ℝ≥0∞) ^ (s' - s) * muckenhouptConst ν s u := by
    refine muckenhouptConst_le_iff.mpr fun x ρ hρ ↦ ?_
    rcases eq_or_ne (ν (ball x ρ)) 0 with hB0 | hB0
    · simp [setLAverage_eq, setLIntegral_measure_zero _ _ hB0]
    rcases eq_or_ne (ν (ball x ρ)) ∞ with hBt | hBt
    · simp [setLAverage_eq, hBt]
    let B := ball x ρ; let A_H := ⨍⁻ y in B, H y ∂ν
    have hH2 := (isMuckenhouptOne_iff.mpr ⟨hH_m, hH_pos, C_H, hH_A1⟩).isMuckenhouptWeight one_lt_two
    have ⟨hAH0, hAHt⟩ := setLAverage_ball_ne hB0 hBt
      (hH2.withDensity_ball_pos (pos_iff_ne_zero.mpr hB0)).ne'
      (hH2.withDensity_ball_lt_top one_lt_two hρ (lt_top_iff_ne_top.mpr hBt)).ne
    have havg₁ : ⨍⁻ y in B, H y ^ (s - s') * u y ∂ν ≤
        ((C_H : ℝ≥0∞) / A_H) ^ (s' - s) * ⨍⁻ y in B, u y ∂ν := by
      have hpt₁ : ∀ᵐ y ∂ν.restrict B,
          H y ^ (s - s') * u y ≤ ((C_H : ℝ≥0∞) / A_H) ^ (s' - s) * u y := by
        filter_upwards [ae_restrict_of_ae hH_pos,
          ae_restrict_of_ae (isMuckenhouptOneWith_iff.mp hH_A1),
          ae_restrict_mem measurableSet_ball] with y ⟨hy0, hyt⟩ hyM hyB
        have hAH_le : A_H ≤ (C_H : ℝ≥0∞) * H y :=
          (show A_H ≤ TauCeti.uncenteredMaximalFunction ν H y by
            simpa only [eNorm_eq_self] using
              TauCeti.setLAverage_le_uncenteredMaximalFunction ν H hyB).trans hyM
        have hinv : (H y)⁻¹ ≤ (C_H : ℝ≥0∞) / A_H := by
          rw [ENNReal.div_eq_inv_mul, ← one_mul (H y)⁻¹, ← ENNReal.inv_mul_cancel hAH0 hAHt]
          refine (mul_le_mul_left (mul_le_mul_right hAH_le _) _).trans_eq ?_
          rw [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hy0.ne' hyt.ne, mul_one]
        refine mul_le_mul_left ?_ _
        rw [← neg_sub s' s, ENNReal.rpow_neg, ← ENNReal.inv_rpow]
        exact ENNReal.rpow_le_rpow hinv hd.le
      rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul (b := ν B),
        ENNReal.div_eq_inv_mul (b := ν B), mul_left_comm, ← lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hd.le (ENNReal.div_ne_top ENNReal.coe_ne_top hAH0))]
      exact mul_le_mul_right (lintegral_mono_ae hpt₁) _
    have havg₂ : (⨍⁻ y in B, (H y ^ (s - s') * u y) ^ (-(1 / (s' - 1))) ∂ν) ^ (s' - 1) ≤
        A_H ^ (s' - s) * (⨍⁻ y in B, u y ^ (-(1 / (s - 1))) ∂ν) ^ (s - 1) := by
      have hrew : ∀ᵐ y ∂ν.restrict B, (H y ^ (s - s') * u y) ^ (-(1 / (s' - 1))) =
          H y ^ ((s' - s) / (s' - 1)) * (u y ^ (-(1 / (s - 1)))) ^ ((s - 1) / (s' - 1)) := by
        filter_upwards [ae_restrict_of_ae hH_pos, ae_restrict_of_ae hu.2.1] with y ⟨h0, ht⟩ ⟨u0, _⟩
        rw [ENNReal.mul_rpow_of_ne_zero (ENNReal.rpow_pos h0 ht.ne).ne' u0.ne',
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show (s - s') * -(1 / (s' - 1)) = (s' - s) / (s' - 1) by ring,
          show -(1 / (s - 1)) * ((s - 1) / (s' - 1)) = -(1 / (s' - 1)) by field_simp [hs1.ne']]
      exact (ENNReal.rpow_le_rpow ((setLAverage_congr_ae hrew).trans_le <|
        setLAverage_two_rpow_le ν B (div_pos hd hs'1) (div_pos hs1 hs'1)
          (by field_simp [hs'1.ne']; ring) hH_m.restrict (hu.1.pow_const _).restrict)
        hs'1.le).trans_eq <| by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs'1.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          div_mul_cancel₀ _ hs'1.ne', div_mul_cancel₀ _ hs'1.ne']
    refine (mul_le_mul havg₁ havg₂ zero_le zero_le).trans ?_
    rw [ENNReal.div_rpow_of_nonneg _ _ hd.le, mul_mul_mul_comm,
      ENNReal.div_mul_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hAH0) hAHt).ne'
        (ENNReal.rpow_ne_top_of_nonneg hd.le hAHt)]
    exact mul_le_mul_right (mul_rpow_setLAverage_le_muckenhouptConst ν s u x hρ) _
  exact ⟨⟨(hH_m.pow_const _).mul hu.1, by
    filter_upwards [hH_pos, hu.2.1] with x ⟨h0, ht⟩ ⟨u0, ut⟩
    have hp := rpow_pos_lt_top_e h0 ht (s - s')
    exact ⟨ENNReal.mul_pos hp.1.ne' u0.ne', ENNReal.mul_lt_top hp.2 ut⟩,
    hconst.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hd.le ENNReal.coe_ne_top)
      hu.2.2)⟩, hconst⟩

end GeneralHelpers

/-! ### 3. Slice Weight and Single-Coordinate Perturbed Weight -/

section SliceAndPerturbed

variable {m : ℕ} {X : Type*}

private noncomputable abbrev mH (p : Fin m → ℝ) := multilinearHarmonicExp p

private noncomputable abbrev mW (p : Fin m → ℝ) (w : Fin m → X → ℝ≥0∞) := multilinearWeight p w

private noncomputable abbrev mθ (q : Fin m → ℝ) (rMax : ℝ) := multilinearTheta q rMax

private noncomputable abbrev mα₀ (p q : Fin m → ℝ) (rMax : ℝ) := multilinearAlphaZero p q rMax

private noncomputable abbrev mα (p q : Fin m → ℝ) (rMax : ℝ) := multilinearAlphaCoord p q rMax

private noncomputable abbrev mσ₀ (p : Fin m → ℝ) (rMax : ℝ) (w : Fin m → X → ℝ≥0∞) :=
  multilinearSigmaZero p rMax w

private noncomputable abbrev mσ (p q : Fin m → ℝ) (w : Fin m → X → ℝ≥0∞) :=
  multilinearSigmaCoord p q w

private noncomputable abbrev mS (p q : Fin m → ℝ) (rMax : ℝ) (i₀ : Fin m) : ℝ :=
  mα₀ p q rMax + mα p q rMax i₀

private noncomputable def sliceG (p q : Fin m → ℝ) (rMax : ℝ) (i₀ : Fin m)
    (w : Fin m → X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  (∏ j ∈ Finset.univ.erase i₀, mσ p q w j x ^ mα p q rMax j) ^ (-(mS p q rMax i₀)⁻¹)

private noncomputable def sliceU (p q : Fin m → ℝ) (rMax : ℝ) (i₀ : Fin m)
    (w : Fin m → X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  mσ₀ p rMax w x * (sliceG p q rMax i₀ w x)⁻¹

private noncomputable def perturbedW (p p' q : Fin m → ℝ) (rMax : ℝ) (i₀ : Fin m)
    (w : Fin m → X → ℝ≥0∞) (H : X → ℝ≥0∞) (j : Fin m) (x : X) : ℝ≥0∞ :=
  if j = i₀ then
    let s := mS p q rMax i₀ / mα₀ p q rMax; let s' := mS p q rMax i₀ / mα₀ p' q rMax
    (sliceG p q rMax i₀ w x * (H x ^ (s - s') * sliceU p q rMax i₀ w x) ^ (-(1 / (s' - 1)))) ^
      (-((p' i₀ - q i₀) / q i₀))
  else w j x

private lemma mW_eq_sigmaZero_rpow {p q : Fin m → ℝ} {rMax : ℝ} {w : Fin m → X → ℝ≥0∞}
    (hpq : IsMultilinearExponentTuple p q rMax) (x : X) :
    mW p w x = mσ₀ p rMax w x ^ ((rMax - mH p) / rMax) := by
  have hmr := sub_pos.mpr hpq.harmonicExp_lt_rMax
  dsimp only [mσ₀, mW]
  rw [multilinearSigmaZero_apply, ← ENNReal.rpow_mul,
    show rMax / (rMax - mH p) * ((rMax - mH p) / rMax) = 1 by
      field_simp [hpq.pos_rMax.ne', hmr.ne'], ENNReal.rpow_one]

private lemma mS_add_sum_erase {p q : Fin m → ℝ} {rMax : ℝ}
    (hpq : IsMultilinearExponentTuple p q rMax) (i₀ : Fin m) :
    mS p q rMax i₀ + ∑ j ∈ Finset.univ.erase i₀, mα p q rMax j = 1 := by
  have h := hpq.alphaZero_add_sum_alphaCoord
  rwa [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), ← add_assoc] at h

variable [PseudoMetricSpace X] [MeasurableSpace X]
  {μ : Measure X} {p p' q : Fin m → ℝ} {rMax : ℝ} {i₀ : Fin m} {w : Fin m → X → ℝ≥0∞}

private noncomputable abbrev mC (μ : Measure X) (p q : Fin m → ℝ) (rMax : ℝ)
    (w : Fin m → X → ℝ≥0∞) := multilinearMuckenhouptConst μ p q rMax w

private lemma step_exp_props (hpq : IsMultilinearExponentTuple p q rMax)
    (hp'q : IsMultilinearExponentTuple p' q rMax) (hlt : p i₀ < p' i₀)
    (heq : ∀ j, j ≠ i₀ → p' j = p j) :
    mH p < mH p' ∧ mα₀ p' q rMax < mα₀ p q rMax ∧ mS p' q rMax i₀ = mS p q rMax i₀ ∧
      1 < mS p q rMax i₀ / mα₀ p q rMax ∧
      mS p q rMax i₀ / mα₀ p q rMax < mS p q rMax i₀ / mα₀ p' q rMax ∧
      mα₀ p q rMax - mα₀ p' q rMax = mθ q rMax * ((p i₀)⁻¹ - (p' i₀)⁻¹) := by
  have hr_lt := multilinearHarmonicExp_lt_of_le_of_lt hpq.pos_p
    (fun j ↦ by by_cases hj : j = i₀; exacts [hj ▸ hlt.le, (heq j hj).symm.le]) hlt
  have hα₀'_lt : mα₀ p' q rMax < mα₀ p q rMax := by
    dsimp only [mα₀]; rw [multilinearAlphaZero_def, multilinearAlphaZero_def]
    exact mul_lt_mul_of_pos_left
      (sub_lt_sub_right (inv_strictAnti₀ hpq.pos_harmonicExp hr_lt) _) hpq.theta_pos
  have hS' : mS p' q rMax i₀ = mS p q rMax i₀ := by
    have h1 := mS_add_sum_erase hpq i₀; have h2 := mS_add_sum_erase hp'q i₀
    have hs : ∑ j ∈ Finset.univ.erase i₀, mα p' q rMax j =
        ∑ j ∈ Finset.univ.erase i₀, mα p q rMax j := Finset.sum_congr rfl fun j hj ↦ by
      simp only [mα, multilinearAlphaCoord_def, heq j (Finset.ne_of_mem_erase hj)]
    linarith
  have hdiff : mα₀ p q rMax - mα₀ p' q rMax = mθ q rMax * ((p i₀)⁻¹ - (p' i₀)⁻¹) := by
    have hs : ∑ j ∈ Finset.univ.erase i₀, (p' j)⁻¹ = ∑ j ∈ Finset.univ.erase i₀, (p j)⁻¹ :=
      Finset.sum_congr rfl fun j hj ↦ by rw [heq j (Finset.ne_of_mem_erase hj)]
    have hrd : (mH p)⁻¹ - (mH p')⁻¹ = (p i₀)⁻¹ - (p' i₀)⁻¹ := by
      rw [inv_multilinearHarmonicExp, inv_multilinearHarmonicExp,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hs]; ring
    dsimp only [mα₀, mθ]
    rw [multilinearAlphaZero_def, multilinearAlphaZero_def, ← mul_sub,
      sub_sub_sub_cancel_right, hrd]
  exact ⟨hr_lt, hα₀'_lt, hS',
    (one_lt_div hpq.alphaZero_pos).mpr (by dsimp only [mS]; linarith [hpq.alphaCoord_pos i₀]),
    div_lt_div_of_pos_left (add_pos hpq.alphaZero_pos (hpq.alphaCoord_pos i₀))
      hp'q.alphaZero_pos hα₀'_lt, hdiff⟩

private lemma sliceG_props (hpq : IsMultilinearExponentTuple p q rMax) (i₀ : Fin m)
    (hw : IsMultilinearMuckenhoupt μ p q rMax w) :
    let G := sliceG p q rMax i₀ w; let S := mS p q rMax i₀
    AEMeasurable G μ ∧ (∀ᵐ x ∂μ, 0 < G x ∧ G x < ∞) ∧
      (∀ᵐ x ∂μ, G x =
        mσ₀ p rMax w x ^ (mα₀ p q rMax / S) * mσ p q w i₀ x ^ (mα p q rMax i₀ / S)) ∧
      (∀ (x : X) {ρ : ℝ}, 0 < ρ →
        (⨍⁻ y in ball x ρ, G y ∂μ) ^ S *
          ∏ j ∈ Finset.univ.erase i₀, (⨍⁻ y in ball x ρ, mσ p q w j y ∂μ) ^ mα p q rMax j ≤
          mC μ p q rMax w ^ mθ q rMax) ∧
      (∀ (x : X) {ρ : ℝ}, 0 < ρ → 0 < μ (ball x ρ) → μ (ball x ρ) < ∞ →
        1 ≤ (⨍⁻ y in ball x ρ, G y ∂μ) ^ S *
          ∏ j ∈ Finset.univ.erase i₀, (⨍⁻ y in ball x ρ, mσ p q w j y ∂μ) ^ mα p q rMax j) := by
  let G := sliceG p q rMax i₀ w; let α₀ := mα₀ p q rMax; let α := mα p q rMax
  let S := mS p q rMax i₀; let σ₀ := mσ₀ p rMax w; let σ := mσ p q w
  have hS_pos : 0 < S := add_pos hpq.alphaZero_pos (hpq.alphaCoord_pos i₀)
  have hσ₀_m : AEMeasurable σ₀ μ := aemeasurable_multilinearSigmaZero fun j ↦ (hw.1 j).1
  have hσj_m : ∀ j, AEMeasurable (σ j) μ := fun j ↦ aemeasurable_multilinearSigmaCoord (hw.1 j).1
  have hall_p : ∀ᵐ x ∂μ, ∀ j, 0 < σ j x ∧ σ j x < ∞ :=
    ae_all_iff.mpr fun j ↦ ae_pos_lt_top_multilinearSigmaCoord (hw.1 j).2
  have hG_m : AEMeasurable G μ :=
    (Finset.aemeasurable_fun_prod _ fun j _ ↦ (hσj_m j).pow_const _).pow_const _
  have hG_pos : ∀ᵐ x ∂μ, 0 < G x ∧ G x < ∞ := hall_p.mono fun x hx ↦
    let hp := finset_prod_pos_lt_top_e (Finset.univ.erase i₀)
      fun j _ ↦ rpow_pos_lt_top_e (hx j).1 (hx j).2 (α j)
    rpow_pos_lt_top_e hp.1 hp.2 (-S⁻¹)
  have hG_eq : ∀ᵐ x ∂μ, G x = σ₀ x ^ (α₀ / S) * σ i₀ x ^ (α i₀ / S) := by
    filter_upwards [hall_p, ae_all_iff.mpr fun j ↦ (hw.1 j).2] with x hx hwx
    have hcan := multilinearSigmaZero_rpow_mul_prod_sigmaCoord_rpow hpq hwx
    have hr := finset_prod_pos_lt_top_e (Finset.univ.erase i₀)
      fun j _ ↦ rpow_pos_lt_top_e (hx j).1 (hx j).2 (α j)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ← mul_assoc] at hcan
    have hP_inv : (∏ j ∈ Finset.univ.erase i₀, σ j x ^ α j)⁻¹ = σ₀ x ^ α₀ * σ i₀ x ^ α i₀ := by
      have hm := congrArg (· * (∏ j ∈ Finset.univ.erase i₀, σ j x ^ α j)⁻¹) hcan
      rw [mul_assoc, ENNReal.mul_inv_cancel hr.1.ne' hr.2.ne, mul_one, one_mul] at hm; exact hm.symm
    dsimp only [G, sliceG]
    rw [show -S⁻¹ = (-1) * S⁻¹ by ring, ENNReal.rpow_mul, ENNReal.rpow_neg_one, hP_inv,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hS_pos).le, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
  refine ⟨hG_m, hG_pos, hG_eq, fun x ρ hρ ↦ ?_, fun x ρ _ hB0 hBt ↦ ?_⟩
  · have hGS : (⨍⁻ y in ball x ρ, G y ∂μ) ^ S ≤
        (⨍⁻ y in ball x ρ, σ₀ y ∂μ) ^ α₀ * (⨍⁻ y in ball x ρ, σ i₀ y ∂μ) ^ α i₀ :=
      (ENNReal.rpow_le_rpow ((setLAverage_congr_ae (ae_restrict_of_ae hG_eq)).trans_le <|
        setLAverage_two_rpow_le μ (ball x ρ) (div_pos hpq.alphaZero_pos hS_pos)
          (div_pos (hpq.alphaCoord_pos i₀) hS_pos) (by field_simp [hS_pos.ne']; rfl)
          hσ₀_m.restrict (hσj_m i₀).restrict) hS_pos.le).trans_eq <| by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hS_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          div_mul_cancel₀ _ hS_pos.ne', div_mul_cancel₀ _ hS_pos.ne']
    exact (mul_le_mul_left hGS _).trans <| by
      rw [mul_assoc, Finset.mul_prod_erase Finset.univ
        (fun j ↦ (⨍⁻ y in ball x ρ, σ j y ∂μ) ^ α j) (Finset.mem_univ i₀)]
      exact rpow_setLAverage_sigmaZero_mul_prod_le hpq w x hρ
  · have hpt1 : ∀ᵐ y ∂μ.restrict (ball x ρ), (1 : ℝ≥0∞) =
        ∏ j : Fin m, (if j = i₀ then G y else σ j y) ^ (if j = i₀ then S else α j) :=
      (ae_restrict_of_ae hall_p).mono fun y hy ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          Finset.prod_congr rfl (g := fun j ↦ σ j y ^ α j) fun j hj ↦ by
            simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]]
        simp only [↓reduceIte]
        have hr := finset_prod_pos_lt_top_e (Finset.univ.erase i₀)
          fun j _ ↦ rpow_pos_lt_top_e (hy j).1 (hy j).2 (α j)
        dsimp only [G, sliceG]
        rw [← ENNReal.rpow_mul, neg_mul, inv_mul_cancel₀ hS_pos.ne', ENNReal.rpow_neg_one,
          ENNReal.inv_mul_cancel hr.1.ne' hr.2.ne]
    have hhold := setLAverage_prod_rpow_le μ (ball x ρ) (s := Finset.univ)
      (β := fun j ↦ if j = i₀ then S else α j)
      (fun j _ ↦ by split_ifs; exacts [hS_pos, hpq.alphaCoord_pos j])
      (by rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
            Finset.sum_congr rfl (g := α) fun j hj ↦ by
              simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]]
          simpa only [↓reduceIte] using mS_add_sum_erase hpq i₀)
      (g := fun j y ↦ if j = i₀ then G y else σ j y)
      (fun j _ ↦ by split_ifs; exacts [hG_m.restrict, (hσj_m j).restrict])
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      Finset.prod_congr rfl (g := fun j ↦ (⨍⁻ y in ball x ρ, σ j y ∂μ) ^ α j) fun j hj ↦ by
        simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]] at hhold
    simp only [↓reduceIte] at hhold
    exact (by rw [setLAverage_eq, ← lintegral_congr_ae hpt1, setLIntegral_const, one_mul,
      ENNReal.div_self hB0.ne' hBt.ne] : (1 : ℝ≥0∞) = _).trans_le hhold

private lemma sliceG_doubling_and_balls [OpensMeasurableSpace X] {D : ℝ≥0}
    (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {ρ : ℝ}, 0 < ρ → 0 < μ (ball x ρ) ∧ μ (ball x ρ) < ∞)
    (hpq : IsMultilinearExponentTuple p q rMax) (i₀ : Fin m)
    (hw : IsMultilinearMuckenhoupt μ p q rMax w) :
    let G := sliceG p q rMax i₀ w; let S := mS p q rMax i₀; let κ := (mC μ p q rMax w).toNNReal
    IsDoublingMeasureWith (max κ 1 ^ max (mθ q rMax / S) 0 * max D 1 ^ max (3 / S) 0)
      (μ.withDensity G) ∧
      ∀ (x : X) {ρ : ℝ}, 0 < ρ →
        0 < (μ.withDensity G) (ball x ρ) ∧ (μ.withDensity G) (ball x ρ) < ∞ := by
  let G := sliceG p q rMax i₀ w; let θ := mθ q rMax; let α := mα p q rMax
  let S := mS p q rMax i₀; let κ := (mC μ p q rMax w).toNNReal
  have hθ_pos : 0 < θ := hpq.theta_pos
  have hS_pos : 0 < S := add_pos hpq.alphaZero_pos (hpq.alphaCoord_pos i₀)
  have htot := mS_add_sum_erase hpq i₀
  have hS_le : S ≤ 1 := by
    linarith [Finset.sum_nonneg (s := Finset.univ.erase i₀) (f := α)
      fun j _ ↦ (hpq.alphaCoord_pos j).le]
  obtain ⟨hG_m, hG_pos, _, hG_upper, _⟩ := sliceG_props hpq i₀ hw
  rcases eq_or_lt_of_le hS_le with hS1 | hSlt
  · have hempty : Finset.univ.erase i₀ = ∅ := by
      by_contra hne; obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have := Finset.sum_pos (fun k _ ↦ hpq.alphaCoord_pos k) ⟨j, hj⟩; linarith
    have hμG : μ.withDensity G = μ := by
      rw [show G = 1 by ext x; simp [G, sliceG, hempty, ENNReal.one_rpow], withDensity_one]
    have hD_le : D ≤ max κ 1 ^ max (θ / S) 0 * max D 1 ^ max (3 / S) 0 := by
      simp only [hS1, div_one, max_eq_left (by norm_num : (0 : ℝ) ≤ 3)]
      exact (one_mul D).symm.le.trans <| mul_le_mul
        (NNReal.one_le_rpow (le_max_right κ 1) (le_max_right _ _))
        ((le_max_left D 1).trans <| (NNReal.rpow_one _).symm.le.trans
          (NNReal.rpow_le_rpow_of_exponent_le (le_max_right D 1) (by norm_num))) zero_le zero_le
    dsimp only; rw [hμG]; exact ⟨hD.mono hD_le, hball⟩
  · have hinvS : 1 < 1 / S := (one_lt_div hS_pos).mpr hSlt
    have h1mS : 0 < 1 - S := sub_pos.mpr hSlt
    have hG_const : muckenhouptConst μ (1 / S) G ≤ (κ : ℝ≥0∞) ^ (θ / S) := by
      refine muckenhouptConst_le_iff.mpr fun x ρ hρ ↦ ?_
      have hpt : ∀ᵐ y ∂μ.restrict (ball x ρ), G y ^ (-(1 / (1 / S - 1))) =
          ∏ j ∈ Finset.univ.erase i₀, mσ p q w j y ^ (α j / (1 - S)) :=
        (ae_restrict_of_ae (ae_all_iff.mpr fun j ↦
          ae_pos_lt_top_multilinearSigmaCoord (p := p) (q := q) (hw.1 j).2)).mono fun y hy ↦ by
          dsimp only [G, sliceG]
          rw [← ENNReal.rpow_mul, show -S⁻¹ * -(1 / (1 / S - 1)) = 1 / (1 - S) by
              field_simp [hS_pos.ne', h1mS.ne', (sub_pos.mpr hinvS).ne'],
            finset_prod_rpow_pos_e (Finset.univ.erase i₀)
              (fun j _ ↦ rpow_pos_lt_top_e (hy j).1 (hy j).2 (α j)) _]
          exact Finset.prod_congr rfl fun j _ ↦ by rw [← ENNReal.rpow_mul, mul_one_div]
      have hdual : (⨍⁻ y in ball x ρ, G y ^ (-(1 / (1 / S - 1))) ∂μ) ^ (1 / S - 1) ≤
          ∏ j ∈ Finset.univ.erase i₀, (⨍⁻ y in ball x ρ, mσ p q w j y ∂μ) ^ (α j / S) := by
        refine (ENNReal.rpow_le_rpow ((setLAverage_congr_ae hpt).trans_le <|
          setLAverage_prod_rpow_le μ (ball x ρ) (s := Finset.univ.erase i₀)
            (β := fun j ↦ α j / (1 - S)) (fun j _ ↦ div_pos (hpq.alphaCoord_pos j) h1mS)
            (by rw [← Finset.sum_div, div_eq_one_iff_eq h1mS.ne']; linarith) (g := mσ p q w)
            (fun j _ ↦ (aemeasurable_multilinearSigmaCoord (hw.1 j).1).restrict))
          (sub_pos.mpr hinvS).le).trans_eq ?_
        rw [finset_prod_rpow_nonneg_e _ _ (sub_pos.mpr hinvS).le]
        exact Finset.prod_congr rfl fun j _ ↦ by
          rw [← ENNReal.rpow_mul, show α j / (1 - S) * (1 / S - 1) = α j / S by
            field_simp [hS_pos.ne', h1mS.ne']]
      have hpowS := ENNReal.rpow_le_rpow (hG_upper x hρ) (inv_pos.mpr hS_pos).le
      dsimp only [mC] at hpowS
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hS_pos).le, ← ENNReal.rpow_mul,
        mul_inv_cancel₀ hS_pos.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul, ← div_eq_mul_inv,
        ← ENNReal.coe_toNNReal hw.2.ne, finset_prod_rpow_nonneg_e _ _ (inv_pos.mpr hS_pos).le,
        Finset.prod_congr rfl fun j _ ↦ by rw [← ENNReal.rpow_mul, ← div_eq_mul_inv]] at hpowS
      exact (mul_le_mul_right hdual _).trans hpowS
    have hG_wt : IsMuckenhouptWeight μ (1 / S) G :=
      ⟨hG_m, hG_pos, hG_const.trans_lt
        (ENNReal.rpow_lt_top_of_nonneg (div_pos hθ_pos hS_pos).le ENNReal.coe_ne_top)⟩
    have hD_le : (muckenhouptConst μ (1 / S) G).toNNReal * D ^ (3 * (1 / S)) ≤
        max κ 1 ^ max (θ / S) 0 * max D 1 ^ max (3 / S) 0 := mul_le_mul (by
      rw [max_eq_left (div_pos hθ_pos hS_pos).le]
      refine toNNReal_le_of_le_coe hG_wt.2.2.ne ?_
      rw [ENNReal.coe_rpow_of_nonneg _ (div_pos hθ_pos hS_pos).le]
      exact hG_const.trans (ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr (le_max_left κ 1))
        (div_pos hθ_pos hS_pos).le)) (by
      rw [show (3 : ℝ) * (1 / S) = 3 / S by ring, max_eq_left (div_pos (by norm_num) hS_pos).le]
      exact NNReal.rpow_le_rpow (le_max_left D 1) (div_pos (by norm_num) hS_pos).le) zero_le zero_le
    exact ⟨(hG_wt.isDoublingMeasureWith_withDensity hD hball hinvS).mono hD_le, fun x ρ hρ ↦
      ⟨hG_wt.withDensity_ball_pos (hball x hρ).1,
        hG_wt.withDensity_ball_lt_top hinvS hρ (hball x hρ).2⟩⟩

private lemma sliceU_muckenhoupt [OpensMeasurableSpace X]
    (hball : ∀ (x : X) {ρ : ℝ}, 0 < ρ → 0 < μ (ball x ρ) ∧ μ (ball x ρ) < ∞)
    (hpq : IsMultilinearExponentTuple p q rMax) (i₀ : Fin m)
    (hw : IsMultilinearMuckenhoupt μ p q rMax w)
    (hball_G : ∀ (x : X) {ρ : ℝ}, 0 < ρ →
      0 < (μ.withDensity (sliceG p q rMax i₀ w)) (ball x ρ) ∧
        (μ.withDensity (sliceG p q rMax i₀ w)) (ball x ρ) < ∞) :
    let G := sliceG p q rMax i₀ w; let u := sliceU p q rMax i₀ w
    let α₀ := mα₀ p q rMax; let s := mS p q rMax i₀ / α₀; let κ := (mC μ p q rMax w).toNNReal
    IsMuckenhouptWeight (μ.withDensity G) s u ∧
      muckenhouptConst (μ.withDensity G) s u ≤ (max κ 1 ^ max (mθ q rMax / α₀) 0 : ℝ≥0) := by
  let G := sliceG p q rMax i₀ w; let u := sliceU p q rMax i₀ w; let θ := mθ q rMax
  let α₀ := mα₀ p q rMax; let α := mα p q rMax; let S := mS p q rMax i₀; let s := S / α₀
  let κ := (mC μ p q rMax w).toNNReal; let σ₀ := mσ₀ p rMax w; let σ := mσ p q w
  have hα₀_pos : 0 < α₀ := hpq.alphaZero_pos
  have hs1 : 0 < s - 1 := sub_pos.mpr
    (by dsimp only [s, S, mS]; rw [one_lt_div hα₀_pos]; linarith [hpq.alphaCoord_pos i₀])
  have hσ₀_m : AEMeasurable σ₀ μ := aemeasurable_multilinearSigmaZero fun j ↦ (hw.1 j).1
  have hσ₀_p : ∀ᵐ x ∂μ, 0 < σ₀ x ∧ σ₀ x < ∞ := ae_pos_lt_top_multilinearSigmaZero fun j ↦ (hw.1 j).2
  obtain ⟨hG_m, hG_pos, hG_eq, _, hG_lower⟩ := sliceG_props hpq i₀ hw
  have hGu_eq : ∀ᵐ x ∂μ, G x * u x = σ₀ x := hG_pos.mono fun x ⟨h0, ht⟩ ↦ by
    dsimp only [u, sliceU]; rw [mul_left_comm, ENNReal.mul_inv_cancel h0.ne' ht.ne, mul_one]
  have hGu_dual : ∀ᵐ x ∂μ, G x * u x ^ (-(1 / (s - 1))) = σ i₀ x := by
    filter_upwards [hσ₀_p, ae_pos_lt_top_multilinearSigmaCoord (p := p) (q := q) (hw.1 i₀).2, hG_eq]
      with x ⟨h00, h0t⟩ ⟨hi0, hit⟩ hgx using
      slice_dual_eq h00 h0t hi0 hit hα₀_pos (hpq.alphaCoord_pos i₀) hgx
  have hu_const : muckenhouptConst (μ.withDensity G) s u ≤ mC μ p q rMax w ^ (θ / α₀) := by
    refine muckenhouptConst_le_iff.mpr fun x ρ hρ ↦ ?_
    have hB := hball x hρ; have hBG := hball_G x hρ; have hG_top := hG_pos.mono fun _ h ↦ h.2
    let avg (g : X → ℝ≥0∞) := ⨍⁻ y in ball x ρ, g y ∂μ
    have ⟨havgG0, havgGt⟩ := setLAverage_ball_ne (G := G) hB.1.ne' hB.2.ne hBG.1.ne' hBG.2.ne
    have hden_le : avg G ^ (-s) ≤ (∏ j ∈ Finset.univ.erase i₀, avg (σ j) ^ α j) ^ α₀⁻¹ := by
      have h1 := ENNReal.rpow_le_rpow (hG_lower x hρ hB.1 hB.2) (inv_pos.mpr hα₀_pos).le
      rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hα₀_pos).le,
        ← ENNReal.rpow_mul, ← div_eq_mul_inv] at h1
      have hm := mul_le_mul_right h1 (avg G ^ (-s))
      rwa [mul_one, ← mul_assoc, ← ENNReal.rpow_add _ _ havgG0 havgGt, neg_add_cancel,
        ENNReal.rpow_zero, one_mul] at hm
    rw [setLAverage_withDensity_eq_div hG_m hG_top u hB.1.ne' hB.2.ne hBG.1.ne' hBG.2.ne,
      setLAverage_congr_ae (ae_restrict_of_ae hGu_eq),
      setLAverage_withDensity_eq_div hG_m hG_top (fun y ↦ u y ^ (-(1 / (s - 1)))) hB.1.ne'
        hB.2.ne hBG.1.ne' hBG.2.ne, setLAverage_congr_ae (ae_restrict_of_ae hGu_dual),
      ENNReal.div_rpow_of_nonneg _ _ hs1.le, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      mul_mul_mul_comm, ← ENNReal.rpow_neg_one (avg G), ← ENNReal.rpow_neg (avg G),
      ← ENNReal.rpow_add _ _ havgG0 havgGt, show (-1 : ℝ) + -(s - 1) = -s by ring,
      mul_comm (avg G ^ (-s))]
    refine (mul_le_mul_right hden_le _).trans ?_
    rw [show avg σ₀ * avg (σ i₀) ^ (s - 1) * (∏ j ∈ Finset.univ.erase i₀, avg (σ j) ^ α j) ^ α₀⁻¹ =
        (avg σ₀ ^ α₀ * ∏ j : Fin m, avg (σ j) ^ α j) ^ α₀⁻¹ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ← mul_assoc,
          ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hα₀_pos).le,
          ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hα₀_pos).le, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀_pos.ne', ENNReal.rpow_one,
          show α i₀ * α₀⁻¹ = s - 1 by dsimp only [s, S, mS]; field_simp [hα₀_pos.ne']; ring],
      show θ / α₀ = θ * α₀⁻¹ from div_eq_mul_inv θ α₀, ENNReal.rpow_mul]
    exact ENNReal.rpow_le_rpow (rpow_setLAverage_sigmaZero_mul_prod_le hpq w x hρ)
      (inv_pos.mpr hα₀_pos).le
  have hu_le : muckenhouptConst (μ.withDensity G) s u ≤ (max κ 1 ^ max (θ / α₀) 0 : ℝ≥0) := by
    refine hu_const.trans ?_
    rw [max_eq_left (div_pos hpq.theta_pos hα₀_pos).le,
      ENNReal.coe_rpow_of_nonneg _ (div_pos hpq.theta_pos hα₀_pos).le]
    dsimp only [mC, κ]; rw [← ENNReal.coe_toNNReal hw.2.ne]
    exact ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr (le_max_left _ 1))
      (div_pos hpq.theta_pos hα₀_pos).le
  exact ⟨⟨(hσ₀_m.mul hG_m.inv).mono_ac (withDensity_absolutelyContinuous μ G),
    (withDensity_absolutelyContinuous μ G).ae_le <| by
      filter_upwards [hσ₀_p, hG_pos] with x ⟨h00, h0t⟩ ⟨hG0, hGt⟩
      exact ⟨ENNReal.mul_pos h00.ne' (ENNReal.inv_ne_zero.mpr hGt.ne),
        ENNReal.mul_lt_top h0t (ENNReal.inv_lt_top.mpr hG0)⟩,
    hu_le.trans_lt ENNReal.coe_lt_top⟩, hu_le⟩

private lemma perturbedW_const [OpensMeasurableSpace X]
    (hball : ∀ (x : X) {ρ : ℝ}, 0 < ρ → 0 < μ (ball x ρ) ∧ μ (ball x ρ) < ∞)
    (hpq : IsMultilinearExponentTuple p q rMax) (hp'q : IsMultilinearExponentTuple p' q rMax)
    (hlt : p i₀ < p' i₀) (heq : ∀ j, j ≠ i₀ → p' j = p j)
    (hw : IsMultilinearMuckenhoupt μ p q rMax w)
    (hball_G : ∀ (x : X) {ρ : ℝ}, 0 < ρ →
      0 < (μ.withDensity (sliceG p q rMax i₀ w)) (ball x ρ) ∧
        (μ.withDensity (sliceG p q rMax i₀ w)) (ball x ρ) < ∞)
    {H : X → ℝ≥0∞} (hH_m : AEMeasurable H μ) (hH_pos : ∀ᵐ x ∂μ, 0 < H x ∧ H x < ∞)
    {C_H : ℝ≥0} (hH_A1 : IsMuckenhouptOneWith C_H (μ.withDensity (sliceG p q rMax i₀ w)) H) :
    let G := sliceG p q rMax i₀ w; let w' := perturbedW p p' q rMax i₀ w H
    let θ := mθ q rMax; let α₀' := mα₀ p' q rMax
    let s := mS p q rMax i₀ / mα₀ p q rMax; let s' := mS p q rMax i₀ / α₀'
    IsMultilinearMuckenhoupt μ p' q rMax w' ∧
      mC μ p' q rMax w' ≤
        ((C_H : ℝ≥0∞) ^ (s' - s) * muckenhouptConst (μ.withDensity G) s (sliceU p q rMax i₀ w)) ^
            (α₀' / θ) * mC μ p q rMax w ∧
      (∀ᵐ x ∂μ, mσ₀ p' rMax w' x = H x ^ (s - s') * mσ₀ p rMax w x) := by
  let G := sliceG p q rMax i₀ w; let u := sliceU p q rMax i₀ w
  let w' := perturbedW p p' q rMax i₀ w H; let θ := mθ q rMax; let α₀' := mα₀ p' q rMax
  let α := mα p q rMax; let α' := mα p' q rMax; let S := mS p q rMax i₀
  let s := S / mα₀ p q rMax; let s' := S / α₀'; let u' : X → ℝ≥0∞ := fun x ↦ H x ^ (s - s') * u x
  obtain ⟨_, _, hS', hs_gt, hs_lt_s', _⟩ := step_exp_props hpq hp'q hlt heq
  have hθ_pos : 0 < θ := hpq.theta_pos; have hα₀'_pos : 0 < α₀' := hp'q.alphaZero_pos
  have hα'i₀_pos : 0 < α' i₀ := hp'q.alphaCoord_pos i₀
  have hS_pos : 0 < S := add_pos hpq.alphaZero_pos (hpq.alphaCoord_pos i₀)
  have hsub : S - α₀' = α' i₀ := by dsimp only [S, mS, α₀', α'] at hS' ⊢; linarith
  have hs'1_eq : s' - 1 = α' i₀ / α₀' := by
    dsimp only [s']; rw [← hsub, sub_div, div_self hα₀'_pos.ne']
  have hα_er : ∀ j ∈ Finset.univ.erase i₀, α' j = α j := fun j hj ↦ by
    simp only [α, α', mα, multilinearAlphaCoord_def, heq j (Finset.ne_of_mem_erase hj)]
  obtain ⟨hG_m, hG_pos, _, hG_upper, _⟩ := sliceG_props hpq i₀ hw
  obtain ⟨hu_wt, _⟩ := sliceU_muckenhoupt hball hpq i₀ hw hball_G
  have hac := withDensity_absolutelyContinuous μ G
  obtain ⟨_, hu'_const⟩ := muckenhouptConst_rpow_A1_mul_le hs_gt hs_lt_s' hu_wt
    (hH_m.mono_ac hac) (hac.ae_le hH_pos) hH_A1
  have hu'_p : ∀ᵐ x ∂μ, 0 < u' x ∧ u' x < ∞ := by
    filter_upwards [hH_pos, ae_pos_lt_top_multilinearSigmaZero (p := p) (rMax := rMax)
      fun j ↦ (hw.1 j).2, hG_pos] with x ⟨h0, ht⟩ ⟨h00, h0t⟩ ⟨hG0, hGt⟩
    have hp := rpow_pos_lt_top_e h0 ht (s - s')
    exact ⟨ENNReal.mul_pos hp.1.ne' (ENNReal.mul_pos h00.ne' (ENNReal.inv_ne_zero.mpr hGt.ne)).ne',
      ENNReal.mul_lt_top hp.2 (ENNReal.mul_lt_top h0t (ENNReal.inv_lt_top.mpr hG0))⟩
  have hw'_i₀ : w' i₀ = fun x ↦ (G x * u' x ^ (-(1 / (s' - 1)))) ^ (-((p' i₀ - q i₀) / q i₀)) := by
    ext x; dsimp only [w', perturbedW, G, u, u', S, s, s']; simp only [↓reduceIte]; rfl
  have hw'_m : ∀ j, AEMeasurable (w' j) μ := fun j ↦ by
    by_cases hj : j = i₀
    · rw [hj, hw'_i₀]
      have hu'_m : AEMeasurable u' μ := (hH_m.pow_const _).mul
        ((aemeasurable_multilinearSigmaZero fun k ↦ (hw.1 k).1).mul hG_m.inv)
      exact (hG_m.mul (hu'_m.pow_const _)).pow_const _
    · rw [show w' j = w j by ext x; simp [w', perturbedW, hj]]; exact (hw.1 j).1
  have hw'_p : ∀ j, ∀ᵐ x ∂μ, 0 < w' j x ∧ w' j x < ∞ := fun j ↦ by
    by_cases hj : j = i₀
    · rw [hj, hw'_i₀]
      filter_upwards [hG_pos, hu'_p] with x ⟨hG0, hGt⟩ ⟨hu'0, hu't⟩
      have h1 := rpow_pos_lt_top_e hu'0 hu't (-(1 / (s' - 1)))
      exact rpow_pos_lt_top_e (ENNReal.mul_pos hG0.ne' h1.1.ne') (ENNReal.mul_lt_top hGt h1.2) _
    · rw [show w' j = w j by ext x; simp [w', perturbedW, hj]]; exact (hw.1 j).2
  have hσi₀'_eq : ∀ᵐ x ∂μ, mσ p' q w' i₀ x = G x * u' x ^ (-(1 / (s' - 1))) :=
    .of_forall fun x ↦ by
      dsimp only [mσ]; rw [multilinearSigmaCoord_apply, hw'_i₀, ← ENNReal.rpow_mul,
        show -((p' i₀ - q i₀) / q i₀) * -(q i₀ / (p' i₀ - q i₀)) = 1 by
          field_simp [(sub_pos.mpr (hp'q.q_lt_p i₀)).ne', (hpq.pos_q i₀).ne'], ENNReal.rpow_one]
  have hσj'_eq : ∀ j ∈ Finset.univ.erase i₀, mσ p' q w' j = mσ p q w j := fun j hj ↦ by
    ext x; have hne := Finset.ne_of_mem_erase hj
    simp [mσ, multilinearSigmaCoord_apply, w', perturbedW, heq j hne, hne]
  have hσ₀'_Gu' : ∀ᵐ x ∂μ, mσ₀ p' rMax w' x = G x * u' x := by
    filter_upwards [hG_pos, hu'_p, hσi₀'_eq, ae_all_iff.mpr hw'_p]
      with x ⟨hG0, hGt⟩ ⟨hu'0, hu't⟩ hsi' hwx'
    have hcan' := multilinearSigmaZero_rpow_mul_prod_sigmaCoord_rpow hp'q hwx'
    dsimp only [mσ] at hsi'
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ← mul_assoc, hsi',
      show ∏ j ∈ Finset.univ.erase i₀, multilinearSigmaCoord p' q w' j x ^ α' j = G x ^ (-S) by
        rw [Finset.prod_congr rfl fun j hj ↦ by rw [show multilinearSigmaCoord p' q w' j =
          mσ p q w j from hσj'_eq j hj, hα_er j hj]]
        dsimp only [G, sliceG]
        rw [← ENNReal.rpow_mul, neg_mul_neg, inv_mul_cancel₀ hS_pos.ne', ENNReal.rpow_one]] at hcan'
    have hpow := congrArg (· * (G x * u' x) ^ α₀') hcan'
    rw [one_mul, ENNReal.mul_rpow_of_nonneg _ _ hα₀'_pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ hα'i₀_pos.le, ← ENNReal.rpow_mul,
      show -(1 / (s' - 1)) * α' i₀ = -α₀' by
        rw [hs'1_eq]; field_simp [hα₀'_pos.ne', hα'i₀_pos.ne'],
      show mσ₀ p' rMax w' x ^ α₀' * (G x ^ α' i₀ * u' x ^ (-α₀')) * G x ^ (-S) *
            (G x ^ α₀' * u' x ^ α₀') =
          mσ₀ p' rMax w' x ^ α₀' * ((G x ^ α' i₀ * G x ^ α₀') * G x ^ (-S)) *
            (u' x ^ (-α₀') * u' x ^ α₀') by ring,
      ← ENNReal.rpow_add _ _ hG0.ne' hGt.ne, ← ENNReal.rpow_add _ _ hG0.ne' hGt.ne,
      ← ENNReal.rpow_add _ _ hu'0.ne' hu't.ne, show α' i₀ + α₀' + -S = 0 by linarith [hsub],
      neg_add_cancel, ENNReal.rpow_zero, ENNReal.rpow_zero, mul_one, mul_one,
      ← ENNReal.mul_rpow_of_nonneg _ _ hα₀'_pos.le] at hpow
    have hfin := congrArg (· ^ α₀'⁻¹) hpow
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀'_pos.ne',
      ENNReal.rpow_one, ENNReal.rpow_one] at hfin
  have hσ₀'_eq : ∀ᵐ x ∂μ, mσ₀ p' rMax w' x = H x ^ (s - s') * mσ₀ p rMax w x := by
    filter_upwards [hσ₀'_Gu', hG_pos] with x hx ⟨hG0, hGt⟩
    rw [hx]; dsimp only [u', u, sliceU]
    rw [mul_left_comm (G x), mul_left_comm (G x), ENNReal.mul_inv_cancel hG0.ne' hGt.ne, mul_one]
  have hconst_le : mC μ p' q rMax w' ≤
      ((C_H : ℝ≥0∞) ^ (s' - s) * muckenhouptConst (μ.withDensity G) s u) ^ (α₀' / θ) *
        mC μ p q rMax w := by
    refine multilinearMuckenhouptConst_le_iff.mpr fun x ρ hρ ↦ ?_
    have hBG := hball_G x hρ; have hG_top := hG_pos.mono fun _ h ↦ h.2
    let avg (g : X → ℝ≥0∞) := ⨍⁻ y in ball x ρ, g y ∂μ
    let avgG (g : X → ℝ≥0∞) := ⨍⁻ y in ball x ρ, g y ∂(μ.withDensity G)
    have hbound_θ : avg (mσ₀ p' rMax w') ^ α₀' * ∏ j : Fin m, avg (mσ p' q w' j) ^ α' j ≤
        muckenhouptConst (μ.withDensity G) s' u' ^ α₀' * mC μ p q rMax w ^ θ := by
      have ha0 : avg (mσ₀ p' rMax w') = avgG u' * avg G := by
        dsimp only [avg, avgG]
        rw [setLAverage_withDensity_mul_eq hG_m hG_top u' hBG.1.ne' hBG.2.ne,
          setLAverage_congr_ae (ae_restrict_of_ae hσ₀'_Gu')]
      have hai : avg (mσ p' q w' i₀) = avgG (fun y ↦ u' y ^ (-(1 / (s' - 1)))) * avg G := by
        dsimp only [avg, avgG]
        rw [setLAverage_withDensity_mul_eq hG_m hG_top (fun y ↦ u' y ^ (-(1 / (s' - 1))))
          hBG.1.ne' hBG.2.ne, setLAverage_congr_ae (ae_restrict_of_ae hσi₀'_eq)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ha0, hai,
        ENNReal.mul_rpow_of_nonneg _ _ hα₀'_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hα'i₀_pos.le,
        Finset.prod_congr rfl fun j hj ↦ by rw [hσj'_eq j hj, hα_er j hj],
        ← mul_assoc, mul_mul_mul_comm, mul_assoc,
        (ENNReal.rpow_add_of_nonneg α₀' (α' i₀) hα₀'_pos.le hα'i₀_pos.le).symm.trans
          (congrArg _ hS')]
      refine mul_le_mul ?_ (hG_upper x hρ) zero_le zero_le
      rw [show α' i₀ = (s' - 1) * α₀' by rw [hs'1_eq, div_mul_cancel₀ _ hα₀'_pos.ne'],
        ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hα₀'_pos.le]
      exact ENNReal.rpow_le_rpow
        (mul_rpow_setLAverage_le_muckenhouptConst (μ.withDensity G) s' u' x hρ) hα₀'_pos.le
    have hpow := ENNReal.rpow_le_rpow hbound_θ (inv_pos.mpr hθ_pos).le
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hθ_pos).le,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hθ_pos).le, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← div_eq_mul_inv, mul_inv_cancel₀ hθ_pos.ne',
      ENNReal.rpow_one, finset_prod_rpow_nonneg_e _ _ (inv_pos.mpr hθ_pos).le,
      Finset.prod_congr rfl fun a _ ↦ by
        rw [← ENNReal.rpow_mul, ← div_eq_mul_inv, show α' a / θ = (q a)⁻¹ - (p' a)⁻¹ by
          dsimp only [α', mα, θ, mθ]; rw [multilinearAlphaCoord_def]
          exact mul_div_cancel_left₀ _ hpq.theta_pos.ne']] at hpow
    have hα₀'_θ : α₀' / θ = (mH p')⁻¹ - rMax⁻¹ := by
      dsimp only [α₀', mα₀, θ, mθ, mH]; rw [multilinearAlphaZero_def]
      exact mul_div_cancel_left₀ _ hpq.theta_pos.ne'
    have hpow' : (⨍⁻ y in ball x ρ, multilinearSigmaZero p' rMax w' y ∂μ) ^
          ((multilinearHarmonicExp p')⁻¹ - rMax⁻¹) *
        ∏ j : Fin m, (⨍⁻ y in ball x ρ, multilinearSigmaCoord p' q w' j y ∂μ) ^
          ((q j)⁻¹ - (p' j)⁻¹) ≤
        muckenhouptConst (μ.withDensity G) s' u' ^ (α₀' / θ) * mC μ p q rMax w := by
      simpa only [avg, mσ₀, mσ, mH, hα₀'_θ] using hpow
    exact hpow'.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hu'_const
      (div_pos hα₀'_pos hθ_pos).le) _)
  exact ⟨⟨fun j ↦ ⟨hw'_m j, hw'_p j⟩, hconst_le.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (div_pos hα₀'_pos hθ_pos).le
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (sub_pos.mpr hs_lt_s').le
        ENNReal.coe_ne_top) hu_wt.2.2).ne) hw.2)⟩, hconst_le, hσ₀'_eq⟩

private lemma perturbedW_coord_eq (hpq : IsMultilinearExponentTuple p q rMax)
    (hp'q : IsMultilinearExponentTuple p' q rMax) (hlt : p i₀ < p' i₀)
    (heq : ∀ j, j ≠ i₀ → p' j = p j) (hw : IsMultilinearMuckenhoupt μ p q rMax w)
    {H : X → ℝ≥0∞} (hH_pos : ∀ᵐ x ∂μ, 0 < H x ∧ H x < ∞) :
    let s := mS p q rMax i₀ / mα₀ p q rMax
    ∀ᵐ x ∂μ, perturbedW p p' q rMax i₀ w H i₀ x =
      (H x ^ s * mσ₀ p rMax w x) ^ (-((p' i₀ - p i₀) / p i₀)) * w i₀ x ^ (p' i₀ / p i₀) := by
  let θ := mθ q rMax; let α₀ := mα₀ p q rMax; let α₀' := mα₀ p' q rMax
  let α := mα p q rMax; let α' := mα p' q rMax; let S := mS p q rMax i₀
  let s := S / α₀; let s' := S / α₀'; let σ₀ := mσ₀ p rMax w; let σi₀ := mσ p q w i₀
  obtain ⟨_, hα₀'_lt, hS', _, _, hdiff_α⟩ := step_exp_props hpq hp'q hlt heq
  have hS_pos : 0 < S := add_pos hpq.alphaZero_pos (hpq.alphaCoord_pos i₀)
  have hα₀_pos : 0 < α₀ := hpq.alphaZero_pos; have hα₀'_pos : 0 < α₀' := hp'q.alphaZero_pos
  have hα'i₀_pos : 0 < α' i₀ := hp'q.alphaCoord_pos i₀
  have hS_sub : S - α₀' = α' i₀ := by dsimp only [S, mS, α₀', α'] at hS' ⊢; linarith
  have hexp : -(1 / (s' - 1)) = -(α₀' / α' i₀) := by
    have : s' - 1 = α' i₀ / α₀' := by dsimp only [s']; rw [← hS_sub, sub_div, div_self hα₀'_pos.ne']
    rw [this]; field_simp [hα₀'_pos.ne', hα'i₀_pos.ne']
  obtain ⟨_, _, hG_eq, _, _⟩ := sliceG_props hpq i₀ hw
  filter_upwards [hH_pos, ae_pos_lt_top_multilinearSigmaZero (p := p) (rMax := rMax)
    fun j ↦ (hw.1 j).2, ae_pos_lt_top_multilinearSigmaCoord (p := p) (q := q) (hw.1 i₀).2, hG_eq]
    with x ⟨hH0, hHt⟩ ⟨h00, h0t⟩ ⟨hi0, hit⟩ hgx
  have hHsp := rpow_pos_lt_top_e hH0 hHt (s - s'); have h0p := rpow_pos_lt_top_e h00 h0t (α₀ / S)
  have hup := rpow_pos_lt_top_e h00 h0t (α i₀ / S)
  have huip := rpow_pos_lt_top_e hi0 hit (-(α i₀ / S))
  have hu_eq : sliceU p q rMax i₀ w x = σ₀ x ^ (α i₀ / S) * σi₀ x ^ (-(α i₀ / S)) := by
    have h1 : σ₀ x * σ₀ x ^ (-(α₀ / S)) = σ₀ x ^ (1 + -(α₀ / S)) := by
      rw [ENNReal.rpow_add _ _ h00.ne' h0t.ne, ENNReal.rpow_one]
    dsimp only [sliceU]; rw [hgx, ENNReal.mul_inv (Or.inl h0p.1.ne') (Or.inl h0p.2.ne),
      ← ENNReal.rpow_neg, ← ENNReal.rpow_neg, ← mul_assoc, h1,
      show (1 : ℝ) + -(α₀ / S) = α i₀ / S by
        have : S = α₀ + α i₀ := rfl; field_simp [hS_pos.ne']; linarith]
  have hGu'_pow : sliceG p q rMax i₀ w x * (H x ^ (s - s') * sliceU p q rMax i₀ w x) ^
        (-(1 / (s' - 1))) =
      (H x ^ s * σ₀ x) ^ ((α₀ - α₀') / α' i₀) * σi₀ x ^ (α i₀ / α' i₀) := by
    have hSα0 : S - α₀' ≠ 0 := hS_sub ▸ hα'i₀_pos.ne'
    rw [hexp, hu_eq, hgx,
      ENNReal.mul_rpow_of_ne_zero hHsp.1.ne' (ENNReal.mul_pos hup.1.ne' huip.1.ne').ne',
      ENNReal.mul_rpow_of_ne_zero hup.1.ne' huip.1.ne', ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_left_comm _ (H x ^ _), mul_mul_mul_comm, ← mul_assoc,
      ← ENNReal.rpow_add _ _ h00.ne' h0t.ne, ← ENNReal.rpow_add _ _ hi0.ne' hit.ne,
      show (s - s') * -(α₀' / α' i₀) = s * ((α₀ - α₀') / α' i₀) by
        dsimp only [s, s']; field_simp [hα₀_pos.ne', hα₀'_pos.ne', hα'i₀_pos.ne']; ring,
      show α₀ / S + α i₀ / S * -(α₀' / α' i₀) = (α₀ - α₀') / α' i₀ by
        rw [show α' i₀ = S - α₀' from hS_sub.symm,
          show α i₀ = S - α₀ by dsimp only [S, mS, α₀, α]; ring]
        field_simp [hS_pos.ne', hSα0]; ring,
      show α i₀ / S + -(α i₀ / S) * -(α₀' / α' i₀) = α i₀ / α' i₀ by
        rw [show α' i₀ = S - α₀' from hS_sub.symm]; field_simp [hS_pos.ne', hSα0]; ring,
      ENNReal.rpow_mul,
      ← ENNReal.mul_rpow_of_nonneg _ _ (div_pos (sub_pos.mpr hα₀'_lt) hα'i₀_pos).le]
  have hb1 := (rpow_pos_lt_top_e (ENNReal.mul_pos (rpow_pos_lt_top_e hH0 hHt s).1.ne' h00.ne')
    (ENNReal.mul_lt_top (rpow_pos_lt_top_e hH0 hHt s).2 h0t) ((α₀ - α₀') / α' i₀)).1
  dsimp only [perturbedW]; simp only [↓reduceIte]
  rw [hGu'_pow, ENNReal.mul_rpow_of_ne_zero hb1.ne' (rpow_pos_lt_top_e hi0 hit _).1.ne',
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show multilinearSigmaCoord p q w i₀ x = w i₀ x ^ (-(q i₀ / (p i₀ - q i₀))) from rfl,
    ← ENNReal.rpow_mul,
    show (α₀ - α₀') / α' i₀ * -((p' i₀ - q i₀) / q i₀) = -((p' i₀ - p i₀) / p i₀) by
      dsimp only [α₀, α₀', α', θ] at hdiff_α ⊢; rw [hdiff_α, mα, multilinearAlphaCoord_def]
      field_simp [hpq.theta_pos.ne', (hpq.pos_p i₀).ne', (hp'q.pos_p i₀).ne', (hpq.pos_q i₀).ne',
        (sub_pos.mpr (hp'q.q_lt_p i₀)).ne'],
    show -(q i₀ / (p i₀ - q i₀)) * (α i₀ / α' i₀ * -((p' i₀ - q i₀) / q i₀)) = p' i₀ / p i₀ by
      dsimp only [α, α', mα]; rw [multilinearAlphaCoord_def, multilinearAlphaCoord_def]
      field_simp [hpq.theta_pos.ne', (hpq.pos_p i₀).ne', (hp'q.pos_p i₀).ne', (hpq.pos_q i₀).ne',
        (sub_pos.mpr (hpq.q_lt_p i₀)).ne', (sub_pos.mpr (hp'q.q_lt_p i₀)).ne']]

private lemma perturbedW_holder_and_norm (hpq : IsMultilinearExponentTuple p q rMax)
    (hp'q : IsMultilinearExponentTuple p' q rMax) (hlt : p i₀ < p' i₀)
    (heq : ∀ j, j ≠ i₀ → p' j = p j) {w' : Fin m → X → ℝ≥0∞}
    (hw : IsMultilinearMuckenhoupt μ p q rMax w)
    {H : X → ℝ≥0∞} (hH_m : AEMeasurable H μ) (hH_pos : ∀ᵐ x ∂μ, 0 < H x ∧ H x < ∞)
    (hσ₀'_eq : ∀ᵐ x ∂μ, mσ₀ p' rMax w' x =
      H x ^ (mS p q rMax i₀ / mα₀ p q rMax - mS p q rMax i₀ / mα₀ p' q rMax) * mσ₀ p rMax w x)
    (hw'_i₀_eq : ∀ᵐ x ∂μ, w' i₀ x =
      (H x ^ (mS p q rMax i₀ / mα₀ p q rMax) * mσ₀ p rMax w x) ^ (-((p' i₀ - p i₀) / p i₀)) *
        w i₀ x ^ (p' i₀ / p i₀)) :
    let r := mH p; let r' := mH p'; let s := mS p q rMax i₀ / mα₀ p q rMax
    (∀ F : X → ℝ≥0∞, ∫⁻ x, F x ^ r * mW p w x ∂μ ≤
      (∫⁻ x, F x ^ r' * mW p' w' x ∂μ) ^ (r / r') *
        (∫⁻ x, H x ^ s * mσ₀ p rMax w x ∂μ) ^ (1 - r / r')) ∧
    (∀ (f₀ : X → ℝ≥0∞) (I₀ : ℝ≥0∞), 0 < I₀ → I₀ < ∞ → (∀ᵐ x ∂μ, f₀ x < ∞) →
      (∀ᵐ x ∂μ, (I₀⁻¹ * (f₀ x ^ p i₀ * w i₀ x * (mσ₀ p rMax w x)⁻¹)) ^ (1 / s) ≤ H x) →
      ∫⁻ x, f₀ x ^ p' i₀ * w' i₀ x ∂μ ≤
        I₀ ^ ((p' i₀ - p i₀) / p i₀) * ∫⁻ x, f₀ x ^ p i₀ * w i₀ x ∂μ) := by
  let S := mS p q rMax i₀; let s := S / mα₀ p q rMax; let s' := S / mα₀ p' q rMax
  let r := mH p; let r' := mH p'; let σ₀ := mσ₀ p rMax w
  obtain ⟨hr_lt_r', _, _, hs_gt, _, _⟩ := step_exp_props hpq hp'q hlt heq
  have hr_pos : 0 < r := hpq.pos_harmonicExp; have hr'_pos : 0 < r' := hp'q.pos_harmonicExp
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt
  have hσ₀_m : AEMeasurable σ₀ μ := aemeasurable_multilinearSigmaZero fun j ↦ (hw.1 j).1
  have hσ₀_p : ∀ᵐ x ∂μ, 0 < σ₀ x ∧ σ₀ x < ∞ := ae_pos_lt_top_multilinearSigmaZero fun j ↦ (hw.1 j).2
  refine ⟨fun F ↦ ?_, fun f₀ I₀ hI₀0 hI₀t hf₀_fin hφ_le ↦ ?_⟩
  · have hconj : (r' / r).HolderConjugate (r' / (r' - r)) :=
      Real.holderConjugate_iff.mpr ⟨(one_lt_div hr_pos).mpr hr_lt_r',
        by field_simp [hr'_pos.ne', (sub_pos.mpr hr_lt_r').ne']; ring⟩
    have hpt_F : ∀ᵐ x ∂μ, F x ^ r * mW p w x =
        (F x ^ r * mW p' w' x ^ (r / r')) * (H x ^ s * σ₀ x) ^ (1 - r / r') := by
      filter_upwards [hH_pos, hσ₀_p, hσ₀'_eq] with x ⟨hH0, hHt⟩ ⟨h00, h0t⟩ hσ0'
      rw [mW_eq_sigmaZero_rpow hpq, mW_eq_sigmaZero_rpow hp'q, hσ0', mul_assoc]; congr 1
      rw [← ENNReal.rpow_mul,
        ENNReal.mul_rpow_of_ne_zero (rpow_pos_lt_top_e hH0 hHt _).1.ne' h00.ne',
        ENNReal.mul_rpow_of_ne_zero (rpow_pos_lt_top_e hH0 hHt _).1.ne' h00.ne',
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_mul_mul_comm,
        ← ENNReal.rpow_add _ _ hH0.ne' hHt.ne, ← ENNReal.rpow_add _ _ h00.ne' h0t.ne,
        show (s - s') * ((rMax - r') / rMax * (r / r')) + s * (1 - r / r') = 0 by
          dsimp only [s, s', S, mS, mα₀, r, r', mH]
          field_simp [hpq.alphaZero_pos.ne', hp'q.alphaZero_pos.ne', hpq.pos_rMax.ne',
            hp'q.pos_harmonicExp.ne']
          rw [multilinearAlphaZero_def, multilinearAlphaZero_def]
          field_simp [hpq.pos_harmonicExp.ne', hp'q.pos_harmonicExp.ne', hpq.pos_rMax.ne']; ring,
        ENNReal.rpow_zero, one_mul,
        show (rMax - r') / rMax * (r / r') + (1 - r / r') = (rMax - r) / rMax by
          field_simp [hpq.pos_rMax.ne', hr'_pos.ne']; ring]
    have hg_p : ∀ᵐ x ∂μ, 0 < (H x ^ s * σ₀ x) ^ (1 - r / r') ∧
        (H x ^ s * σ₀ x) ^ (1 - r / r') < ∞ := by
      filter_upwards [hH_pos, hσ₀_p] with x ⟨hH0, hHt⟩ ⟨h00, h0t⟩
      have hsH := rpow_pos_lt_top_e hH0 hHt s
      exact rpow_pos_lt_top_e (ENNReal.mul_pos hsH.1.ne' h00.ne') (ENNReal.mul_lt_top hsH.2 h0t) _
    have hA : (fun x ↦ (F x ^ r * mW p' w' x ^ (r / r')) ^ (r' / r)) =ᵐ[μ]
        fun x ↦ F x ^ r' * mW p' w' x := .of_forall fun x ↦ by
      dsimp only; rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos hr'_pos hr_pos).le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hr_pos.ne',
        show r / r' * (r' / r) = 1 by field_simp [hr_pos.ne', hr'_pos.ne'], ENNReal.rpow_one]
    have hB : (fun x ↦ ((H x ^ s * σ₀ x) ^ (1 - r / r')) ^ (r' / (r' - r))) =ᵐ[μ]
        fun x ↦ H x ^ s * σ₀ x := .of_forall fun x ↦ by
      dsimp only; rw [← ENNReal.rpow_mul, show (1 - r / r') * (r' / (r' - r)) = 1 by
        field_simp [hr'_pos.ne', (sub_pos.mpr (show r < r' from hr_lt_r')).ne'], ENNReal.rpow_one]
    rw [lintegral_congr_ae hpt_F]
    refine (lintegral_mul_le_Lp_mul_Lq_right_pos μ hconj _
      (g := fun x ↦ (H x ^ s * σ₀ x) ^ (1 - r / r'))
      (((hH_m.pow_const _).mul hσ₀_m).pow_const _) hg_p).trans_eq ?_
    rw [lintegral_congr_ae hA, lintegral_congr_ae hB,
      show 1 / (r' / r) = r / r' by field_simp [hr_pos.ne', hr'_pos.ne'],
      show 1 / (r' / (r' - r)) = 1 - r / r' by field_simp [hr'_pos.ne']]
  · have hexp_pos : 0 < (p' i₀ - p i₀) / p i₀ := div_pos (sub_pos.mpr hlt) (hpq.pos_p i₀)
    have hpt : ∀ᵐ x ∂μ, f₀ x ^ p' i₀ * w' i₀ x ≤
        I₀ ^ ((p' i₀ - p i₀) / p i₀) * (f₀ x ^ p i₀ * w i₀ x) := by
      filter_upwards [hH_pos, hσ₀_p, (hw.1 i₀).2, hf₀_fin, hφ_le, hw'_i₀_eq]
        with x ⟨_, _⟩ ⟨h00, h0t⟩ ⟨hw0, hwt⟩ hf_top hφx hw'x
      rcases eq_or_ne (f₀ x) 0 with hf0 | hf0
      · simp [hf0, ENNReal.zero_rpow_of_pos (hp'q.pos_p i₀)]
      have hf_pos : 0 < f₀ x := pos_iff_ne_zero.mpr hf0
      have hHs_ge : I₀⁻¹ * (f₀ x ^ p i₀ * w i₀ x) ≤ H x ^ s * σ₀ x := by
        have h1 := ENNReal.rpow_le_rpow hφx hs_pos.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one] at h1
        have h2 := mul_le_mul_left h1 (σ₀ x)
        rw [mul_assoc, mul_assoc, ENNReal.inv_mul_cancel h00.ne' h0t.ne, mul_one] at h2
        simpa only [mul_assoc] using h2
      have hneg_le : (H x ^ s * σ₀ x) ^ (-((p' i₀ - p i₀) / p i₀)) ≤
          (I₀⁻¹ * (f₀ x ^ p i₀ * w i₀ x)) ^ (-((p' i₀ - p i₀) / p i₀)) := by
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hHs_ge hexp_pos.le)
      rw [hw'x]; have hfp := rpow_pos_lt_top_e hf_pos hf_top (p i₀)
      refine (mul_le_mul_right (mul_le_mul_left hneg_le _) _).trans_eq ?_
      rw [ENNReal.mul_rpow_of_ne_zero (ENNReal.inv_ne_zero.mpr hI₀t.ne)
          (ENNReal.mul_pos hfp.1.ne' hw0.ne').ne',
        ENNReal.mul_rpow_of_ne_zero hfp.1.ne' hw0.ne', ENNReal.inv_rpow, ENNReal.rpow_neg, inv_inv,
        ← ENNReal.rpow_mul, mul_left_comm (f₀ x ^ p' i₀), mul_assoc (I₀ ^ _), mul_mul_mul_comm,
        ← ENNReal.rpow_add _ _ hf_pos.ne' hf_top.ne, ← ENNReal.rpow_add _ _ hw0.ne' hwt.ne,
        show p i₀ * -((p' i₀ - p i₀) / p i₀) + p' i₀ = p i₀ by
          field_simp [(hpq.pos_p i₀).ne']; ring,
        show -((p' i₀ - p i₀) / p i₀) + p' i₀ / p i₀ = 1 by
          field_simp [(hpq.pos_p i₀).ne']; ring, ENNReal.rpow_one]
    exact (lintegral_mono_ae hpt).trans_eq <|
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hexp_pos.le hI₀t.ne)

end SliceAndPerturbed

/-! ### 4. Main Multilinear Upward Extrapolation Theorems -/

section ExtrapolationTheorems

variable {m : ℕ} {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma slice_rubio_majorant {D : ℝ≥0} {μ : Measure X} [SigmaFinite μ]
    (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {ρ : ℝ}, 0 < ρ → 0 < μ (ball x ρ) ∧ μ (ball x ρ) < ∞)
    {p q : Fin m → ℝ} {rMax : ℝ} (hpq : IsMultilinearExponentTuple p q rMax) (i₀ : Fin m)
    {w : Fin m → X → ℝ≥0∞} (hw : IsMultilinearMuckenhoupt μ p q rMax w)
    {φ : X → ℝ≥0∞} (hφ_m : AEMeasurable φ μ)
    (hφ_int : ∫⁻ x, φ x ^ (mS p q rMax i₀ / mα₀ p q rMax) * mσ₀ p rMax w x ∂μ ≤ 1) :
    let θ := mθ q rMax; let α₀ := mα₀ p q rMax; let S := mS p q rMax i₀; let s := S / α₀
    let κ := (mC μ p q rMax w).toNNReal
    let B : ℝ≥0 := muckenhouptMaximalBound
      (max κ 1 ^ max (θ / S) 0 * max D 1 ^ max (3 / S) 0) s (max κ 1 ^ max (θ / α₀) 0) + 1
    ∃ H : X → ℝ≥0∞, AEMeasurable H μ ∧ (∀ᵐ x ∂μ, 0 < H x ∧ H x < ∞) ∧
      IsMuckenhouptOneWith (2 * B) (μ.withDensity (sliceG p q rMax i₀ w)) H ∧
      (∀ x, φ x ≤ H x) ∧ ∫⁻ x, H x ^ s * mσ₀ p rMax w x ∂μ ≤ 4 ^ s := by
  let θ := mθ q rMax; let α₀ := mα₀ p q rMax; let S := mS p q rMax i₀; let s := S / α₀
  let κ := (mC μ p q rMax w).toNNReal
  let B : ℝ≥0 := muckenhouptMaximalBound
    (max κ 1 ^ max (θ / S) 0 * max D 1 ^ max (3 / S) 0) s (max κ 1 ^ max (θ / α₀) 0) + 1
  have hs_gt : 1 < s :=
    (one_lt_div hpq.alphaZero_pos).mpr (by dsimp only [S, mS]; linarith [hpq.alphaCoord_pos i₀])
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt; have hB_pos : 0 < B := by dsimp [B]; positivity
  let G := sliceG p q rMax i₀ w; let μ_G := μ.withDensity G
  let u := sliceU p q rMax i₀ w; let ν := μ_G.withDensity u
  obtain ⟨hG_m, hG_pos, _, _, _⟩ := sliceG_props hpq i₀ hw
  obtain ⟨hD_G, hball_G⟩ := sliceG_doubling_and_balls hD hball hpq i₀ hw
  obtain ⟨hu_wt, hu_const⟩ := sliceU_muckenhoupt hball hpq i₀ hw hball_G
  have hac_μ_G := ac_withDensity_of_ae_pos hG_m (hG_pos.mono fun _ h ↦ h.1)
  have hac_G_ν := ac_withDensity_of_ae_pos hu_wt.1 (hu_wt.2.1.mono fun _ h ↦ h.1)
  have : SigmaFinite μ_G := SigmaFinite.withDensity_of_ne_top (hG_pos.mono fun _ h ↦ h.2.ne)
  have : SigmaFinite ν := SigmaFinite.withDensity_of_ne_top (hu_wt.2.1.mono fun _ h ↦ h.2.ne)
  have hν_eq_σ₀ : ∀ g : X → ℝ≥0∞, ∫⁻ x, g x ∂ν = ∫⁻ x, g x * mσ₀ p rMax w x ∂μ := fun g ↦ by
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ_G hu_wt.1
        (hu_wt.2.1.mono fun _ h ↦ h.2),
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hG_m (hG_pos.mono fun _ h ↦ h.2)]
    refine lintegral_congr_ae (hG_pos.mono fun x ⟨hG0, hGt⟩ ↦ ?_)
    simp only [Pi.mul_apply, sliceU]
    rw [mul_comm _ (g x), mul_left_comm (G x), mul_left_comm (G x),
      ENNReal.mul_inv_cancel hG0.ne' hGt.ne, mul_one]
  let T : (X → ℝ≥0∞) → (X → ℝ≥0∞) := TauCeti.uncenteredMaximalFunction μ_G
  have hTm : ∀ g, AEMeasurable g ν → AEMeasurable (T g) ν := fun g _ ↦
    (TauCeti.measurable_uncenteredMaximalFunction μ_G g).aemeasurable
  have hTb : ∀ g, AEMeasurable g ν →
      eLpNorm (T g) (ENNReal.ofReal s) ν ≤ B * eLpNorm g (ENNReal.ofReal s) ν := fun g hg ↦ by
    refine eLpNorm_le_of_lintegral_rpow_le_rubio_de_francia hs_pos (hTm g hg) hg ?_
    have hint := lintegral_rpow_uncenteredMaximalFunction_withDensity_le (f := g)
      hD_G hball_G hs_gt hu_wt hu_const (by simpa only [eNorm_eq_self] using hg.mono_ac hac_G_ν)
    simp only [eNorm_eq_self] at hint
    exact hint.trans (mul_le_mul_left (ENNReal.rpow_le_rpow
      (by dsimp only [B]; exact ENNReal.coe_le_coe.mpr le_self_add) hs_pos.le) _)
  obtain ⟨φ₀, hφ₀_m, hφ₀_pos, hφ₀_norm⟩ := exists_measurable_pos_eLpNorm_le_one ν hs_pos
  have hφ_m_ν : AEMeasurable φ ν := hφ_m.mono_ac
    ((withDensity_absolutelyContinuous μ_G u).trans (withDensity_absolutelyContinuous μ G))
  have hφ_n : eLpNorm φ (ENNReal.ofReal s) ν ≤ 1 := by
    rw [TauCeti.eLpNorm_eq_lintegral_rpow (ENNReal.ofReal_pos.mpr hs_pos).ne' ENNReal.ofReal_ne_top
      hφ_m_ν, ENNReal.toReal_ofReal hs_pos.le, hν_eq_σ₀]
    exact (ENNReal.rpow_le_rpow hφ_int (one_div_pos.mpr hs_pos).le).trans_eq (ENNReal.one_rpow _)
  let H := rubioMajorant T B (fun x ↦ φ x + φ₀ x)
  have hsum_m := hφ_m_ν.add hφ₀_m.aemeasurable
  have hsum_n : eLpNorm (fun x ↦ φ x + φ₀ x) (ENNReal.ofReal s) ν ≤ 2 :=
    (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hs_gt.le)).trans
      ((add_le_add hφ_n hφ₀_norm).trans_eq (by norm_num))
  have hH_m_ν : AEMeasurable H ν := aemeasurable_rubioMajorant hTm B hsum_m
  have hH_fin : ∀ᵐ x ∂μ, H x < ∞ := (hac_μ_G.trans hac_G_ν).ae_le <|
    ae_rubioMajorant_lt_top hTm hs_gt.le hB_pos hTb hsum_m (hsum_n.trans_lt (by norm_num))
  have hH_eLp : eLpNorm H (ENNReal.ofReal s) ν ≤ 4 :=
    (eLpNorm_rubioMajorant_le hTm hs_gt.le hB_pos hTb hsum_m).trans
      ((mul_le_mul_right hsum_n 2).trans_eq (by norm_num))
  have hH_int : ∫⁻ x, H x ^ s * mσ₀ p rMax w x ∂μ ≤ 4 ^ s := by
    rw [← hν_eq_σ₀]; have hpow := ENNReal.rpow_le_rpow hH_eLp hs_pos.le
    rwa [TauCeti.eLpNorm_eq_lintegral_rpow (ENNReal.ofReal_pos.mpr hs_pos).ne'
      ENNReal.ofReal_ne_top hH_m_ν, ENNReal.toReal_ofReal hs_pos.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one] at hpow
  exact ⟨H, hH_m_ν.mono_ac (hac_μ_G.trans hac_G_ν),
    hH_fin.mono fun x hx ↦
      ⟨rubioMajorant_pos_of_pos T B (lt_of_lt_of_le (hφ₀_pos x).1 le_add_self), hx⟩,
    isMuckenhouptOneWith_iff.mpr (.of_forall fun x ↦ apply_rubioMajorant_le hTm hB_pos
      (fun c g _ _ y ↦ by
        rw [show (fun z ↦ (c : ℝ≥0∞) * g z) = c • g by ext z; simp [ENNReal.smul_def]]
        simp [T, TauCeti.uncenteredMaximalFunction_const_smul])
      (fun g hg y ↦ uncenteredMaximalFunction_tsum_le (fun k ↦ (hg k).mono_ac hac_G_ν) y)
      hsum_m x),
    fun x ↦ le_self_add.trans (le_rubioMajorant T B (fun y ↦ φ y + φ₀ y) x), hH_int⟩

/-- **Single-coordinate multilinear upward extrapolation step**: increasing a single coordinate
`p i₀ < p' i₀` (with `p' j = p j` for `j ≠ i₀`) transfers weighted multilinear estimates with
monotone bound `Φ` from `(p', q, rMax)` down to `(p, q, rMax)` with explicit monotone bound
`multilinearStepBound D p p' q rMax i₀ Φ`. -/
theorem multilinear_extrapolation_step {D : ℝ≥0} {μ : Measure X} [SigmaFinite μ]
    (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {ρ : ℝ}, 0 < ρ → 0 < μ (ball x ρ) ∧ μ (ball x ρ) < ∞)
    {p p' q : Fin m → ℝ} {rMax : ℝ} (hpq : IsMultilinearExponentTuple p q rMax)
    (hp'q : IsMultilinearExponentTuple p' q rMax) {i₀ : Fin m}
    (hlt : p i₀ < p' i₀) (heq : ∀ j, j ≠ i₀ → p' j = p j)
    {Φ : ℝ≥0 → ℝ≥0} (hΦ : Monotone Φ)
    {F : X → ℝ≥0∞} {f : Fin m → X → ℝ≥0∞} (hf : ∀ j, AEMeasurable (f j) μ)
    (h_est : ∀ w' : Fin m → X → ℝ≥0∞, IsMultilinearMuckenhoupt μ p' q rMax w' →
      (∫⁻ x, F x ^ multilinearHarmonicExp p' * multilinearWeight p' w' x ∂μ) ^
          (1 / multilinearHarmonicExp p') ≤
        (Φ (multilinearMuckenhouptConst μ p' q rMax w').toNNReal : ℝ≥0∞) *
          ∏ j : Fin m, (∫⁻ x, f j x ^ p' j * w' j x ∂μ) ^ (1 / p' j))
    {w : Fin m → X → ℝ≥0∞} (hw : IsMultilinearMuckenhoupt μ p q rMax w) :
    (∫⁻ x, F x ^ multilinearHarmonicExp p * multilinearWeight p w x ∂μ) ^
        (1 / multilinearHarmonicExp p) ≤
      (multilinearStepBound D p p' q rMax i₀ Φ
        (multilinearMuckenhouptConst μ p q rMax w).toNNReal : ℝ≥0∞) *
        ∏ j : Fin m, (∫⁻ x, f j x ^ p j * w j x ∂μ) ^ (1 / p j) := by
  let s := mS p q rMax i₀ / mα₀ p q rMax; let s' := mS p q rMax i₀ / mα₀ p' q rMax
  let r := mH p; let r' := mH p'; let κ := (mC μ p q rMax w).toNNReal
  let B : ℝ≥0 := muckenhouptMaximalBound
    (max κ 1 ^ max (mθ q rMax / mS p q rMax i₀) 0 * max D 1 ^ max (3 / mS p q rMax i₀) 0) s
    (max κ 1 ^ max (mθ q rMax / mα₀ p q rMax) 0) + 1
  obtain ⟨hr_lt_r', _, _, hs_gt, hs_lt_s', _⟩ := step_exp_props hpq hp'q hlt heq
  have hr_pos : 0 < r := hpq.pos_harmonicExp; have hr'_pos : 0 < r' := hp'q.pos_harmonicExp
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt
  have hrr'_pos : 0 < s * (r⁻¹ - r'⁻¹) :=
    mul_pos hs_pos (sub_pos.mpr (inv_strictAnti₀ hr_pos hr_lt_r'))
  obtain ⟨_, hball_G⟩ := sliceG_doubling_and_balls hD hball hpq i₀ hw
  obtain ⟨_, hu_const⟩ := sliceU_muckenhoupt hball hpq i₀ hw hball_G
  have hstep_K : ∀ {C_H : ℝ≥0} {w' : Fin m → X → ℝ≥0∞}, C_H ≤ 2 * B →
      IsMultilinearMuckenhoupt μ p' q rMax w' →
      mC μ p' q rMax w' ≤ ((C_H : ℝ≥0∞) ^ (s' - s) *
        muckenhouptConst (μ.withDensity (sliceG p q rMax i₀ w)) s (sliceU p q rMax i₀ w)) ^
          (mα₀ p' q rMax / mθ q rMax) * mC μ p q rMax w →
      (mC μ p' q rMax w').toNNReal ≤ multilinearStepConst D p p' q rMax i₀ κ :=
    fun hCH hw' hle ↦ by
      refine toNNReal_le_of_le_coe hw'.2.ne (hle.trans ?_)
      have hd : 0 ≤ s' - s := (sub_pos.mpr hs_lt_s').le
      have hαθ : 0 ≤ mα₀ p' q rMax / mθ q rMax := (div_pos hp'q.alphaZero_pos hpq.theta_pos).le
      rw [multilinearStepConst_def]; dsimp only [mC, κ, s, s', B] at hCH ⊢
      rw [max_eq_left hαθ, max_eq_left hd, ENNReal.coe_mul (_ ^ _),
        ENNReal.coe_rpow_of_nonneg _ hαθ, ENNReal.coe_mul ((2 * _) ^ _),
        ENNReal.coe_rpow_of_nonneg _ hd, ← ENNReal.coe_toNNReal hw.2.ne]
      exact mul_le_mul (ENNReal.rpow_le_rpow (mul_le_mul
        (ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr hCH) hd) hu_const zero_le zero_le) hαθ)
        (ENNReal.coe_le_coe.mpr (le_max_left _ 1)) zero_le zero_le
  have hRHS_eq : (multilinearStepBound D p p' q rMax i₀ Φ κ : ℝ≥0∞) =
      (4 : ℝ≥0∞) ^ (s * (r⁻¹ - r'⁻¹)) * (Φ (multilinearStepConst D p p' q rMax i₀ κ) : ℝ≥0∞) := by
    rw [multilinearStepBound_def]; dsimp only [s, r, r', mH, mS, mα₀, mα]
    rw [max_eq_left hrr'_pos.le, ENNReal.coe_mul ((4 : ℝ≥0) ^ _),
      ENNReal.coe_rpow_of_nonneg _ hrr'_pos.le, ENNReal.coe_ofNat]
  set I : Fin m → ℝ≥0∞ := fun j ↦ ∫⁻ x, f j x ^ p j * w j x ∂μ
  by_cases hzero_any : (∃ j : Fin m, I j = 0) ∨ Φ (multilinearStepConst D p p' q rMax i₀ κ) = 0
  · let H₀ : X → ℝ≥0∞ := fun _ ↦ (1 : ℝ≥0∞); let w'0 := perturbedW p p' q rMax i₀ w H₀
    have hH₀_p : ∀ᵐ x ∂μ, 0 < H₀ x ∧ H₀ x < ∞ := .of_forall fun _ ↦ ⟨one_pos, ENNReal.one_lt_top⟩
    have hH₀_A1 : IsMuckenhouptOneWith (1 : ℝ≥0) (μ.withDensity (sliceG p q rMax i₀ w)) H₀ :=
      isMuckenhouptOneWith_one_const (μ.withDensity (sliceG p q rMax i₀ w)) (1 : ℝ≥0∞)
    obtain ⟨hw'_wt, hw'_le0, hσ₀'_eq⟩ := perturbedW_const hball hpq hp'q hlt heq hw hball_G
      (aemeasurable_const : AEMeasurable H₀ μ) hH₀_p hH₀_A1
    obtain ⟨hF_hold, _⟩ := perturbedW_holder_and_norm hpq hp'q hlt heq hw
      (aemeasurable_const : AEMeasurable H₀ μ) hH₀_p hσ₀'_eq
      (perturbedW_coord_eq hpq hp'q hlt heq hw hH₀_p)
    have h1B : (1 : ℝ≥0) ≤ 2 * B :=
      by dsimp [B]; exact le_mul_of_one_le_of_le (by norm_num) le_add_self
    have hest := h_est w'0 hw'_wt
    have hprod0 : (Φ (mC μ p' q rMax w'0).toNNReal : ℝ≥0∞) *
        ∏ j : Fin m, (∫⁻ x, f j x ^ p' j * w'0 j x ∂μ) ^ (1 / p' j) = 0 := by
      rcases hzero_any with ⟨j, hj0⟩ | hΦ0
      · have hf0 : ∀ᵐ x ∂μ, f j x = 0 := by
          filter_upwards [(lintegral_eq_zero_iff' ((hf j).pow_const _ |>.mul (hw.1 j).1)).mp hj0,
            (hw.1 j).2] with x hx ⟨hw0, _⟩
          rcases mul_eq_zero.mp hx with hfp0 | hwj0
          · exact ((ENNReal.rpow_eq_zero_iff.mp hfp0).resolve_right
              fun h ↦ not_lt.mpr (hpq.pos_p j).le h.2).1
          · exact (hw0.ne' hwj0).elim
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
          rw [(lintegral_congr_ae (hf0.mono fun x hx ↦ by
            simp [hx, ENNReal.zero_rpow_of_pos (hp'q.pos_p j)])).trans lintegral_zero,
            ENNReal.zero_rpow_of_pos (one_div_pos.mpr (hp'q.pos_p j))]), mul_zero]
      · rw [nonpos_iff_eq_zero.mp ((hΦ (hstep_K h1B hw'_wt hw'_le0)).trans_eq hΦ0),
          ENNReal.coe_zero, zero_mul]
    rw [hprod0, nonpos_iff_eq_zero] at hest
    have hF0 := ((ENNReal.rpow_eq_zero_iff.mp hest).resolve_right
      fun h ↦ not_lt.mpr (one_div_pos.mpr hr'_pos).le h.2).1
    have h1 := hF_hold F
    dsimp only [mH, mW] at h1
    rw [hF0, ENNReal.zero_rpow_of_pos (div_pos hr_pos hr'_pos), zero_mul, nonpos_iff_eq_zero] at h1
    rw [h1, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr_pos)]; exact zero_le
  push Not at hzero_any; obtain ⟨hI_pos, hΦ_pos⟩ := hzero_any
  by_cases hI_top : I i₀ = ∞
  · rw [hRHS_eq, show ∏ j : Fin m, I j ^ (1 / p j) = ∞ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hI_top,
        ENNReal.top_rpow_of_pos (one_div_pos.mpr (hpq.pos_p i₀)), ENNReal.top_mul]
      exact Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ hI_pos j <|
        ((ENNReal.rpow_eq_zero_iff.mp h0).resolve_right
          fun h ↦ not_lt.mpr (one_div_pos.mpr (hpq.pos_p j)).le h.2).1,
      ENNReal.mul_top (mul_ne_zero (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
        (ENNReal.coe_ne_zero.mpr hΦ_pos))]
    exact le_top
  have hI₀0 : 0 < I i₀ := pos_iff_ne_zero.mpr (hI_pos i₀)
  have hI₀t : I i₀ < ∞ := lt_top_iff_ne_top.mpr hI_top
  have hfi₀_fin : ∀ᵐ x ∂μ, f i₀ x < ∞ := by
    filter_upwards [ae_lt_top' ((hf i₀).pow_const _ |>.mul (hw.1 i₀).1) hI_top, (hw.1 i₀).2]
      with x hfin ⟨hw0, _⟩
    dsimp only [Pi.mul_apply] at hfin; by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (hpq.pos_p i₀), ENNReal.top_mul hw0.ne'] at hfin
    exact lt_irrefl ∞ hfin
  let φ : X → ℝ≥0∞ := fun x ↦ ((I i₀)⁻¹ * (f i₀ x ^ p i₀ * w i₀ x * (mσ₀ p rMax w x)⁻¹)) ^ (1 / s)
  have hφ_int : ∫⁻ x, φ x ^ s * mσ₀ p rMax w x ∂μ ≤ 1 := by
    have hpt : (fun x ↦ φ x ^ s * mσ₀ p rMax w x) =ᵐ[μ]
        fun x ↦ (I i₀)⁻¹ * (f i₀ x ^ p i₀ * w i₀ x) :=
      (ae_pos_lt_top_multilinearSigmaZero (p := p) (rMax := rMax) fun j ↦ (hw.1 j).2).mono
        fun x ⟨h00, h0t⟩ ↦ by
          dsimp only [φ]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one,
            mul_assoc, mul_assoc, ENNReal.inv_mul_cancel h00.ne' h0t.ne, mul_one]
    rw [lintegral_congr_ae hpt, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hI₀0.ne'),
      ENNReal.inv_mul_cancel hI₀0.ne' hI₀t.ne]
  obtain ⟨H, hH_m, hH_pos, hH_A1, hφH, hH_int⟩ := slice_rubio_majorant hD hball hpq i₀ hw
    ((((((hf i₀).pow_const _).mul (hw.1 i₀).1).mul
      (aemeasurable_multilinearSigmaZero fun j ↦ (hw.1 j).1).inv).const_mul _).pow_const _) hφ_int
  let w' := perturbedW p p' q rMax i₀ w H
  obtain ⟨hw'_wt, hw'_le0, hσ₀'_eq⟩ :=
    perturbedW_const hball hpq hp'q hlt heq hw hball_G hH_m hH_pos hH_A1
  obtain ⟨hF_hold, hf_bnd⟩ := perturbedW_holder_and_norm hpq hp'q hlt heq hw hH_m hH_pos hσ₀'_eq
    (perturbedW_coord_eq hpq hp'q hlt heq hw hH_pos)
  have hfi₀_norm : (∫⁻ x, f i₀ x ^ p' i₀ * w' i₀ x ∂μ) ^ (1 / p' i₀) ≤ I i₀ ^ (1 / p i₀) := by
    have h1 := hf_bnd (f i₀) (I i₀) hI₀0 hI₀t hfi₀_fin (.of_forall hφH)
    have h2 : I i₀ ^ ((p' i₀ - p i₀) / p i₀) * I i₀ = I i₀ ^ (p' i₀ / p i₀) := by
      have hadd := (ENNReal.rpow_add (x := I i₀) ((p' i₀ - p i₀) / p i₀) 1 hI₀0.ne' hI₀t.ne).symm
      rw [ENNReal.rpow_one] at hadd; rw [hadd]; congr 1; field_simp [(hpq.pos_p i₀).ne']; ring
    rw [h2] at h1
    exact (ENNReal.rpow_le_rpow h1 (one_div_pos.mpr (hp'q.pos_p i₀)).le).trans_eq <| by
      rw [← ENNReal.rpow_mul, show p' i₀ / p i₀ * (1 / p' i₀) = 1 / p i₀ by
        field_simp [(hpq.pos_p i₀).ne', (hp'q.pos_p i₀).ne']]
  have hprod_le : ∏ j : Fin m, (∫⁻ x, f j x ^ p' j * w' j x ∂μ) ^ (1 / p' j) ≤
      ∏ j : Fin m, I j ^ (1 / p j) := Finset.prod_le_prod fun j _ ↦ by
    by_cases hj : j = i₀
    · exact hj ▸ hfi₀_norm
    · rw [heq j hj, show w' j = w j by ext x; simp [w', perturbedW, hj]]
  have hF_r : (∫⁻ x, F x ^ r * mW p w x ∂μ) ^ (1 / r) ≤
      (4 : ℝ≥0∞) ^ (s * (r⁻¹ - r'⁻¹)) * (∫⁻ x, F x ^ r' * mW p' w' x ∂μ) ^ (1 / r') := by
    have h1 := ENNReal.rpow_le_rpow (hF_hold F) (one_div_pos.mpr hr_pos).le
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hr_pos).le, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, show r / r' * (1 / r) = 1 / r' by field_simp [hr_pos.ne', hr'_pos.ne'],
      show (1 - r / r') * (1 / r) = r⁻¹ - r'⁻¹ by field_simp [hr_pos.ne', hr'_pos.ne']] at h1
    refine h1.trans ?_; rw [mul_comm]; refine mul_le_mul_left ?_ _
    exact (ENNReal.rpow_le_rpow hH_int (sub_pos.mpr (inv_strictAnti₀ hr_pos hr_lt_r')).le).trans_eq
      (by rw [← ENNReal.rpow_mul])
  rw [hRHS_eq, mul_assoc]
  exact hF_r.trans (mul_le_mul_right ((h_est w' hw'_wt).trans
    (mul_le_mul (ENNReal.coe_le_coe.mpr (hΦ (hstep_K le_rfl hw'_wt hw'_le0)))
      hprod_le zero_le zero_le)) _)

/-- **Full multilinear upward extrapolation theorem**: for any admissible multilinear exponent
tuples `(p, q, rMax)` and `(p', q, rMax)` with `∀ j, p j ≤ p' j` and any nondecreasing bound
`Φ : ℝ≥0 → ℝ≥0`, there exists a nondecreasing `Ψ : ℝ≥0 → ℝ≥0` (independent of `F`, `f`, and `w`)
transferring weighted multilinear estimates from `(p', q, rMax)` to `(p, q, rMax)`. -/
theorem multilinear_extrapolation_of_le {D : ℝ≥0} {μ : Measure X} [SigmaFinite μ]
    (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {ρ : ℝ}, 0 < ρ → 0 < μ (ball x ρ) ∧ μ (ball x ρ) < ∞)
    {p p' q : Fin m → ℝ} {rMax : ℝ} (hpq : IsMultilinearExponentTuple p q rMax)
    (hp'q : IsMultilinearExponentTuple p' q rMax) (hle : ∀ j : Fin m, p j ≤ p' j)
    {Φ : ℝ≥0 → ℝ≥0} (hΦ : Monotone Φ) :
    ∃ Ψ : ℝ≥0 → ℝ≥0, Monotone Ψ ∧
      ∀ (F : X → ℝ≥0∞) (f : Fin m → X → ℝ≥0∞), (∀ j : Fin m, AEMeasurable (f j) μ) →
        (∀ w' : Fin m → X → ℝ≥0∞, IsMultilinearMuckenhoupt μ p' q rMax w' →
          (∫⁻ x, F x ^ multilinearHarmonicExp p' * multilinearWeight p' w' x ∂μ) ^
              (1 / multilinearHarmonicExp p') ≤
            (Φ (multilinearMuckenhouptConst μ p' q rMax w').toNNReal : ℝ≥0∞) *
              ∏ j : Fin m, (∫⁻ x, f j x ^ p' j * w' j x ∂μ) ^ (1 / p' j)) →
        ∀ w : Fin m → X → ℝ≥0∞, IsMultilinearMuckenhoupt μ p q rMax w →
          (∫⁻ x, F x ^ multilinearHarmonicExp p * multilinearWeight p w x ∂μ) ^
              (1 / multilinearHarmonicExp p) ≤
            (Ψ (multilinearMuckenhouptConst μ p q rMax w).toNNReal : ℝ≥0∞) *
              ∏ j : Fin m, (∫⁻ x, f j x ^ p j * w j x ∂μ) ^ (1 / p j) := by
  let pStep : ℕ → Fin m → ℝ := fun k j ↦ if (j : ℕ) < k then p' j else p j
  let Est (p₀ : Fin m → ℝ) (Ψ : ℝ≥0 → ℝ≥0) (F : X → ℝ≥0∞) (f : Fin m → X → ℝ≥0∞) : Prop :=
    ∀ w : Fin m → X → ℝ≥0∞, IsMultilinearMuckenhoupt μ p₀ q rMax w →
      (∫⁻ x, F x ^ mH p₀ * mW p₀ w x ∂μ) ^ (1 / mH p₀) ≤
        (Ψ (mC μ p₀ q rMax w).toNNReal : ℝ≥0∞) *
          ∏ j : Fin m, (∫⁻ x, f j x ^ p₀ j * w j x ∂μ) ^ (1 / p₀ j)
  have hpStep : ∀ k : ℕ, IsMultilinearExponentTuple (pStep k) q rMax := fun k ↦
    ⟨hpq.pos_m, hpq.pos_rMax, fun j ↦ by
        dsimp [pStep]; split_ifs
        exacts [⟨hp'q.pos_q j, hp'q.q_lt_p j⟩, ⟨hpq.pos_q j, hpq.q_lt_p j⟩],
      (multilinearHarmonicExp_mono hpq.pos_m
        (fun j ↦ by dsimp [pStep]; split_ifs; exacts [hp'q.pos_p j, hpq.pos_p j])
        (fun j ↦ by dsimp [pStep]; split_ifs; exacts [le_rfl, hle j])).trans_lt
        hp'q.harmonicExp_lt_rMax⟩
  have hstep : ∀ d : ℕ, d ≤ m → ∃ Ψ : ℝ≥0 → ℝ≥0, Monotone Ψ ∧
      ∀ (F : X → ℝ≥0∞) (f : Fin m → X → ℝ≥0∞), (∀ j, AEMeasurable (f j) μ) →
        Est p' Φ F f → Est (pStep (m - d)) Ψ F f := by
    intro d; induction d with
    | zero =>
      intro _; rw [show pStep (m - 0) = p' by ext j; simp [pStep, j.isLt]]
      exact ⟨Φ, hΦ, fun _ _ _ hest ↦ hest⟩
    | succ d ih =>
      intro hd; obtain ⟨Ψ₀, hΨ₀, hEst₀⟩ := ih (Nat.le_of_succ_le hd)
      let k := m - (d + 1); have hk : k < m := Nat.sub_lt hpq.pos_m (Nat.succ_pos d)
      have hks : m - d = k + 1 := by omega
      let i₀ : Fin m := ⟨k, hk⟩
      have hceq : ∀ j : Fin m, j ≠ i₀ → pStep (k + 1) j = pStep k j := fun j hj ↦ by
        have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
        dsimp [pStep]; split_ifs <;> first | rfl | omega
      rcases eq_or_lt_of_le (hle i₀) with heq_i₀ | hlt_i₀
      · have hsame : pStep (k + 1) = pStep k := by
          ext j; by_cases hj : j = i₀
          · rw [hj]; simp [pStep, i₀, heq_i₀]
          · exact hceq j hj
        refine ⟨Ψ₀, hΨ₀, fun F f hf hest w hw ↦ ?_⟩
        rw [← hsame, ← hks] at hw ⊢; exact hEst₀ F f hf hest w hw
      · exact ⟨multilinearStepBound D (pStep k) (pStep (k + 1)) q rMax i₀ Ψ₀,
          multilinearStepBound_mono D (pStep k) (pStep (k + 1)) q rMax i₀ hΨ₀,
          fun F f hf hest w hw ↦ multilinear_extrapolation_step hD hball (hpStep k)
            (hpStep (k + 1)) (by simpa [pStep, i₀] using hlt_i₀) hceq hΨ₀ hf
            (fun w' hw' ↦ by rw [← hks] at hw' ⊢; exact hEst₀ F f hf hest w' hw') hw⟩
  obtain ⟨Ψ, hΨ, hEst⟩ := hstep m le_rfl
  rw [show pStep (m - m) = p by ext j; simp [pStep]] at hEst; exact ⟨Ψ, hΨ, hEst⟩

/-- **Multilinear upward extrapolation on `ℝ` with Lebesgue measure**: specialization of
`multilinear_extrapolation_of_le` to `(ℝ, volume)`. -/
theorem multilinear_extrapolation_of_le_real {p p' q : Fin m → ℝ} {rMax : ℝ}
    (hpq : IsMultilinearExponentTuple p q rMax) (hp'q : IsMultilinearExponentTuple p' q rMax)
    (hle : ∀ j : Fin m, p j ≤ p' j) {Φ : ℝ≥0 → ℝ≥0} (hΦ : Monotone Φ) :
    ∃ Ψ : ℝ≥0 → ℝ≥0, Monotone Ψ ∧
      ∀ (F : ℝ → ℝ≥0∞) (f : Fin m → ℝ → ℝ≥0∞), (∀ j : Fin m, AEMeasurable (f j) volume) →
        (∀ w' : Fin m → ℝ → ℝ≥0∞, IsMultilinearMuckenhoupt volume p' q rMax w' →
          (∫⁻ x, F x ^ multilinearHarmonicExp p' * multilinearWeight p' w' x ∂volume) ^
              (1 / multilinearHarmonicExp p') ≤
            (Φ (multilinearMuckenhouptConst volume p' q rMax w').toNNReal : ℝ≥0∞) *
              ∏ j : Fin m, (∫⁻ x, f j x ^ p' j * w' j x ∂volume) ^ (1 / p' j)) →
        ∀ w : Fin m → ℝ → ℝ≥0∞, IsMultilinearMuckenhoupt volume p q rMax w →
          (∫⁻ x, F x ^ multilinearHarmonicExp p * multilinearWeight p w x ∂volume) ^
              (1 / multilinearHarmonicExp p) ≤
            (Ψ (multilinearMuckenhouptConst volume p q rMax w).toNNReal : ℝ≥0∞) *
              ∏ j : Fin m, (∫⁻ x, f j x ^ p j * w j x ∂volume) ^ (1 / p j) :=
  multilinear_extrapolation_of_le isDoublingMeasureWith_two_volume_real
    (fun x ρ hρ ↦ by
      rw [Real.volume_ball]
      exact ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_lt_top⟩)
    hpq hp'q hle hΦ

end ExtrapolationTheorems

end MeasureTheory

end
