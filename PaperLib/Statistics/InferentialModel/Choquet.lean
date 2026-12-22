module

public import PaperLib.Statistics.InferentialModel.PossibilityTransform

/-!
# Possibilistic Choquet Integrals, Layer-Cake Representations, and Zadeh Change of Variables

This module defines the extended-real and real possibilistic Choquet integrals
(`possChoquetLIntegral` and `possChoquetIntegral`) on top of
`PaperLib.Statistics.InferentialModel.PossibilityTransform`:

1. **Extended-real Choquet integral and layer-cake formulas**: `possChoquetLIntegral`, strict vs.
   non-strict $\alpha$-cut identity `possChoquetLIntegral_eq_lintegral_le`, Tonelli–Cavalieri
   horizontal representations `possChoquetLIntegral_eq_lintegral_possUpperProb_lt` and
   `possChoquetLIntegral_eq_lintegral_possUpperProb_le`, indicator evaluation, monotonicity,
   positive homogeneity, pointwise Markov lower bound `ofReal_mul_le_possChoquetLIntegral`, and
   Zadeh extension change of variables `possChoquetLIntegral_extContour`.
2. **Real-valued Choquet integral**: `possChoquetIntegral` and its strict/non-strict Lebesgue and
   `0..1` interval integral formulas (`possChoquetIntegral_eq_integral_sSup`,
   `possChoquetIntegral_eq_integral_sSup_le`, `possChoquetIntegral_eq_intervalIntegral_sSup_le`).

## Main declarations

- `ProbabilityTheory.possChoquetLIntegral`,
  `ProbabilityTheory.possChoquetLIntegral_eq_lintegral_le`,
  `ProbabilityTheory.possChoquetLIntegral_eq_lintegral_possUpperProb_lt`,
  `ProbabilityTheory.possChoquetLIntegral_eq_lintegral_possUpperProb_le`,
  `ProbabilityTheory.possChoquetLIntegral_indicator_one`,
  `ProbabilityTheory.ofReal_mul_le_possChoquetLIntegral`,
  `ProbabilityTheory.possChoquetLIntegral_extContour`.
- `ProbabilityTheory.possChoquetIntegral`,
  `ProbabilityTheory.possChoquetIntegral_eq_integral_sSup`,
  `ProbabilityTheory.possChoquetIntegral_eq_integral_sSup_le`,
  `ProbabilityTheory.possChoquetIntegral_eq_intervalIntegral_sSup_le`,
  `ProbabilityTheory.exists_nontrivial_possChoquetLIntegral_bool`.

## References

* Ryan Martin, *Regularized e-processes: anytime valid inference with knowledge-based efficiency
  gains*, arXiv:2410.01427 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section PossibilisticChoquetIntegral

/-- **Possibilistic Choquet lower-Lebesgue integral**
$\mathcal{C}_q(g) = \int_{(0, 1)} \sup_{\theta : s < q(\theta)} g(\theta)\, ds$ of a nonnegative
extended-real observable `g : Θ → ℝ≥0∞` with respect to `q : Θ → ℝ`. -/
noncomputable def possChoquetLIntegral {Θ : Type*} (q : Θ → ℝ) (g : Θ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ s in Ioo (0 : ℝ) 1, ⨆ θ ∈ {θ | s < q θ}, g θ

/-- Function-level unfolding of `ProbabilityTheory.possChoquetLIntegral`. -/
theorem possChoquetLIntegral_def {Θ : Type*} (q : Θ → ℝ) :
    possChoquetLIntegral q = fun g : Θ → ℝ≥0∞ ↦ ∫⁻ s in Ioo (0 : ℝ) 1, ⨆ θ ∈ {θ | s < q θ}, g θ :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.possChoquetLIntegral`. -/
@[simp, grind =] theorem possChoquetLIntegral_apply {Θ : Type*} (q : Θ → ℝ) (g : Θ → ℝ≥0∞) :
    possChoquetLIntegral q g = ∫⁻ s in Ioo (0 : ℝ) 1, ⨆ θ ∈ {θ | s < q θ}, g θ := rfl

private theorem ae_eq_of_le_of_strict_antitone {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [SecondCountableTopology α] {s : Set ℝ} (hs : MeasurableSet s)
    {F_lt F_le : ℝ → α} (hle : ∀ x ∈ s, F_lt x ≤ F_le x)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x < y → F_le y ≤ F_lt x) :
    F_lt =ᵐ[volume.restrict s] F_le := by
  have hcnt : {x ∈ s | F_lt x ≠ F_le x}.Countable := by
    refine (countable_image_gt_image_Ioi_within s F_le).mono ?_
    rintro x ⟨hxs, hne⟩
    exact ⟨hxs, F_lt x, lt_of_le_of_ne (hle x hxs) hne, fun y hys hxy ↦ hsep x hxs y hys hxy⟩
  rw [EventuallyEq, ae_restrict_iff' hs, ae_iff]
  have heq : {x : ℝ | ¬ (x ∈ s → F_lt x = F_le x)} = {x ∈ s | F_lt x ≠ F_le x} := by ext x; simp
  rw [heq]; exact hcnt.measure_zero volume

/-- **Strict vs. non-strict $\alpha$-cut identity**: for any contour `q : Θ → ℝ` and
`g : Θ → ℝ≥0∞`, replacing strict cuts `{θ | s < q θ}` by non-strict cuts `{θ | s ≤ q θ}` leaves
the possibilistic Choquet integral unchanged. -/
theorem possChoquetLIntegral_eq_lintegral_le {Θ : Type*} (q : Θ → ℝ) (g : Θ → ℝ≥0∞) :
    possChoquetLIntegral q g = ∫⁻ s in Ioo (0 : ℝ) 1, ⨆ θ ∈ {θ | s ≤ q θ}, g θ := by
  rw [possChoquetLIntegral_apply]
  refine lintegral_congr_ae (ae_eq_of_le_of_strict_antitone measurableSet_Ioo ?_ ?_)
  · intro x _; exact iSup_le fun θ ↦ iSup_le fun (hlt : x < q θ) ↦
      le_iSup_of_le θ (le_iSup_of_le hlt.le le_rfl)
  · intro x _ y _ hxy
    exact iSup_le fun θ ↦ iSup_le fun (hle : y ≤ q θ) ↦
      le_iSup_of_le θ (le_iSup_of_le (lt_of_lt_of_le hxy hle) le_rfl)

private theorem antitone_possSup {Θ : Type*} (q : Θ → ℝ) (g : Θ → ℝ≥0∞) :
    Antitone (fun s : ℝ ↦ ⨆ θ ∈ {θ | s < q θ}, g θ) := fun _ _ hle ↦
  iSup_le fun θ ↦ iSup_le fun hlt ↦ le_iSup_of_le θ (le_iSup_of_le (lt_of_le_of_lt hle hlt) le_rfl)

private theorem volume_restrict_Ioi_setOf_ofReal_lt (a : ℝ≥0∞) :
    volume.restrict (Ioi (0 : ℝ)) {t : ℝ | ENNReal.ofReal t < a} = a := by
  rw [Measure.restrict_apply (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  · have hset : {t : ℝ | ENNReal.ofReal t < a} ∩ Ioi 0 = Ioo 0 a.toReal := by
      ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
      exact ⟨fun ⟨ht, h0⟩ ↦ ⟨h0, (ENNReal.ofReal_lt_iff_lt_toReal h0.le ha).mp ht⟩,
        fun ⟨h0, ht⟩ ↦ ⟨(ENNReal.ofReal_lt_iff_lt_toReal h0.le ha).mpr ht, h0⟩⟩
    rw [hset, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ha]

private theorem volume_restrict_Ioo_setOf_lt (r : ℝ) (hr1 : r ≤ 1) :
    volume.restrict (Ioo (0 : ℝ) 1) {s : ℝ | s < r} = ENNReal.ofReal r := by
  rw [show ({s : ℝ | s < r} : Set ℝ) = Iio r from rfl, Measure.restrict_apply measurableSet_Iio]
  have hset : Iio r ∩ Ioo (0 : ℝ) 1 = Ioo 0 r := by
    ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun ⟨hsr, hs0, _⟩ ↦ ⟨hs0, hsr⟩, fun ⟨hs0, hsr⟩ ↦ ⟨hsr, hs0, hsr.trans_le hr1⟩⟩
  rw [hset, Real.volume_Ioo, sub_zero]

private theorem volume_restrict_Ioo_setOf_lt_possUpperProb {Θ : Type*} {q : Θ → ℝ}
    (hq : IsSubPossibilityContour q) (H : Set Θ) :
    volume.restrict (Ioo (0 : ℝ) 1) {s : ℝ | ∃ θ ∈ H, s < q θ} =
      ENNReal.ofReal (possUpperProb q H) := by
  have hcongr :
      ({s : ℝ | ∃ θ ∈ H, s < q θ} ∩ Ioo (0 : ℝ) 1) =
        ({s : ℝ | s < possUpperProb q H} ∩ Ioo (0 : ℝ) 1) := by
    ext s; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    exact and_congr_left fun hs ↦ (lt_possUpperProb_iff hq hs.1.le).symm
  rw [Measure.restrict_apply' measurableSet_Ioo, hcongr,
    ← Measure.restrict_apply' measurableSet_Ioo,
    volume_restrict_Ioo_setOf_lt (possUpperProb q H) (possUpperProb_le_one hq H)]

/-- **Layer-cake / Tonelli representation (strict cut)**: for any sub-possibility contour `q` and
`g : Θ → ℝ≥0∞`, `possChoquetLIntegral q g =
∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (possUpperProb q {θ | ENNReal.ofReal t < g θ})`. -/
theorem possChoquetLIntegral_eq_lintegral_possUpperProb_lt {Θ : Type*} {q : Θ → ℝ}
    (hq : IsSubPossibilityContour q) (g : Θ → ℝ≥0∞) :
    possChoquetLIntegral q g =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (possUpperProb q {θ | ENNReal.ofReal t < g θ}) := by
  let F : ℝ → ℝ≥0∞ := fun s ↦ ⨆ θ ∈ {θ | s < q θ}, g θ
  have hF_meas : Measurable F := (antitone_possSup q g).measurable
  let P : Set (ℝ × ℝ) := {p | ENNReal.ofReal p.2 < F p.1}
  have hP_meas : MeasurableSet P :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hF_meas.comp measurable_fst)
  have hleft :
      possChoquetLIntegral q g =
        ∫⁻ s in Ioo (0 : ℝ) 1,
          ∫⁻ t in Ioi (0 : ℝ), P.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, t) := by
    rw [possChoquetLIntegral_apply]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    have hfun : (fun t ↦ P.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, t)) =
        {t : ℝ | ENNReal.ofReal t < F s}.indicator 1 := by ext t; simp [P, indicator_apply]
    rw [hfun, lintegral_indicator_one (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      volume_restrict_Ioi_setOf_ofReal_lt]
  have hswap :
      (∫⁻ s in Ioo (0 : ℝ) 1,
          ∫⁻ t in Ioi (0 : ℝ), P.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, t)) =
        ∫⁻ t in Ioi (0 : ℝ),
          ∫⁻ s in Ioo (0 : ℝ) 1, P.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, t) :=
    lintegral_lintegral_swap (measurable_const.indicator hP_meas).aemeasurable
  rw [hleft, hswap]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hiff : ∀ s : ℝ, ENNReal.ofReal t < F s ↔ ∃ θ ∈ {θ | ENNReal.ofReal t < g θ}, s < q θ := by
    intro s; simp only [F, lt_iSup_iff, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨θ, hsq, htg⟩ ↦ ⟨θ, htg, hsq⟩, fun ⟨θ, htg, hsq⟩ ↦ ⟨θ, hsq, htg⟩⟩
  have hfun : (fun s ↦ P.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, t)) =
      {s : ℝ | ∃ θ ∈ {θ | ENNReal.ofReal t < g θ}, s < q θ}.indicator 1 := by
    classical
    ext s; simp only [P, indicator_apply, mem_ofPred_eq]
    exact if_congr (hiff s) rfl rfl
  have hmeas_cut : MeasurableSet {s : ℝ | ∃ θ ∈ {θ | ENNReal.ofReal t < g θ}, s < q θ} := by
    have heq : {s : ℝ | ∃ θ ∈ {θ | ENNReal.ofReal t < g θ}, s < q θ} =
        {s : ℝ | ENNReal.ofReal t < F s} := by ext s; exact (hiff s).symm
    rw [heq]; exact measurableSet_lt measurable_const hF_meas
  rw [hfun, lintegral_indicator_one hmeas_cut, volume_restrict_Ioo_setOf_lt_possUpperProb hq]

/-- **Layer-cake / Tonelli representation (non-strict cut)**: for any sub-possibility contour `q`
and `g : Θ → ℝ≥0∞`, `possChoquetLIntegral q g =
∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (possUpperProb q {θ | ENNReal.ofReal t ≤ g θ})`. -/
theorem possChoquetLIntegral_eq_lintegral_possUpperProb_le {Θ : Type*} {q : Θ → ℝ}
    (hq : IsSubPossibilityContour q) (g : Θ → ℝ≥0∞) :
    possChoquetLIntegral q g =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (possUpperProb q {θ | ENNReal.ofReal t ≤ g θ}) := by
  rw [possChoquetLIntegral_eq_lintegral_possUpperProb_lt hq g]
  refine lintegral_congr_ae (ae_eq_of_le_of_strict_antitone measurableSet_Ioi ?_ ?_)
  · intro t _; exact ENNReal.ofReal_le_ofReal
      (possUpperProb_mono hq fun _ (hθ : ENNReal.ofReal t < g _) ↦ hθ.le)
  · intro x hx y _ hxy
    refine ENNReal.ofReal_le_ofReal (possUpperProb_mono hq fun θ (hθ : ENNReal.ofReal y ≤ g θ) ↦ ?_)
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (lt_trans (mem_Ioi.mp hx) hxy)).mpr hxy) hθ

/-- **Indicator evaluation**: for any sub-possibility contour `q` and subset `H : Set Θ`,
`possChoquetLIntegral q (H.indicator 1) = ENNReal.ofReal (possUpperProb q H)`. -/
theorem possChoquetLIntegral_indicator_one {Θ : Type*} {q : Θ → ℝ}
    (hq : IsSubPossibilityContour q) (H : Set Θ) :
    possChoquetLIntegral q (H.indicator 1) = ENNReal.ofReal (possUpperProb q H) := by
  rw [possChoquetLIntegral_eq_lintegral_possUpperProb_lt hq]
  have h1 : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (possUpperProb q {θ | ENNReal.ofReal t < H.indicator 1 θ}) =
        if t < 1 then ENNReal.ofReal (possUpperProb q H) else 0 := by
    intro t _
    by_cases ht1 : t < 1
    · simp only [ht1, ↓reduceIte]
      congr 2; ext θ; by_cases hθ : θ ∈ H <;> simp [hθ, ENNReal.ofReal_lt_one.mpr ht1]
    · simp only [ht1, ↓reduceIte]
      have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t :=
        ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (not_lt.mp ht1)
      have hempty : {θ | ENNReal.ofReal t < H.indicator 1 θ} = ∅ := by
        ext θ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        by_cases hθ : θ ∈ H
        · simpa [hθ] using hle
        · simp [hθ]
      rw [hempty, possUpperProb_empty, ENNReal.ofReal_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1]
  have hfun : (fun t : ℝ ↦ if t < 1 then ENNReal.ofReal (possUpperProb q H) else 0) =
      (Iio (1 : ℝ)).indicator (fun _ ↦ ENNReal.ofReal (possUpperProb q H)) := by
    ext t; simp [indicator_apply]
  rw [hfun, setLIntegral_indicator measurableSet_Iio, setLIntegral_const,
    Iio_inter_Ioi, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

/-- **Fundamental Pointwise Markov Lower Bound**: for any sub-possibility contour `q`, observable
`g : Θ → ℝ≥0∞`, and `θ₀ : Θ`, `ENNReal.ofReal (q θ₀) * g θ₀ ≤ possChoquetLIntegral q g`. -/
theorem ofReal_mul_le_possChoquetLIntegral {Θ : Type*} {q : Θ → ℝ}
    (hq : IsSubPossibilityContour q) (g : Θ → ℝ≥0∞) (θ₀ : Θ) :
    ENNReal.ofReal (q θ₀) * g θ₀ ≤ possChoquetLIntegral q g := by
  rw [possChoquetLIntegral_apply]
  calc ENNReal.ofReal (q θ₀) * g θ₀
      = g θ₀ * ENNReal.ofReal (q θ₀) := mul_comm _ _
    _ = g θ₀ * volume.restrict (Ioo (0 : ℝ) 1) {s : ℝ | s < q θ₀} := by
        rw [volume_restrict_Ioo_setOf_lt (q θ₀) (hq.le_one θ₀)]
    _ = ∫⁻ s in Ioo (0 : ℝ) 1, (Iio (q θ₀)).indicator (fun _ ↦ g θ₀) s := by
        rw [lintegral_indicator_const measurableSet_Iio]; rfl
    _ ≤ ∫⁻ s in Ioo (0 : ℝ) 1, ⨆ θ ∈ {θ | s < q θ}, g θ := by
        refine lintegral_mono fun s ↦ ?_
        by_cases hs : s < q θ₀
        · rw [indicator_of_mem hs]; exact le_iSup_of_le θ₀ (le_iSup_of_le hs le_rfl)
        · rw [indicator_of_notMem hs]; exact bot_le

/-- Monotonicity of `possChoquetLIntegral q` in the observable `g`. -/
theorem possChoquetLIntegral_mono {Θ : Type*} (q : Θ → ℝ) {g₁ g₂ : Θ → ℝ≥0∞} (hle : g₁ ≤ g₂) :
    possChoquetLIntegral q g₁ ≤ possChoquetLIntegral q g₂ :=
  lintegral_mono fun _ ↦ iSup_mono fun θ ↦ iSup_mono fun _ ↦ hle θ

/-- Positive homogeneity of `possChoquetLIntegral q` over `ℝ≥0∞`. -/
theorem possChoquetLIntegral_const_mul {Θ : Type*} (q : Θ → ℝ) (c : ℝ≥0∞) (g : Θ → ℝ≥0∞) :
    possChoquetLIntegral q (fun θ ↦ c * g θ) = c * possChoquetLIntegral q g := by
  rw [possChoquetLIntegral_apply, possChoquetLIntegral_apply,
    ← lintegral_const_mul c (antitone_possSup q g).measurable]
  exact setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp only [ENNReal.mul_iSup]

/-- **Zadeh extension change of variables**: `possChoquetLIntegral (extContour h q) g =
possChoquetLIntegral q (g ∘ h)`. -/
theorem possChoquetLIntegral_extContour {Θ Δ : Type*} {q : Θ → ℝ}
    (hq : IsSubPossibilityContour q) (h : Θ → Δ) (g : Δ → ℝ≥0∞) :
    possChoquetLIntegral (extContour h q) g = possChoquetLIntegral q (g ∘ h) := by
  rw [possChoquetLIntegral_eq_lintegral_possUpperProb_lt (isSubPossibilityContour_extContour hq h),
    possChoquetLIntegral_eq_lintegral_possUpperProb_lt hq]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [possUpperProb_extContour hq h]; rfl


/-- **Possibilistic Choquet real integral**
$\mathcal{C}_q^{\mathbb{R}}(g) =
(\mathcal{C}_q(\theta \mapsto \mathrm{ofReal}(g(\theta))))^{\mathrm{toReal}}$. -/
noncomputable def possChoquetIntegral {Θ : Type*} (q : Θ → ℝ) (g : Θ → ℝ) : ℝ :=
  (possChoquetLIntegral q (fun θ ↦ ENNReal.ofReal (g θ))).toReal

/-- Definitional unfolding of `ProbabilityTheory.possChoquetIntegral`. -/
theorem possChoquetIntegral_def {Θ : Type*} (q : Θ → ℝ) :
    possChoquetIntegral q = fun g : Θ → ℝ ↦
      (possChoquetLIntegral q (fun θ ↦ ENNReal.ofReal (g θ))).toReal := rfl

/-- Pointwise evaluation of `ProbabilityTheory.possChoquetIntegral`. -/
@[simp, grind =] theorem possChoquetIntegral_apply {Θ : Type*} (q : Θ → ℝ) (g : Θ → ℝ) :
    possChoquetIntegral q g = (possChoquetLIntegral q (fun θ ↦ ENNReal.ofReal (g θ))).toReal := rfl

/-- Evaluation of `possChoquetIntegral q g` as the Lebesgue integral over `(0, 1)` of
`sSup` cuts when `0 ≤ g` and `BddAbove (Set.range g)`. -/
theorem possChoquetIntegral_eq_integral_sSup {Θ : Type*} {q : Θ → ℝ}
    (hq : IsNormalPossibilityContour q) {g : Θ → ℝ} (hg_nn : ∀ θ, 0 ≤ g θ)
    (hg_bdd : BddAbove (range g)) :
    possChoquetIntegral q g =
      ∫ s in Ioo (0 : ℝ) 1,
        by classical exact if {θ | s < q θ}.Nonempty then sSup (g '' {θ | s < q θ}) else 0 := by
  classical
  rw [possChoquetIntegral_apply, possChoquetLIntegral_apply]
  obtain ⟨M, hM⟩ := hg_bdd
  let φ : ℝ → ℝ := fun s ↦ if {θ | s < q θ}.Nonempty then sSup (g '' {θ | s < q θ}) else 0
  have hφ_nn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ φ s := fun s hs ↦ by
    have hne : {θ | s < q θ}.Nonempty := hq.exists_gt hs.2
    simp only [φ, hne, ↓reduceIte]; obtain ⟨θ, hθ⟩ := hne
    exact (hg_nn θ).trans (le_csSup ⟨M, by rintro _ ⟨θ', _, rfl⟩; exact hM (mem_range_self θ')⟩
      (mem_image_of_mem g hθ))
  have h_uicc : AntitoneOn φ (Icc (0 : ℝ) 1) := by
    intro s₁ hs₁ s₂ hs₂ hsle
    by_cases hs₂1 : s₂ < 1
    · have hne₁ : {θ | s₁ < q θ}.Nonempty := hq.exists_gt (lt_of_le_of_lt hsle hs₂1)
      have hne₂ : {θ | s₂ < q θ}.Nonempty := hq.exists_gt hs₂1
      simp only [φ, hne₁, ↓reduceIte, hne₂]
      refine csSup_le (hne₂.image g) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      exact le_csSup ⟨M, by rintro _ ⟨θ', _, rfl⟩; exact hM (mem_range_self θ')⟩
        (mem_image_of_mem g (lt_of_le_of_lt hsle hθ))
    · have hempty : ¬ {θ | s₂ < q θ}.Nonempty := fun ⟨θ, hθ⟩ ↦
        not_le_of_gt ((le_antisymm hs₂.2 (not_lt.mp hs₂1)) ▸ hθ) (hq.le_one θ)
      simp only [φ, hempty, ↓reduceIte]
      by_cases hne₁ : {θ | s₁ < q θ}.Nonempty
      · simp only [hne₁, ↓reduceIte]; obtain ⟨θ, hθ⟩ := hne₁
        exact (hg_nn θ).trans (le_csSup ⟨M, by rintro _ ⟨θ', _, rfl⟩; exact hM (mem_range_self θ')⟩
          (mem_image_of_mem g hθ))
      · simp [hne₁]
  have hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1) :=
    (h_uicc.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h_eq : ∀ s ∈ Ioo (0 : ℝ) 1,
      (⨆ θ ∈ {θ | s < q θ}, ENNReal.ofReal (g θ)) = ENNReal.ofReal (φ s) := fun s hs ↦ by
    have hne : {θ | s < q θ}.Nonempty := hq.exists_gt hs.2; simp only [φ, hne, ↓reduceIte]
    have hlt_top : (⨆ θ ∈ {θ | s < q θ}, ENNReal.ofReal (g θ)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (iSup₂_le fun θ _ ↦ ENNReal.ofReal_le_ofReal (hM (mem_range_self θ)))
        ENNReal.ofReal_lt_top)
    apply le_antisymm
    · exact iSup₂_le fun θ hθ ↦ ENNReal.ofReal_le_ofReal
        (le_csSup ⟨M, by rintro _ ⟨θ', _, rfl⟩; exact hM (mem_range_self θ')⟩
          (mem_image_of_mem g hθ))
    · rw [ENNReal.ofReal_le_iff_le_toReal hlt_top]
      refine csSup_le (hne.image g) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      rw [← ENNReal.toReal_ofReal (hg_nn θ)]
      exact ENNReal.toReal_mono hlt_top (le_iSup_of_le θ (le_iSup_of_le hθ le_rfl))
  rw [setLIntegral_congr_fun measurableSet_Ioo h_eq]
  exact (integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hφ_nn))
    hφ_int.aestronglyMeasurable).symm

/-- Evaluation of `possChoquetIntegral q g` as the Lebesgue integral over `(0, 1)` of non-strict
`sSup` cuts `sSup (g '' {θ | s ≤ q θ})` when `0 ≤ g` and `BddAbove (Set.range g)`. -/
theorem possChoquetIntegral_eq_integral_sSup_le {Θ : Type*} {q : Θ → ℝ}
    (hq : IsNormalPossibilityContour q) {g : Θ → ℝ} (hg_nn : ∀ θ, 0 ≤ g θ)
    (hg_bdd : BddAbove (range g)) :
    possChoquetIntegral q g = ∫ s in Ioo (0 : ℝ) 1, sSup (g '' {θ | s ≤ q θ}) := by
  rw [possChoquetIntegral_eq_integral_sSup hq hg_nn hg_bdd]
  obtain ⟨M, hM⟩ := hg_bdd
  have hbdd : ∀ A : Set Θ, BddAbove (g '' A) :=
    fun A ↦ ⟨M, by rintro _ ⟨θ, _, rfl⟩; exact hM (mem_range_self θ)⟩
  have h_if : (fun s : ℝ ↦
      by classical exact if {θ | s < q θ}.Nonempty then sSup (g '' {θ | s < q θ}) else 0) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] fun s ↦ sSup (g '' {θ | s < q θ}) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact ae_of_all _ fun s hs ↦ by
      classical
      have hne : {θ | s < q θ}.Nonempty := hq.exists_gt hs.2
      simp only [hne, ↓reduceIte]
  have h_cut : (fun s : ℝ ↦ sSup (g '' {θ | s < q θ})) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun s ↦ sSup (g '' {θ | s ≤ q θ}) := by
    refine ae_eq_of_le_of_strict_antitone measurableSet_Ioo (fun s hs ↦ ?_) (fun x _ y hy hxy ↦ ?_)
    · have hne : {θ | s < q θ}.Nonempty := hq.exists_gt hs.2
      exact csSup_le_csSup (hbdd _) (hne.image g) (image_mono fun _ (h : s < q _) ↦ h.le)
    · obtain ⟨θ, hθ⟩ := hq.exists_gt hy.2
      have hne : {θ | y ≤ q θ}.Nonempty := ⟨θ, hθ.le⟩
      exact csSup_le_csSup (hbdd _) (hne.image g)
        (image_mono fun _ (h : y ≤ q _) ↦ lt_of_lt_of_le hxy h)
  exact integral_congr_ae (h_if.trans h_cut)

/-- Evaluation of `possChoquetIntegral q g` as the interval integral over `0..1` of non-strict
`sSup` cuts `sSup (g '' {θ | s ≤ q θ})` when `0 ≤ g` and `BddAbove (Set.range g)`. -/
theorem possChoquetIntegral_eq_intervalIntegral_sSup_le {Θ : Type*} {q : Θ → ℝ}
    (hq : IsNormalPossibilityContour q) {g : Θ → ℝ} (hg_nn : ∀ θ, 0 ≤ g θ)
    (hg_bdd : BddAbove (range g)) :
    possChoquetIntegral q g = ∫ s in (0 : ℝ)..1, sSup (g '' {θ | s ≤ q θ}) := by
  rw [possChoquetIntegral_eq_integral_sSup_le hq hg_nn hg_bdd,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]


/-- Non-vacuity witness evaluating `possChoquetLIntegral` on a non-constant observable on `Bool`. -/
theorem exists_nontrivial_possChoquetLIntegral_bool :
    ∃ (q : Bool → ℝ) (g : Bool → ℝ≥0∞), IsNormalPossibilityContour q ∧ g true ≠ g false ∧
      possChoquetLIntegral q g = ENNReal.ofReal (1 / 2) := by
  let q : Bool → ℝ := fun b ↦ if b then 1 else 1 / 2
  have hq : IsNormalPossibilityContour q :=
    isNormalPossibilityContour_of_eq_one (fun b ↦ by cases b <;> norm_num [q])
      (θ₀ := true) (by norm_num [q])
  refine ⟨q, ({false} : Set Bool).indicator 1, hq, by simp, ?_⟩
  rw [possChoquetLIntegral_indicator_one hq.1, possUpperProb_singleton]; norm_num [q]

end PossibilisticChoquetIntegral

end ProbabilityTheory
