module

public import PaperLib.MeasureTheory.Function.CalderonNormability
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.MeasureTheory.Function.Basic
import PaperLib.MeasureTheory.Function.LorentzDecomposition
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Banach Space Structure on Lorentz Spaces

For `(α, μ)`, a normed space `E` over `𝕜`, and exponents `1 < p ≤ ∞`, `1 ≤ q ≤ ∞`,
`eMaximalLorentzNorm f p q μ` equips `MeasureTheory.Lorentz E p q μ` (the quotient of `μ`-a.e.
equivalence classes of `MemLorentz` functions) with a Banach space structure whenever `E` is
complete.

## Main declarations
* `MeasureTheory.eLorentzNorm_mono_ae`, `MeasureTheory.eMaximalLorentzNorm_mono_ae`,
  `MeasureTheory.eMaximalLorentzNorm_neg`, `MeasureTheory.eMaximalLorentzNorm_const_smul`,
  `MeasureTheory.measure_enorm_pos_eq_zero_iff`, `MeasureTheory.eLorentzNorm_eq_zero_iff`,
  `MeasureTheory.eMaximalLorentzNorm_eq_zero_iff`: monotonicity, homogeneity, nullity.
* `MeasureTheory.eLorentzNorm_comp_le_of_map_le_smul`,
  `MeasureTheory.eMaximalLorentzNorm_comp_le_of_map_le_smul`,
  `MeasureTheory.MemLorentz.comp_of_map_le_smul`: pushforward-dominated precomposition bounds.
* `MeasureTheory.Lorentz`, `MeasureTheory.Lorentz_def`, `MeasureTheory.MemLorentz.toLorentz`,
  `MeasureTheory.Lorentz.instNormedAddCommGroup`, `MeasureTheory.Lorentz.instNormedSpace`,
  `MeasureTheory.Lorentz.instCompleteSpace`, `MeasureTheory.Lorentz.norm_eq_zero_iff_ae_eq_zero`,
  `MeasureTheory.Lorentz.norm_eq_zero_iff_eLorentzNorm_eq_zero`,
  `MeasureTheory.Lorentz.norm_eq_zero_iff_measure_enorm_pos_eq_zero`: Lorentz Banach space.
* `MeasureTheory.Lorentz.equivLp`, `MeasureTheory.Lorentz.indicatorConst`,
  `MeasureTheory.Lorentz.mulCLM`, `MeasureTheory.Lorentz.compOfMapLeSmul`,
  `MeasureTheory.Lorentz.exists_nontrivial_banach_witness`: `Lp` equivalence, indicators,
  multiplication and precomposition operators, and witness.

## References

* Gopal Datt, Daljeet Singh Bajaj, *Ascent and Descent of Weighted Composition Operators on
  Lorentz spaces*, arXiv:2404.16491 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section ExtendedNormHelpers
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

private lemma eLorentzNorm_eq_rearr {E : Type*} [ENorm E] (f : α → E) (p q : ℝ≥0∞)
    (μ : Measure α) :
    eLorentzNorm f p q μ = lorentzRearrFunctional (μ.decreasingRearrangement (‖f ·‖ₑ)) p q := by
  rw [eLorentzNorm_def, lorentzRearrFunctional_def]

private lemma eMaximalLorentzNorm_eq_rearr {E : Type*} [ENorm E] (f : α → E) (p q : ℝ≥0∞)
    (μ : Measure α) : eMaximalLorentzNorm f p q μ =
      lorentzRearrFunctional (μ.maximalRearrangement (‖f ·‖ₑ)) p q := by
  rw [eMaximalLorentzNorm_def, lorentzRearrFunctional_def]

/-- Almost-everywhere monotonicity of `MeasureTheory.eLorentzNorm`. -/
theorem eLorentzNorm_mono_ae {E F : Type*} [ENorm E] [ENorm F] {f : α → E} {g : α → F}
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) (p q : ℝ≥0∞) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ := by
  rw [eLorentzNorm_eq_rearr, eLorentzNorm_eq_rearr]
  exact lorentzRearrFunctional_mono (μ.decreasingRearrangement_mono_ae h) p q

/-- Almost-everywhere monotonicity of `MeasureTheory.eMaximalLorentzNorm`. -/
theorem eMaximalLorentzNorm_mono_ae {E F : Type*} [ENorm E] [ENorm F] {f : α → E} {g : α → F}
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) (p q : ℝ≥0∞) :
    eMaximalLorentzNorm f p q μ ≤ eMaximalLorentzNorm g p q μ := by
  rw [eMaximalLorentzNorm_eq_rearr, eMaximalLorentzNorm_eq_rearr]
  exact lorentzRearrFunctional_mono (μ.maximalRearrangement_mono_ae h) p q

/-- Negation invariance of the Calderón maximal Lorentz functional. -/
@[simp, grind =] theorem eMaximalLorentzNorm_neg {E : Type*} [SeminormedAddCommGroup E]
    (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eMaximalLorentzNorm (-f) p q μ = eMaximalLorentzNorm f p q μ :=
  (equimeasurableENorm_iff.2 fun _ ↦ by simp).eMaximalLorentzNorm_eq p q

private lemma eMaximalLorentzNorm_const_mul_ennreal (f : α → ℝ≥0∞) (a p q : ℝ≥0∞) (μ : Measure α) :
    eMaximalLorentzNorm (fun x ↦ a * f x) p q μ = a * eMaximalLorentzNorm f p q μ := by
  have hmax : μ.maximalRearrangement (‖(fun x ↦ a * f x) ·‖ₑ) =
      fun s ↦ a * μ.maximalRearrangement (‖f ·‖ₑ) s := by
    ext s; simpa using μ.maximalRearrangement_const_mul f a s
  rw [eMaximalLorentzNorm_eq_rearr, hmax,
    lorentzRearrFunctional_const_mul (μ.measurable_maximalRearrangement _),
    ← eMaximalLorentzNorm_eq_rearr]

/-- Scalar homogeneity of the Calderón maximal Lorentz functional. -/
theorem eMaximalLorentzNorm_const_smul {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (k : 𝕜) (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eMaximalLorentzNorm (k • f) p q μ = ‖k‖ₑ * eMaximalLorentzNorm f p q μ := by
  have heq : EquimeasurableENorm (k • f) μ (fun x ↦ ‖k‖ₑ * ‖f x‖ₑ) μ :=
    equimeasurableENorm_iff.2 fun _ ↦ by congr 1; ext x; simp [eNorm_smul]
  have hnorm : EquimeasurableENorm (‖f ·‖ₑ) μ f μ := equimeasurableENorm_iff.2 fun _ ↦ by simp
  rw [heq.eMaximalLorentzNorm_eq, eMaximalLorentzNorm_const_mul_ennreal,
    hnorm.eMaximalLorentzNorm_eq]

/-- Vanishing of the positive-enorm support measure is equivalent to `f =ᵐ[μ] 0`. -/
theorem measure_enorm_pos_eq_zero_iff {E : Type*} [NormedAddCommGroup E] {f : α → E}
    {μ : Measure α} : μ {x | 0 < ‖f x‖ₑ} = 0 ↔ f =ᵐ[μ] 0 := by
  rw [measure_eq_zero_iff_ae_notMem]; refine ae_iff.symm.trans ?_
  simp only [mem_ofPred_eq, not_lt, nonpos_iff_eq_zero, eNorm_eq_zero]; exact ae_iff.symm

/-- Nullity characterization of `MeasureTheory.eLorentzNorm` for `p ≠ 0` and `q ≠ 0`. -/
theorem eLorentzNorm_eq_zero_iff {E : Type*} [NormedAddCommGroup E] {f : α → E} {p q : ℝ≥0∞}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) : eLorentzNorm f p q μ = 0 ↔ f =ᵐ[μ] 0 := by
  refine ⟨fun hf0 ↦ ?_, fun hae ↦ by simpa using eLorentzNorm_congr_ae hae p q⟩
  have hrearr0 : ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖f ·‖ₑ) t = 0 := fun t ht ↦ by
    rcases eq_or_ne q ∞ with rfl | hqtop
    · exact (mul_eq_zero.1 (nonpos_iff_eq_zero.1 (hf0 ▸ eLorentzNorm_top_right f hp0 μ ▸
        le_iSup₂_of_le t ht le_rfl))).resolve_left
        (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.2 ht) ENNReal.toReal_nonneg).ne'
    · have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
      rw [eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop μ, ENNReal.rpow_eq_zero_iff] at hf0
      have hint0 := (hf0.resolve_right fun ⟨_, hlt⟩ ↦ by
        rw [ENNReal.toReal_inv] at hlt; linarith [inv_pos.2 hq]).1
      have hcle : (ENNReal.ofReal (t / 2) ^ (p⁻¹).toReal *
          μ.decreasingRearrangement (‖f ·‖ₑ) t) ^ q.toReal * (ENNReal.ofReal t)⁻¹ *
            volume (Ioo (t / 2) t) ≤ 0 := by
        rw [← setLIntegral_const, ← hint0]
        exact (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ mul_le_mul' (ENNReal.rpow_le_rpow
          (mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hs.1.le)
            ENNReal.toReal_nonneg) (μ.antitone_decreasingRearrangement _ hs.2.le)) hq.le)
          (ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hs.2.le))).trans
          (lintegral_mono_set fun _ hs ↦ (half_pos ht).trans hs.1)
      rw [Real.volume_Ioo, show t - t / 2 = t / 2 by ring, nonpos_iff_eq_zero, mul_eq_zero,
        mul_eq_zero] at hcle
      have h1 := (hcle.resolve_right (ENNReal.ofReal_pos.2 (half_pos ht)).ne').resolve_right
        (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
      exact (mul_eq_zero.1 ((ENNReal.rpow_eq_zero_iff.1 h1).resolve_right fun ⟨_, hlt⟩ ↦ by
        linarith).1).resolve_left (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.2 (half_pos ht))
          ENNReal.toReal_nonneg).ne'
  exact measure_enorm_pos_eq_zero_iff.1 <| le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦
    by rw [zero_add]; exact (μ.decreasingRearrangement_le_iff.1
      (hrearr0 ε (NNReal.coe_pos.2 hε)).le).trans_eq ENNReal.ofReal_coe_nnreal) zero_le

/-- Nullity characterization of `MeasureTheory.eMaximalLorentzNorm` for `1 < p` and `1 ≤ q`. -/
theorem eMaximalLorentzNorm_eq_zero_iff {E : Type*} [NormedAddCommGroup E] {f : α → E}
    {p q : ℝ≥0∞} (hp1 : 1 < p) (hq1 : 1 ≤ q) : eMaximalLorentzNorm f p q μ = 0 ↔ f =ᵐ[μ] 0 :=
  ⟨fun h ↦ (eLorentzNorm_eq_zero_iff (zero_lt_one.trans hp1).ne' (zero_lt_one.trans_le hq1).ne').1
    (nonpos_iff_eq_zero.1 ((eLorentzNorm_le_eMaximalLorentzNorm f p q μ).trans_eq h)),
    fun hae ↦ by simpa using eMaximalLorentzNorm_congr_ae hae p q⟩

private lemma lorentzRearrFunctional_le_of_le_comp_mul {R₁ R₂ : ℝ → ℝ≥0∞} (hR₂ : Measurable R₂)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (h : ∀ t ∈ Ioi (0 : ℝ), R₁ t ≤ R₂ (c₀⁻¹ * t)) (p q : ℝ≥0∞) :
    lorentzRearrFunctional R₁ p q ≤
      ENNReal.ofReal c₀ ^ (p⁻¹).toReal * lorentzRearrFunctional R₂ p q := by
  by_cases hp0 : p = 0; · simp [hp0]
  by_cases hq0 : q = 0; · simp [hq0]
  have htu : ∀ t : ℝ, ENNReal.ofReal t ^ (p⁻¹).toReal =
      ENNReal.ofReal c₀ ^ (p⁻¹).toReal * ENNReal.ofReal (c₀⁻¹ * t) ^ (p⁻¹).toReal := fun t ↦ by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hc₀.le,
      mul_inv_cancel_left₀ hc₀.ne']
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [lorentzRearrFunctional_top_right _ hp0, lorentzRearrFunctional_top_right _ hp0]
    refine iSup₂_le fun t (ht : 0 < t) ↦ (mul_le_mul_right (h t ht) _).trans ?_
    rw [htu t, mul_assoc]; gcongr
    exact le_iSup₂_of_le (c₀⁻¹ * t) (mul_pos (inv_pos.2 hc₀) ht) le_rfl
  · have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    rw [lorentzRearrFunctional_eq_lintegral_rpow _ hp0 hq0 hqtop,
      lorentzRearrFunctional_eq_lintegral_rpow _ hp0 hq0 hqtop]
    set G : ℝ → ℝ≥0∞ := fun u ↦ (ENNReal.ofReal u ^ (p⁻¹).toReal * R₂ u) ^ q.toReal
    have hint_le : ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t ^ (p⁻¹).toReal * R₁ t) ^ q.toReal * (ENNReal.ofReal t)⁻¹ ≤
        (ENNReal.ofReal c₀ ^ (p⁻¹).toReal) ^ q.toReal *
          ∫⁻ u in Ioi (0 : ℝ), G u * (ENNReal.ofReal u)⁻¹ := by
      rw [← setLIntegral_Ioi_comp_mul_left_mul_inv G (inv_pos.2 hc₀),
        ← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦
        (mul_le_mul_left (ENNReal.rpow_le_rpow (mul_le_mul_right (h t ht) _) hq.le) _).trans_eq ?_
      dsimp [G]; rw [htu t, mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hq.le, mul_assoc]
    have hrpow := ENNReal.rpow_le_rpow hint_le (ENNReal.toReal_nonneg (a := q⁻¹))
    rwa [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, ← ENNReal.rpow_mul,
      ENNReal.toReal_inv q, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one, ← ENNReal.toReal_inv q]
      at hrpow

private lemma measure_preimage_le_mul_of_map_le_smul {T : α → β} (hT : Measurable T)
    {C : ℝ≥0∞} (hmap : μ.map T ≤ C • ν) (s : Set β) : μ (T ⁻¹' s) ≤ C * ν s := by
  let A := toMeasurable ν s; exact (measure_mono (preimage_mono (subset_toMeasurable ν s))).trans <|
    by rw [← Measure.map_apply hT (measurableSet_toMeasurable ν s)]
       exact (hmap A).trans_eq (by simp [A, measure_toMeasurable])

private lemma ofReal_eq_mul_ofReal_inv_mul {C : ℝ≥0∞} (hC : C ≠ ∞) (hc₀ : 0 < C.toReal) (t : ℝ) :
    ENNReal.ofReal t = C * ENNReal.ofReal (C.toReal⁻¹ * t) := by
  have h1 : ENNReal.ofReal t = ENNReal.ofReal C.toReal * ENNReal.ofReal (C.toReal⁻¹ * t) := by
    rw [← ENNReal.ofReal_mul hc₀.le, mul_inv_cancel_left₀ hc₀.ne']
  rwa [ENNReal.ofReal_toReal hC] at h1

private lemma decreasingRearrangement_comp_le_of_map_le_smul {E : Type*} [ENorm E]
    {T : α → β} (hT : Measurable T) {C : ℝ≥0∞} (hC : C ≠ ∞) (hC0 : 0 < C)
    (hmap : μ.map T ≤ C • ν) (g : β → E) (t : ℝ) :
    μ.decreasingRearrangement (‖(g ∘ T) ·‖ₑ) t ≤
      ν.decreasingRearrangement (‖g ·‖ₑ) (C.toReal⁻¹ * t) := by
  have hc₀ : 0 < C.toReal := ENNReal.toReal_pos hC0.ne' hC
  refine le_of_forall_lt fun b hb ↦ ?_; rw [Measure.lt_decreasingRearrangement_iff] at hb ⊢
  have hlt := hb.trans_le (measure_preimage_le_mul_of_map_le_smul hT hmap {y | b < ‖g y‖ₑ})
  rcases le_or_gt t 0 with ht | ht
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hc₀.le) ht)]
    rw [ENNReal.ofReal_of_nonpos ht] at hlt; exact pos_iff_ne_zero.2 fun h0 ↦ by simp [h0] at hlt
  · rw [ofReal_eq_mul_ofReal_inv_mul hC hc₀ t] at hlt
    exact (ENNReal.mul_lt_mul_iff_right hC0.ne' hC).1 hlt

private lemma decreasingRearrangement_comp_eq_zero_of_map_le_zero {E : Type*} [ENorm E]
    {T : α → β} (hT : Measurable T) (hmap : μ.map T ≤ (0 : ℝ≥0∞) • ν) (g : β → E) (s : ℝ) :
    μ.decreasingRearrangement (‖(g ∘ T) ·‖ₑ) s = 0 :=
  le_antisymm (μ.decreasingRearrangement_le_iff.2 <| (measure_preimage_le_mul_of_map_le_smul
    hT hmap {y | (0 : ℝ≥0∞) < ‖g y‖ₑ}).trans (by simp)) zero_le

/-- **Pushforward-dominated precomposition bound for `eLorentzNorm`.** -/
theorem eLorentzNorm_comp_le_of_map_le_smul {E : Type*} [ENorm E] {T : α → β}
    (hT : Measurable T) {C : ℝ≥0∞} (hC : C ≠ ∞) (hmap : μ.map T ≤ C • ν) (g : β → E)
    (p q : ℝ≥0∞) : eLorentzNorm (g ∘ T) p q μ ≤ C ^ (p⁻¹).toReal * eLorentzNorm g p q ν := by
  rw [eLorentzNorm_eq_rearr, eLorentzNorm_eq_rearr]; rcases eq_or_ne C 0 with rfl | hC0
  · rw [show μ.decreasingRearrangement (‖(g ∘ T) ·‖ₑ) = fun _ ↦ 0 from
      funext (decreasingRearrangement_comp_eq_zero_of_map_le_zero hT hmap g),
      lorentzRearrFunctional_zero]; exact zero_le
  · refine (lorentzRearrFunctional_le_of_le_comp_mul (ν.measurable_decreasingRearrangement _)
      (ENNReal.toReal_pos hC0 hC) (fun t _ ↦ decreasingRearrangement_comp_le_of_map_le_smul
        hT hC (pos_iff_ne_zero.2 hC0) hmap g t) p q).trans_eq (by rw [ENNReal.ofReal_toReal hC])

/-- **Pushforward-dominated precomposition bound for `eMaximalLorentzNorm`.** -/
theorem eMaximalLorentzNorm_comp_le_of_map_le_smul {E : Type*} [ENorm E] {T : α → β}
    (hT : Measurable T) {C : ℝ≥0∞} (hC : C ≠ ∞) (hmap : μ.map T ≤ C • ν) (g : β → E)
    (p q : ℝ≥0∞) :
    eMaximalLorentzNorm (g ∘ T) p q μ ≤ C ^ (p⁻¹).toReal * eMaximalLorentzNorm g p q ν := by
  rw [eMaximalLorentzNorm_eq_rearr, eMaximalLorentzNorm_eq_rearr]
  rcases eq_or_ne C 0 with rfl | hC0
  · have hrearr0 := decreasingRearrangement_comp_eq_zero_of_map_le_zero hT hmap g
    rw [show μ.maximalRearrangement (‖(g ∘ T) ·‖ₑ) = fun _ ↦ 0 from by
      ext t; rcases le_or_gt t 0 with ht | ht
      · rw [μ.maximalRearrangement_of_nonpos _ ht, ← μ.decreasingRearrangement_zero, hrearr0 0]
      · rw [μ.maximalRearrangement_of_pos _ ht,
          setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hrearr0 s, lintegral_zero, mul_zero],
      lorentzRearrFunctional_zero]; exact zero_le
  · have hC_pos : 0 < C := pos_iff_ne_zero.2 hC0
    have hc₀ : 0 < C.toReal := ENNReal.toReal_pos hC0 hC
    have hmax_le : ∀ t ∈ Ioi (0 : ℝ), μ.maximalRearrangement (‖(g ∘ T) ·‖ₑ) t ≤
        ν.maximalRearrangement (‖g ·‖ₑ) (C.toReal⁻¹ * t) := fun t (ht : 0 < t) ↦ by
      rw [μ.maximalRearrangement_of_pos _ ht,
        ν.maximalRearrangement_of_pos _ (mul_pos (inv_pos.2 hc₀) ht)]
      have hint_le : ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (‖(g ∘ T) ·‖ₑ) s ≤
          ∫⁻ s in Ioc 0 t, ν.decreasingRearrangement (‖g ·‖ₑ) (C.toReal⁻¹ * s) :=
        setLIntegral_mono' measurableSet_Ioc fun s _ ↦
          decreasingRearrangement_comp_le_of_map_le_smul hT hC hC_pos hmap g s
      have hsubst := TauCeti.setLIntegral_comp_mul_left_mul_rpow
        (ν.decreasingRearrangement (‖g ·‖ₑ)) (inv_pos.2 hc₀) measurableSet_Ioc
        (S := Ioc 0 (C.toReal⁻¹ * t)) (T := Ioc 0 t) (fun s ↦ ⟨fun ⟨h0, h1⟩ ↦ ⟨mul_pos (inv_pos.2
          hc₀) h0, mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc₀.le)⟩, fun ⟨h0, h1⟩ ↦
          ⟨pos_of_mul_pos_right h0 (inv_pos.2 hc₀).le,
            (mul_le_mul_iff_right₀ (inv_pos.2 hc₀)).1 h1⟩⟩) (fun _ hs ↦ hs.1.le) 0
      simp only [Real.rpow_zero, ENNReal.ofReal_one, mul_one, zero_add] at hsubst
      rw [show -(1 : ℝ) = -1 from rfl, Real.rpow_neg_one, inv_inv, ENNReal.ofReal_toReal hC]
        at hsubst
      refine (mul_le_mul_right (hint_le.trans_eq hsubst) _).trans_eq ?_
      rw [ofReal_eq_mul_ofReal_inv_mul hC hc₀ t, ENNReal.mul_inv (Or.inl hC0) (Or.inl hC),
        ← mul_assoc, mul_right_comm C⁻¹ _ C, ENNReal.inv_mul_cancel hC0 hC, one_mul]
    refine (lorentzRearrFunctional_le_of_le_comp_mul (ν.measurable_maximalRearrangement _)
      hc₀ hmax_le p q).trans_eq (by rw [ENNReal.ofReal_toReal hC])

/-- Pushforward-dominated precomposition preserves `MemLorentz`. -/
theorem MemLorentz.comp_of_map_le_smul {E : Type*} [TopologicalSpace E] [ENorm E]
    {T : α → β} (hT : Measurable T) {C : ℝ≥0∞} (hC : C ≠ ∞) (hmap : μ.map T ≤ C • ν)
    {g : β → E} {p q : ℝ≥0∞} (hg : MemLorentz g p q ν) : MemLorentz (g ∘ T) p q μ :=
  memLorentz_iff.2 ⟨(memLorentz_iff.1 hg).1.comp_quasiMeasurePreserving
    ⟨hT.aemeasurable, Measure.absolutelyContinuous_of_le_smul hmap⟩,
    (eLorentzNorm_comp_le_of_map_le_smul hT hC hmap g p q).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hC) (memLorentz_iff.1 hg).2)⟩
end ExtendedNormHelpers

section LorentzDef
/-- `eLorentzNorm` and `eMaximalLorentzNorm` on `AEEqFun.mk f hf`, and `MemLorentz` finiteness. -/
@[simp] theorem eLorentzNorm_aeeqFun {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace E] [ENorm E] {p q : ℝ≥0∞} {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLorentzNorm (AEEqFun.mk f hf) p q μ = eLorentzNorm f p q μ :=
  eLorentzNorm_congr_ae (AEEqFun.coeFn_mk _ _) p q

@[simp] theorem eMaximalLorentzNorm_aeeqFun {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace E] [ENorm E] {p q : ℝ≥0∞} {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eMaximalLorentzNorm (AEEqFun.mk f hf) p q μ = eMaximalLorentzNorm f p q μ :=
  eMaximalLorentzNorm_congr_ae (AEEqFun.coeFn_mk _ _) p q

theorem MemLorentz.eLorentzNorm_mk_lt_top {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace E] [ENorm E] {p q : ℝ≥0∞} {f : α → E} (hf : MemLorentz f p q μ) :
    eLorentzNorm (AEEqFun.mk f (memLorentz_iff.1 hf).1) p q μ < ∞ := by
  simpa using (memLorentz_iff.1 hf).2

/-- The **Lorentz space** `L^{p,q}(μ; E)` as an additive subgroup of `α →ₘ[μ] E`. -/
def Lorentz {α : Type*} (E : Type*) {m : MeasurableSpace α} [NormedAddCommGroup E]
    (p q : ℝ≥0∞) (μ : Measure α := by volume_tac) : AddSubgroup (α →ₘ[μ] E) where
  carrier := { f : α →ₘ[μ] E | eLorentzNorm (f : α → E) p q μ < ∞ }
  zero_mem' := by simp [eLorentzNorm_congr_ae AEEqFun.coeFn_zero]
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, eLorentzNorm_congr_ae (AEEqFun.coeFn_add f g) p q]
    by_cases hp0 : p = 0; · simp [hp0]
    by_cases hq0 : q = 0; · simp [hq0]
    exact (eLorentzNorm_add_le (f : α → E) g hp0 hq0 μ).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hf, hg⟩))
  neg_mem' {f} hf := by
    rwa [Set.mem_ofPred_eq, eLorentzNorm_congr_ae (AEEqFun.coeFn_neg f) p q, eLorentzNorm_neg]

/-- Carrier-set unfolding of `MeasureTheory.Lorentz`. -/
theorem Lorentz_def {α : Type*} (E : Type*) {m : MeasurableSpace α} [NormedAddCommGroup E]
    (p q : ℝ≥0∞) (μ : Measure α) : (Lorentz E p q μ : Set (α →ₘ[μ] E)) =
      { f : α →ₘ[μ] E | eLorentzNorm (f : α → E) p q μ < ∞ } := (rfl)

/-- Coercion from `Lorentz E p q μ` to functions `α → E` via `AEEqFun`. -/
instance Lorentz.instCoeFun {α E : Type*} {m : MeasurableSpace α} [NormedAddCommGroup E]
    {p q : ℝ≥0∞} {μ : Measure α} : CoeFun (Lorentz E p q μ) (fun _ ↦ α → E) :=
  ⟨fun f ↦ ((f : α →ₘ[μ] E) : α → E)⟩

theorem Lorentz.coeFn_zero {α : Type*} [MeasurableSpace α] (E : Type*) [NormedAddCommGroup E]
    (p q : ℝ≥0∞) (μ : Measure α) : ⇑(0 : Lorentz E p q μ) =ᵐ[μ] 0 := AEEqFun.coeFn_zero

/-- `Lorentz E p q μ` bundled as a `𝕜`-submodule of `α →ₘ[μ] E`. -/
def Lorentz.submodule {α : Type*} [MeasurableSpace α] (𝕜 E : Type*) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p q : ℝ≥0∞) (μ : Measure α) :
    Submodule 𝕜 (α →ₘ[μ] E) := { Lorentz E p q μ with
  smul_mem' := fun c f hf ↦ by
    change eLorentzNorm ((c • f : α →ₘ[μ] E) : α → E) p q μ < ∞
    rw [eLorentzNorm_congr_ae (AEEqFun.coeFn_smul c f) p q, eLorentzNorm_const_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top hf }

theorem Lorentz.toAddSubgroup_submodule {α : Type*} [MeasurableSpace α] (𝕜 E : Type*)
    [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p q : ℝ≥0∞) (μ : Measure α) :
    (Lorentz.submodule 𝕜 E p q μ).toAddSubgroup = Lorentz E p q μ := rfl
end LorentzDef

section LorentzAPI
variable {α E : Type*} [MeasurableSpace α] {p q : ℝ≥0∞} {μ : Measure α} [NormedAddCommGroup E]
namespace MemLorentz
/-- Construct an element of `Lorentz E p q μ` from a `MemLorentz` function, with representative
and algebraic API lemmas. -/
def toLorentz (f : α → E) (hf : MemLorentz f p q μ) : Lorentz E p q μ :=
  ⟨AEEqFun.mk f (memLorentz_iff.1 hf).1, hf.eLorentzNorm_mk_lt_top⟩

theorem toLorentz_val {f : α → E} (hf : MemLorentz f p q μ) :
    (hf.toLorentz f).val = AEEqFun.mk f (memLorentz_iff.1 hf).1 := rfl

theorem coeFn_toLorentz {f : α → E} (hf : MemLorentz f p q μ) : hf.toLorentz f =ᵐ[μ] f :=
  AEEqFun.coeFn_mk _ _

theorem toLorentz_congr {f g : α → E} (hf : MemLorentz f p q μ) (hg : MemLorentz g p q μ)
    (hfg : f =ᵐ[μ] g) : hf.toLorentz f = hg.toLorentz g := Subtype.ext (AEEqFun.mk_eq_mk.2 hfg)

@[simp] theorem toLorentz_eq_toLorentz_iff {f g : α → E} (hf : MemLorentz f p q μ)
    (hg : MemLorentz g p q μ) : hf.toLorentz f = hg.toLorentz g ↔ f =ᵐ[μ] g := by
  rw [Subtype.ext_iff, toLorentz_val, toLorentz_val, AEEqFun.mk_eq_mk]

@[simp] theorem toLorentz_zero (h : MemLorentz (0 : α → E) p q μ) : h.toLorentz 0 = 0 := rfl

theorem toLorentz_add {f g : α → E} (hf : MemLorentz f p q μ) (hg : MemLorentz g p q μ) :
    (hf.add hg).toLorentz (f + g) = hf.toLorentz f + hg.toLorentz g := rfl

theorem toLorentz_neg {f : α → E} (hf : MemLorentz f p q μ) :
    hf.neg.toLorentz (-f) = -hf.toLorentz f := rfl

theorem toLorentz_sub {f g : α → E} (hf : MemLorentz f p q μ) (hg : MemLorentz g p q μ) :
    (hf.sub hg).toLorentz (f - g) = hf.toLorentz f - hg.toLorentz g := rfl
end MemLorentz

namespace Lorentz
/-- Two elements of `Lorentz E p q μ` are equal if their coerced functions agree `μ`-a.e. -/
@[ext high] theorem ext {f g : Lorentz E p q μ} (h : f =ᵐ[μ] g) : f = g :=
  Subtype.ext (AEEqFun.ext h)

/-- An element `f : α →ₘ[μ] E` lies in `Lorentz E p q μ` iff `eLorentzNorm f p q μ < ∞`. -/
theorem mem_Lorentz_iff_eLorentzNorm_lt_top {f : α →ₘ[μ] E} :
    f ∈ Lorentz E p q μ ↔ eLorentzNorm (f : α → E) p q μ < ∞ := Iff.rfl

/-- An element `f : α →ₘ[μ] E` lies in `Lorentz E p q μ` iff `MemLorentz f p q μ`. -/
theorem mem_Lorentz_iff_memLorentz {f : α →ₘ[μ] E} :
    f ∈ Lorentz E p q μ ↔ MemLorentz (f : α → E) p q μ := by
  rw [mem_Lorentz_iff_eLorentzNorm_lt_top, memLorentz_iff, and_iff_right f.aestronglyMeasurable]

@[simp] theorem coeFn_mk {f : α →ₘ[μ] E} (hf : eLorentzNorm (f : α → E) p q μ < ∞) :
    ((⟨f, hf⟩ : Lorentz E p q μ) : α → E) = f := rfl

@[simp] theorem toLorentz_coeFn (f : Lorentz E p q μ) (hf : MemLorentz f p q μ) :
    hf.toLorentz f = f := Subtype.ext (by rw [MemLorentz.toLorentz_val, AEEqFun.mk_coeFn])

/-- Every element of `Lorentz E p q μ` has finite Lorentz functional `eLorentzNorm`. -/
theorem eLorentzNorm_lt_top (f : Lorentz E p q μ) : eLorentzNorm f p q μ < ∞ := f.prop

/-- Every element of `Lorentz E p q μ` satisfies `eLorentzNorm f p q μ ≠ ∞`. -/
@[aesop (rule_sets := [finiteness]) safe apply]
theorem eLorentzNorm_ne_top (f : Lorentz E p q μ) : eLorentzNorm f p q μ ≠ ∞ :=
  (eLorentzNorm_lt_top f).ne

/-- The coerced representative of `f : Lorentz E p q μ` is `μ`-a.e. strongly measurable. -/
@[fun_prop] protected theorem aestronglyMeasurable (f : Lorentz E p q μ) :
    AEStronglyMeasurable f μ := f.val.aestronglyMeasurable

/-- Every element `f : Lorentz E p q μ` satisfies `MemLorentz f p q μ`. -/
protected theorem memLorentz (f : Lorentz E p q μ) : MemLorentz f p q μ :=
  memLorentz_iff.2 ⟨Lorentz.aestronglyMeasurable f, f.prop⟩

/-- `f = 0` in `Lorentz E p q μ` iff its representative vanishes `μ`-almost everywhere. -/
theorem eq_zero_iff_ae_eq_zero {f : Lorentz E p q μ} : f = 0 ↔ f =ᵐ[μ] 0 :=
  Lorentz.ext_iff.trans (EventuallyEq.congr_right (coeFn_zero E p q μ))

/-- The coerced representative of `-f` equals `-⇑f` `μ`-almost everywhere. -/
theorem coeFn_neg (f : Lorentz E p q μ) : ⇑(-f) =ᵐ[μ] -f := AEEqFun.coeFn_neg _

/-- The coerced representative of `f + g` equals `⇑f + ⇑g` `μ`-almost everywhere. -/
theorem coeFn_add (f g : Lorentz E p q μ) : ⇑(f + g) =ᵐ[μ] f + g := AEEqFun.coeFn_add _ _

/-- The coerced representative of `f - g` equals `⇑f - ⇑g` `μ`-almost everywhere. -/
theorem coeFn_sub (f g : Lorentz E p q μ) : ⇑(f - g) =ᵐ[μ] f - g := AEEqFun.coeFn_sub _ _
section Module
variable {𝕜 𝕜' : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
/-- Scalar multiplication preserves membership in `Lorentz E p q μ`. -/
theorem const_smul_mem_Lorentz (c : 𝕜) (f : Lorentz E p q μ) :
    c • (f : α →ₘ[μ] E) ∈ Lorentz E p q μ := by
  rw [mem_Lorentz_iff_eLorentzNorm_lt_top,
    eLorentzNorm_congr_ae (AEEqFun.coeFn_smul c (f : α →ₘ[μ] E)) p q, eLorentzNorm_const_smul]
  exact ENNReal.mul_lt_top eNorm_lt_top (eLorentzNorm_lt_top f)

/-- `𝕜`-module structure on `Lorentz E p q μ`. -/
instance instModule : Module 𝕜 (Lorentz E p q μ) :=
  fast_instance% (Lorentz.submodule 𝕜 E p q μ).module

/-- The coerced representative of `c • f` agrees `μ`-almost everywhere with `c • ⇑f`. -/
theorem coeFn_smul (c : 𝕜) (f : Lorentz E p q μ) : ⇑(c • f) =ᵐ[μ] c • ⇑f := AEEqFun.coeFn_smul _ _

/-- `SMulCommClass` instance on `Lorentz E p q μ`. -/
instance instSMulCommClass [NormedField 𝕜'] [NormedSpace 𝕜' E] [SMulCommClass 𝕜 𝕜' E] :
    SMulCommClass 𝕜 𝕜' (Lorentz E p q μ) :=
  ⟨fun k k' f ↦ Subtype.ext <| smul_comm k k' (f : α →ₘ[μ] E)⟩

/-- `IsScalarTower` instance on `Lorentz E p q μ`. -/
instance instIsScalarTower [NormedField 𝕜'] [NormedSpace 𝕜' E] [SMul 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' E] :
    IsScalarTower 𝕜 𝕜' (Lorentz E p q μ) :=
  ⟨fun k k' f ↦ Subtype.ext <| smul_assoc k k' (f : α →ₘ[μ] E)⟩
end Module
end Lorentz
/-- `toLorentz` commutes with scalar multiplication. -/
theorem MemLorentz.toLorentz_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] {f : α → E}
    (c : 𝕜) (hf : MemLorentz f p q μ) :
    (hf.const_smul c).toLorentz (c • f) = c • hf.toLorentz f := rfl
end LorentzAPI

namespace Lorentz

section BanachStructure
variable {α 𝕜 E : Type*} [MeasurableSpace α] {p q : ℝ≥0∞} {μ : Measure α} [NormedAddCommGroup E]

/-- Low-priority bridge deriving `Fact (1 ≤ r)` from `Fact (1 < r)` on `ℝ≥0∞`. -/
instance (priority := 50) instFactOneLeOfOneLt {r : ℝ≥0∞} [hp : Fact (1 < r)] : Fact (1 ≤ r) :=
  ⟨hp.out.le⟩

/-- For `1 < p` and `1 ≤ q`, every element of `Lorentz E p q μ` has finite Calderón norm. -/
theorem eMaximalLorentzNorm_lt_top [Fact (1 < p)] [Fact (1 ≤ q)] (f : Lorentz E p q μ) :
    eMaximalLorentzNorm f p q μ < ∞ :=
  (eMaximalLorentzNorm_le_const_mul_eLorentzNorm Fact.out Fact.out f μ).trans_lt
    (ENNReal.mul_lt_top (by split_ifs <;> simp) (eLorentzNorm_lt_top f))

/-- For `1 < p` and `1 ≤ q`, `eMaximalLorentzNorm f p q μ ≠ ∞` for `f : Lorentz E p q μ`. -/
@[aesop (rule_sets := [finiteness]) safe apply]
theorem eMaximalLorentzNorm_ne_top [Fact (1 < p)] [Fact (1 ≤ q)] (f : Lorentz E p q μ) :
    eMaximalLorentzNorm f p q μ ≠ ∞ := (eMaximalLorentzNorm_lt_top f).ne

/-- Calderón maximal norm on `Lorentz E p q μ`. -/
instance instNorm : Norm (Lorentz E p q μ) where norm f := (eMaximalLorentzNorm f p q μ).toReal

/-- Nonnegative norm `NNNorm` on `Lorentz E p q μ`. -/
instance instNNNorm : NNNorm (Lorentz E p q μ) where nnNorm f := .mk ‖f‖ ENNReal.toReal_nonneg

/-- Metric distance on `Lorentz E p q μ` induced by the Calderón maximal norm. -/
instance instDist : Dist (Lorentz E p q μ) where dist f g := ‖-f + g‖

/-- Extended distance on `Lorentz E p q μ` given by `eMaximalLorentzNorm (-⇑f + ⇑g) p q μ`. -/
instance instEDist : EDist (Lorentz E p q μ) where
  edist f g := eMaximalLorentzNorm (-⇑f + ⇑g) p q μ

/-- Definitional unfolding of the norm on `Lorentz E p q μ`. -/
theorem norm_def (f : Lorentz E p q μ) : ‖f‖ = (eMaximalLorentzNorm f p q μ).toReal := rfl

@[simp, norm_cast] protected theorem coe_nnNorm (f : Lorentz E p q μ) : (‖f‖₊ : ℝ) = ‖f‖ := rfl

/-- When `1 < p` and `1 ≤ q`, `‖f‖ₑ = eMaximalLorentzNorm f p q μ`. -/
theorem enorm_def [Fact (1 < p)] [Fact (1 ≤ q)] (f : Lorentz E p q μ) :
    ‖f‖ₑ = eMaximalLorentzNorm f p q μ := ENNReal.coe_toNNReal (eMaximalLorentzNorm_ne_top f)

/-- When `1 < p` and `1 ≤ q`, `ENNReal.ofReal ‖f‖ = eMaximalLorentzNorm f p q μ`. -/
theorem ofReal_norm [Fact (1 < p)] [Fact (1 ≤ q)] (f : Lorentz E p q μ) :
    ENNReal.ofReal ‖f‖ = eMaximalLorentzNorm f p q μ :=
  ENNReal.ofReal_toReal (eMaximalLorentzNorm_ne_top f)

/-- Norm of `hf.toLorentz f` in terms of `eMaximalLorentzNorm f p q μ`. -/
@[simp] theorem norm_toLorentz (f : α → E) (hf : MemLorentz f p q μ) :
    ‖hf.toLorentz f‖ = (eMaximalLorentzNorm f p q μ).toReal := by
  rw [norm_def, eMaximalLorentzNorm_congr_ae hf.coeFn_toLorentz]

/-- Real-valued distance formula `dist f g = (eMaximalLorentzNorm (⇑f - ⇑g) p q μ).toReal`. -/
theorem dist_def (f g : Lorentz E p q μ) :
    dist f g = (eMaximalLorentzNorm (⇑f - ⇑g) p q μ).toReal := by
  change ‖-f + g‖ = _; rw [norm_def, eMaximalLorentzNorm_congr_ae
    ((coeFn_add _ _).trans ((coeFn_neg f).add ae_eq_rfl)), ← eMaximalLorentzNorm_neg]
  congr 2; abel

/-- Extended distance formula `edist f g = eMaximalLorentzNorm (⇑f - ⇑g) p q μ`. -/
theorem edist_def (f g : Lorentz E p q μ) : edist f g = eMaximalLorentzNorm (⇑f - ⇑g) p q μ := by
  change eMaximalLorentzNorm (-⇑f + ⇑g) p q μ = _; rw [← eMaximalLorentzNorm_neg]; congr 1; abel

protected theorem edist_dist [Fact (1 < p)] [Fact (1 ≤ q)] (f g : Lorentz E p q μ) :
    edist f g = ENNReal.ofReal (dist f g) := by
  rw [edist_def, dist_def, ← eMaximalLorentzNorm_congr_ae (coeFn_sub _ _),
    ENNReal.ofReal_toReal (eMaximalLorentzNorm_ne_top (f - g))]

@[simp] theorem norm_zero : ‖(0 : Lorentz E p q μ)‖ = 0 := by
  rw [norm_def, eMaximalLorentzNorm_congr_ae (coeFn_zero E p q μ),
    eMaximalLorentzNorm_zero, ENNReal.toReal_zero]

@[simp] theorem norm_neg (f : Lorentz E p q μ) : ‖-f‖ = ‖f‖ := by
  rw [norm_def, norm_def, eMaximalLorentzNorm_congr_ae (coeFn_neg f), eMaximalLorentzNorm_neg]

/-- `NormedAddCommGroup` structure on `Lorentz E p q μ` for `1 < p ≤ ∞` and `1 ≤ q ≤ ∞`. -/
instance instNormedAddCommGroup [Fact (1 < p)] [Fact (1 ≤ q)] :
    NormedAddCommGroup (Lorentz E p q μ) :=
  fast_instance%
  { AddGroupNorm.toNormedAddCommGroup
      { toFun := (norm : Lorentz E p q μ → ℝ), map_zero' := norm_zero, neg' := norm_neg
        add_le' := fun f g ↦ by
          rw [norm_def, norm_def, norm_def, eMaximalLorentzNorm_congr_ae (coeFn_add f g),
            ← ENNReal.toReal_add (eMaximalLorentzNorm_ne_top f) (eMaximalLorentzNorm_ne_top g)]
          exact ENNReal.toReal_mono
            (ENNReal.add_ne_top.2 ⟨eMaximalLorentzNorm_ne_top f, eMaximalLorentzNorm_ne_top g⟩)
            (eMaximalLorentzNorm_add_le (zero_lt_one.trans (Fact.out : 1 < p)).ne' Fact.out
              (Lorentz.aestronglyMeasurable f) (Lorentz.aestronglyMeasurable g))
        eq_zero_of_map_eq_zero' := fun f hf ↦ by
          rw [norm_def, ENNReal.toReal_eq_zero_iff] at hf
          exact eq_zero_iff_ae_eq_zero.2 ((eMaximalLorentzNorm_eq_zero_iff Fact.out Fact.out).1
            (hf.resolve_right (eMaximalLorentzNorm_ne_top f))) } with
    edist := edist, edist_dist := Lorentz.edist_dist }

/-- Bounded scalar multiplication on `Lorentz E p q μ` for `1 < p ≤ ∞` and `1 ≤ q ≤ ∞`. -/
instance instIsBoundedSMul [NormedField 𝕜] [NormedSpace 𝕜 E] [Fact (1 < p)] [Fact (1 ≤ q)] :
    IsBoundedSMul 𝕜 (Lorentz E p q μ) :=
  IsBoundedSMul.of_eNorm_smul_le fun r f ↦ by simp only [enorm_def, eMaximalLorentzNorm_congr_ae
    (coeFn_smul r f) p q, eMaximalLorentzNorm_const_smul, le_rfl]

/-- `NormedSpace` structure on `Lorentz E p q μ` over `𝕜` for `1 < p ≤ ∞` and `1 ≤ q ≤ ∞`. -/
instance instNormedSpace [NormedField 𝕜] [NormedSpace 𝕜 E] [Fact (1 < p)] [Fact (1 ≤ q)] :
    NormedSpace 𝕜 (Lorentz E p q μ) where norm_smul_le _ _ := norm_smul_le _ _

/-- `‖f‖ = 0` in `Lorentz E p q μ` if and only if `(f : α → E) =ᵐ[μ] 0`. -/
theorem norm_eq_zero_iff_ae_eq_zero [Fact (1 < p)] [Fact (1 ≤ q)] {f : Lorentz E p q μ} :
    ‖f‖ = 0 ↔ (f : α → E) =ᵐ[μ] 0 := norm_eq_zero.trans eq_zero_iff_ae_eq_zero

/-- `‖f‖ = 0` in `Lorentz E p q μ` if and only if `eLorentzNorm f p q μ = 0`. -/
theorem norm_eq_zero_iff_eLorentzNorm_eq_zero [Fact (1 < p)] [Fact (1 ≤ q)] {f : Lorentz E p q μ} :
    ‖f‖ = 0 ↔ eLorentzNorm f p q μ = 0 :=
  norm_eq_zero_iff_ae_eq_zero.trans (eLorentzNorm_eq_zero_iff
    (zero_lt_one.trans (Fact.out : 1 < p)).ne' (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne').symm

/-- `‖f‖ = 0` in `Lorentz E p q μ` if and only if `μ {x | 0 < ‖f x‖ₑ} = 0`. -/
theorem norm_eq_zero_iff_measure_enorm_pos_eq_zero [Fact (1 < p)] [Fact (1 ≤ q)]
    {f : Lorentz E p q μ} : ‖f‖ = 0 ↔ μ {x | 0 < ‖f x‖ₑ} = 0 :=
  norm_eq_zero_iff_ae_eq_zero.trans measure_enorm_pos_eq_zero_iff.symm

private lemma eMaximalLorentzNorm_top_top_eq_eLpNormEssSup {F : Type*} [ENorm F]
    (f : α → F) (μ : Measure α) : eMaximalLorentzNorm f ∞ ∞ μ = eLpNormEssSup f μ := by
  refine le_antisymm ?_ ((eLorentzNorm_top_top_eq_eLpNormEssSup f μ).symm ▸
    eLorentzNorm_le_eMaximalLorentzNorm f ∞ ∞ μ)
  simpa [eLorentzNorm_top_top_eq_eLpNormEssSup] using eMaximalLorentzNorm_le_const_mul_eLorentzNorm
    (by norm_num : (1 : ℝ≥0∞) < ∞) (le_top : (1 : ℝ≥0∞) ≤ ∞) f μ

private lemma subsingleton_lorentz_top_left {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) :
    Subsingleton (Lorentz E ∞ q μ) := by
  refine ⟨fun f g ↦ ?_⟩; suffices h0 : ∀ h : Lorentz E ∞ q μ, h = 0 from (h0 f).trans (h0 g).symm
  intro h; by_contra hne
  have hess0 : essSup (‖(h : α → E) ·‖ₑ) μ ≠ 0 := fun hess ↦ hne <| eq_zero_iff_ae_eq_zero.2 <|
    (ENNReal.ae_le_essSup (‖(h : α → E) ·‖ₑ)).mono fun x hx ↦ by simpa [hess] using hx
  obtain ⟨s₀, hs₀_gt, hs₀⟩ := (((tendsto_order.1 (μ.tendsto_decreasingRearrangement_nhdsGT_zero
    (‖(h : α → E) ·‖ₑ))).1 0 (pos_iff_ne_zero.2 hess0)).and self_mem_nhdsWithin).exists
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hc_ne : μ.decreasingRearrangement (‖(h : α → E) ·‖ₑ) s₀ ^ q.toReal ≠ 0 := by
    rcases eq_or_ne (μ.decreasingRearrangement (‖(h : α → E) ·‖ₑ) s₀) ∞ with htop | hntop
    · rw [htop, ENNReal.top_rpow_of_pos hq]; exact ENNReal.top_ne_zero
    · exact (ENNReal.rpow_pos hs₀_gt hntop).ne'
  have hint_top : ∫⁻ s in Ioi (0 : ℝ),
      μ.decreasingRearrangement (‖(h : α → E) ·‖ₑ) s ^ q.toReal * (ENNReal.ofReal s)⁻¹ = ∞ := by
    refine top_le_iff.1 ((le_trans ?_ (setLIntegral_mono
      (((μ.measurable_decreasingRearrangement _).pow_const _).mul
        ENNReal.measurable_ofReal.fun_inv) fun s (hs : s ∈ Ioo (0 : ℝ) s₀) ↦ mul_le_mul_left
          (ENNReal.rpow_le_rpow (μ.antitone_decreasingRearrangement _ hs.2.le) hq.le) _)).trans
      (lintegral_mono_set Ioo_subset_Ioi_self))
    rw [lintegral_const_mul _ ENNReal.measurable_ofReal.fun_inv,
      MeasureTheory.lintegral_Ioo_ofReal_inv_eq_top hs₀, ENNReal.mul_top hc_ne]
  exact eLorentzNorm_ne_top h <| by
    rw [eLorentzNorm_eq_lintegral_rpow (h : α → E) ENNReal.top_ne_zero hq0 hqtop μ]
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, one_mul, hint_top,
      ENNReal.top_rpow_of_pos (ENNReal.toReal_inv q ▸ inv_pos.2 hq)]

private lemma lorentzRearrFunctional_iSup_of_monotone {R : ℕ → ℝ → ℝ≥0∞}
    (hRm : ∀ N, Measurable (R N)) (hmono : Monotone R) (p q : ℝ≥0∞) :
    lorentzRearrFunctional (fun t ↦ ⨆ N, R N t) p q ≤ ⨆ N, lorentzRearrFunctional (R N) p q := by
  by_cases hp0 : p = 0; · simp [hp0]
  by_cases hq0 : q = 0; · simp [hq0]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [lorentzRearrFunctional_top_right _ hp0]; simp_rw [lorentzRearrFunctional_top_right _ hp0]
    refine iSup₂_le fun t (ht : 0 < t) ↦ ?_; rw [ENNReal.mul_iSup]
    exact iSup_mono fun N ↦ le_iSup₂_of_le t ht le_rfl
  · have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    rw [lorentzRearrFunctional_eq_lintegral_rpow _ hp0 hq0 hqtop]
    simp_rw [lorentzRearrFunctional_eq_lintegral_rpow _ hp0 hq0 hqtop]
    have hF : (fun t ↦ (ENNReal.ofReal t ^ (p⁻¹).toReal * ⨆ N, R N t) ^ q.toReal *
        (ENNReal.ofReal t)⁻¹) = fun t ↦ ⨆ N, (ENNReal.ofReal t ^ (p⁻¹).toReal * R N t) ^ q.toReal *
          (ENNReal.ofReal t)⁻¹ := by
      ext t; rw [ENNReal.mul_iSup, ENNReal.iSup_rpow_of_nonneg hq.le, ENNReal.iSup_mul]
    have hiSup_lint : ∫⁻ t in Ioi (0 : ℝ),
        ⨆ N, (ENNReal.ofReal t ^ (p⁻¹).toReal * R N t) ^ q.toReal * (ENNReal.ofReal t)⁻¹ =
        ⨆ N, ∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal t ^ (p⁻¹).toReal * R N t) ^ q.toReal * (ENNReal.ofReal t)⁻¹ :=
      lintegral_iSup (fun N ↦ by fun_prop) (fun _ _ hN t ↦
        mul_le_mul_left (ENNReal.rpow_le_rpow (mul_le_mul_right (hmono hN t) _) hq.le) _)
    rw [hF, hiSup_lint, ENNReal.iSup_rpow_of_nonneg (ENNReal.toReal_inv q ▸ inv_pos.2 hq).le]

private lemma eMaximalLorentzNorm_tsum_enorm_le [Fact (1 < p)] [Fact (1 ≤ q)]
    (h : ℕ → Lorentz E p q μ) :
    eMaximalLorentzNorm (fun x ↦ ∑' n, ‖h n x‖ₑ) p q μ ≤ ∑' n, ENNReal.ofReal ‖h n‖ := by
  let s : ℕ → α → ℝ := fun N x ↦ ∑ n ∈ Finset.range N, ‖h n x‖
  let S : ℕ → α → ℝ≥0∞ := fun N x ↦ ∑ n ∈ Finset.range N, ‖h n x‖ₑ
  let G : α → ℝ≥0∞ := fun x ↦ ∑' n, ‖h n x‖ₑ
  have hp0 : p ≠ 0 := (zero_lt_one.trans (Fact.out : 1 < p)).ne'; have hq1 : 1 ≤ q := Fact.out
  have hS_eq : ∀ N x, S N x = ‖s N x‖ₑ := fun N x ↦ by
    calc S N x = ∑ n ∈ Finset.range N, ENNReal.ofReal ‖h n x‖ := by
          simp only [S, ← _root_.ofReal_norm]
      _ = ENNReal.ofReal (s N x) := (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _).symm
      _ = ‖s N x‖ₑ := by
        rw [← _root_.ofReal_norm, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  have hS_mono : Monotone S := fun _ _ hN x ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hN)
  have hrearr_sup : ∀ t : ℝ,
      μ.decreasingRearrangement G t = ⨆ N, μ.decreasingRearrangement (S N) t := fun t ↦ by
    refine eq_of_forall_lt_iff fun c ↦ ?_
    rw [Measure.lt_decreasingRearrangement_iff, lt_iSup_iff]
    simp_rw [Measure.lt_decreasingRearrangement_iff]
    rw [show {x | c < G x} = ⋃ N, {x | c < S N x} from by ext x; simp only [mem_ofPred_eq,
      mem_iUnion, G, S, ENNReal.tsum_eq_iSup_nat, lt_iSup_iff], (show Monotone fun N ↦
        {x | c < S N x} from fun _ _ hN x (hx : c < S _ x) ↦
          hx.trans_le (hS_mono hN x)).measure_iUnion, lt_iSup_iff]
  have hmax_sup : ∀ t : ℝ,
      μ.maximalRearrangement G t = ⨆ N, μ.maximalRearrangement (S N) t := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · simp only [μ.maximalRearrangement_of_nonpos _ ht, ← μ.decreasingRearrangement_zero,
        hrearr_sup 0]
    · rw [μ.maximalRearrangement_of_pos _ ht]; simp_rw [μ.maximalRearrangement_of_pos _ ht,
        ← ENNReal.mul_iSup]; congr 1
      rw [funext hrearr_sup, lintegral_iSup (fun N ↦ μ.measurable_decreasingRearrangement _)
        (fun _ _ hN s ↦ μ.decreasingRearrangement_mono (hS_mono hN) s)]
  have hSN_bound : ∀ N, eMaximalLorentzNorm (S N) p q μ ≤ ∑ n ∈ Finset.range N, ‖h n‖ₑ := fun N ↦ by
    induction N with
    | zero => change eMaximalLorentzNorm (0 : α → ℝ≥0∞) p q μ ≤ 0; simp
    | succ N ih =>
      have h_eq : ∀ k, eMaximalLorentzNorm (S k) p q μ = eMaximalLorentzNorm (s k) p q μ := fun k ↦
        (equimeasurableENorm_iff.2 fun _ ↦ by
          simp_rw [eNorm_eq_self, hS_eq]).eMaximalLorentzNorm_eq p q
      have h_eq3 : eMaximalLorentzNorm (fun x ↦ ‖h N x‖) p q μ =
          eMaximalLorentzNorm (h N : α → E) p q μ :=
        (equimeasurableENorm_iff.2 fun _ ↦ by simp).eMaximalLorentzNorm_eq p q
      rw [h_eq (N + 1), show s (N + 1) = s N + fun x ↦ ‖h N x‖ from by ext x; simp [s,
        Finset.sum_range_succ], Finset.sum_range_succ]
      refine (eMaximalLorentzNorm_add_le hp0 hq1 ((Finset.aestronglyMeasurable_sum (Finset.range N)
        fun n _ ↦ (Lorentz.aestronglyMeasurable (h n)).norm).congr (ae_of_all _ fun x ↦ by
        simp [s])) (Lorentz.aestronglyMeasurable (h N)).norm).trans ?_
      rw [← h_eq N, h_eq3, ← enorm_def]; exact add_le_add ih le_rfl
  calc eMaximalLorentzNorm G p q μ ≤ ⨆ N, eMaximalLorentzNorm (S N) p q μ := by
        rw [eMaximalLorentzNorm_eq_rearr]; simp_rw [eMaximalLorentzNorm_eq_rearr]
        rw [show μ.maximalRearrangement (fun x ↦ ‖G x‖ₑ) = fun t ↦
            ⨆ N, μ.maximalRearrangement (fun x ↦ ‖S N x‖ₑ) t from by ext t; simp [hmax_sup t]]
        exact lorentzRearrFunctional_iSup_of_monotone (fun N ↦ μ.measurable_maximalRearrangement _)
          (fun _ _ hN t ↦ μ.maximalRearrangement_mono (fun x ↦ by simpa using hS_mono hN x) t) p q
    _ ≤ ⨆ N, ∑ n ∈ Finset.range N, ‖h n‖ₑ := iSup_mono hSN_bound
    _ = ∑' n, ENNReal.ofReal ‖h n‖ := by
        rw [← ENNReal.tsum_eq_iSup_nat]; simp_rw [enorm_def, ofReal_norm]

private lemma hasSum_half_pow (N : ℕ) :
    HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (N + k)) (2 * (1 / 2 : ℝ) ^ N) := by
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1); norm_num
  simpa only [← pow_add, mul_comm ((1 / 2 : ℝ) ^ N) 2] using hgeom.mul_left ((1 / 2 : ℝ) ^ N)

/-- **Banach completeness of `Lorentz E p q μ` for `1 < p ≤ ∞`, `1 ≤ q ≤ ∞`.** -/
instance instCompleteSpace [CompleteSpace E] [Fact (1 < p)] [Fact (1 ≤ q)] :
    CompleteSpace (Lorentz E p q μ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans (Fact.out : 1 < p)).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  rcases eq_or_ne p ∞ with rfl | hptop
  · rcases eq_or_ne q ∞ with rfl | hqtop
    · let e : Lorentz E ∞ ∞ μ ≃ᵢ Lp E ∞ μ :=
        { toFun := fun f ↦ ⟨(f : α →ₘ[μ] E), by rw [Lp.mem_Lp_iff_eLpNorm_lt_top_of_ne_zero hp0,
            eLpNorm_exponent_top (Lorentz.aestronglyMeasurable f),
            ← eLorentzNorm_top_top_eq_eLpNormEssSup]; exact eLorentzNorm_lt_top f⟩
          invFun := fun g ↦ ⟨(g : α →ₘ[μ] E), by
            rw [mem_Lorentz_iff_eLorentzNorm_lt_top, eLorentzNorm_top_top_eq_eLpNormEssSup,
              ← eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]; exact Lp.eLpNorm_lt_top g⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          isometry_toFun := Isometry.of_dist_eq fun f g ↦ by
            rw [Lp.dist_def, dist_def]; refine congrArg ENNReal.toReal ?_
            rw [eLpNorm_congr_ae (coeFn_sub f g).symm,
              eLpNorm_exponent_top (Lorentz.aestronglyMeasurable (f - g)),
              ← eMaximalLorentzNorm_top_top_eq_eLpNormEssSup]
            exact eMaximalLorentzNorm_congr_ae (coeFn_sub f g) ∞ ∞ }
      exact e.completeSpace_iff.2 inferInstance
    · have : Subsingleton (Lorentz E ∞ q μ) := subsingleton_lorentz_top_left hq0 hqtop
      infer_instance
  · refine Metric.complete_of_convergent_controlled_sequences (fun n ↦ (1 / 2 : ℝ) ^ n)
      (fun n ↦ by positivity) fun u hu ↦ ?_
    let g : ℕ → Lorentz E p q μ := fun n ↦ u (n + 1) - u n
    have hg_norm : ∀ n, ‖g n‖ < (1 / 2 : ℝ) ^ n := fun n ↦ by
      simpa only [g, dist_eq_norm, neg_add_eq_sub] using hu n (n + 1) n (Nat.le_succ n) le_rfl
    have hg_tsum_lt : ∑' n, ENNReal.ofReal ‖g n‖ < ∞ := by
      have h0 := hasSum_half_pow 0; simp only [zero_add] at h0
      exact (tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal (hg_norm n).le).trans_lt <| by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h0.summable, h0.tsum_eq]
        norm_num
    let G : α → ℝ≥0∞ := fun x ↦ ∑' n, ‖g n x‖ₑ
    have hG_weak : eLorentzNorm G p ∞ μ < ∞ :=
      (eLorentzNorm_le_of_exponent_le G hp0 hptop hq0 le_top μ).trans_lt (ENNReal.mul_lt_top
        ENNReal.ofReal_lt_top ((eLorentzNorm_le_eMaximalLorentzNorm G p q μ).trans_lt
          ((eMaximalLorentzNorm_tsum_enorm_le g).trans_lt hg_tsum_lt)))
    have hG_fin : ∀ᵐ x ∂μ, G x < ∞ := by
      rw [ae_iff]
      have htend_inv : Tendsto (fun n : ℕ ↦ (ENNReal.ofReal ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
        have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [ENNReal.ofReal_zero] using
          (ENNReal.tendsto_ofReal hreal).congr fun n ↦ ENNReal.ofReal_inv_of_pos (by positivity)
      have htend : Tendsto (fun n : ℕ ↦ (eLorentzNorm G p ∞ μ /
          ENNReal.ofReal ((n : ℝ) + 1)) ^ p.toReal) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp0 hptop)] using
          (ENNReal.Tendsto.const_mul htend_inv (Or.inr hG_weak.ne)).ennrpow_const p.toReal
      refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend
        (Eventually.of_forall fun n ↦ (measure_mono fun x hx ↦ ?_).trans
          (meas_enorm_gt_le_div_eLorentzNorm_top G hp0 hptop (by positivity) μ))) zero_le
      rw [mem_ofPred_eq, not_lt, top_le_iff] at hx; rw [mem_ofPred_eq, eNorm_eq_self, hx]
      exact ENNReal.ofReal_lt_top
    have hsum_ae : ∀ᵐ x ∂μ, Summable fun n ↦ (g n : α → E) x :=
      hG_fin.mono fun x hx ↦ .of_nnNorm <| ENNReal.tsum_coe_ne_top_iff_summable.mp hx.ne
    have htel_ae : ∀ᵐ x ∂μ, ∀ N, u N x = u 0 x + ∑ n ∈ Finset.range N, (g n : α → E) x :=
      (ae_all_iff.2 fun n ↦ coeFn_sub (u (n + 1)) (u n)).mono fun x hx N ↦ by
        rw [Finset.sum_congr rfl fun n _ ↦ by simpa only [g, Pi.sub_apply] using hx n,
          Finset.sum_range_sub (fun m ↦ u m x) N, add_sub_cancel]
    let f : α → E := fun x ↦ u 0 x + ∑' n, (g n : α → E) x
    have hf_lim_ae : ∀ᵐ x ∂μ, Tendsto (fun N ↦ u N x) atTop (𝓝 (f x)) := by
      filter_upwards [hsum_ae, htel_ae] with x hx_sum hx_tel
      rw [show (fun N ↦ u N x) = fun N ↦ u 0 x + ∑ n ∈ Finset.range N, (g n : α → E) x from
        funext hx_tel]; exact tendsto_const_nhds.add hx_sum.hasSum.tendsto_sum_nat
    have htail_bound : ∀ N, eMaximalLorentzNorm (f - ⇑(u N)) p q μ ≤
        ∑' k, ENNReal.ofReal ‖g (N + k)‖ := fun N ↦ by
      refine (eMaximalLorentzNorm_mono_ae ?_ p q).trans (eMaximalLorentzNorm_tsum_enorm_le _)
      filter_upwards [hsum_ae, htel_ae] with x hx_sum hx_tel
      have hsub : (f - ⇑(u N)) x = ∑' k, (g (N + k) : α → E) x := by
        dsimp only [Pi.sub_apply, f]; rw [hx_tel N, add_sub_add_left_eq_sub,
          ← hx_sum.sum_add_tsum_nat_add N, add_sub_cancel_left]
        congr 1; ext k; rw [add_comm N k]
      rw [hsub]; exact eNorm_tsum_le_tsum_eNorm
    have hf_mem : MemLorentz f p q μ := by simpa [sub_add_cancel] using (memLorentz_iff.2
      ⟨(aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ Lorentz.aestronglyMeasurable (u N))
        hf_lim_ae).sub (Lorentz.aestronglyMeasurable (u 0)),
        (eLorentzNorm_le_eMaximalLorentzNorm _ p q μ).trans_lt
          ((htail_bound 0).trans_lt (by simpa using hg_tsum_lt))⟩).add (Lorentz.memLorentz (u 0))
    refine ⟨hf_mem.toLorentz f, tendsto_iff_dist_tendsto_zero.2 ?_⟩
    have hdist_le : ∀ N, dist (u N) (hf_mem.toLorentz f) ≤ 2 * (1 / 2 : ℝ) ^ N := fun N ↦ by
      rw [dist_comm, dist_def, eMaximalLorentzNorm_congr_ae (hf_mem.coeFn_toLorentz.sub ae_eq_rfl)]
      have hhas := hasSum_half_pow N
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((htail_bound N).trans ?_)
      rw [← hhas.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hhas.summable]
      exact tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (hg_norm (N + k)).le
    exact squeeze_zero (fun _ ↦ dist_nonneg) hdist_le <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 : ℝ)
end BanachStructure

section EquivalenceAndOperators
variable {α β 𝕜 E : Type*} [MeasurableSpace α] [MeasurableSpace β] {p q : ℝ≥0∞}
/-- **Diagonal equivalence `L^{p,p}(μ; E) ≃L[𝕜] L^p(μ; E)`** for `1 < p ≤ ∞`. -/
def equivLp (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : ℝ≥0∞) [Fact (1 < p)] (μ : Measure α) : Lorentz E p p μ ≃L[𝕜] Lp E p μ :=
  ({ toFun := fun f ↦ ⟨(f : α →ₘ[μ] E), by rw [Lp.mem_Lp_iff_eLpNorm_lt_top_of_ne_zero
      (zero_lt_one.trans (Fact.out : 1 < p)).ne',
      ← eLorentzNorm_same_eq_eLpNorm (Lorentz.aestronglyMeasurable f)]; exact eLorentzNorm_lt_top f⟩
     invFun := fun g ↦ ⟨(g : α →ₘ[μ] E), by rw [mem_Lorentz_iff_eLorentzNorm_lt_top,
      eLorentzNorm_same_eq_eLpNorm (Lp.aestronglyMeasurable g)]; exact Lp.eLpNorm_lt_top g⟩
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : Lorentz E p p μ ≃ₗ[𝕜] Lp E p μ).toContinuousLinearEquivOfBounds
    1 (if p = ∞ then 1 else p.toReal / (p.toReal - 1))
    (fun f ↦ by
      rw [one_mul, Lp.norm_def, norm_def]; change (eLpNorm (⇑(f : α →ₘ[μ] E)) p μ).toReal ≤ _
      rw [← eLorentzNorm_same_eq_eLpNorm (Lorentz.aestronglyMeasurable f)]
      exact ENNReal.toReal_mono (eMaximalLorentzNorm_ne_top f)
        (eLorentzNorm_le_eMaximalLorentzNorm f p p μ))
    (fun g ↦ by
      rw [norm_def, Lp.norm_def]; change (eMaximalLorentzNorm (⇑(g : α →ₘ[μ] E)) p p μ).toReal ≤ _
      have hC : 0 ≤ (if p = ∞ then (1 : ℝ) else p.toReal / (p.toReal - 1)) := by
        split_ifs with h
        · exact zero_le_one
        · have hp : 1 < p.toReal := ENNReal.toReal_one ▸
            (ENNReal.toReal_lt_toReal ENNReal.one_ne_top h).2 Fact.out
          exact div_nonneg (zero_le_one.trans hp.le) (sub_nonneg.2 hp.le)
      refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC ENNReal.toReal_nonneg) ?_
      have hle := (eLorentzNorm_same_eq_eLpNorm (Lp.aestronglyMeasurable g) p) ▸
        eMaximalLorentzNorm_le_const_mul_eLorentzNorm (Fact.out : 1 < p) (Fact.out : 1 ≤ p)
          (g : α → E) μ
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
      exact hle.trans_eq (by congr 1; split_ifs <;> simp))

/-- Coercion and norm comparison lemmas for `equivLp`. -/
@[simp] theorem equivLp_apply [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : ℝ≥0∞) [Fact (1 < p)] (μ : Measure α) (f : Lorentz E p p μ) :
    (equivLp 𝕜 E p μ f : α →ₘ[μ] E) = (f : α →ₘ[μ] E) := rfl

@[simp] theorem equivLp_symm_apply [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (p : ℝ≥0∞) [Fact (1 < p)] (μ : Measure α) (g : Lp E p μ) :
    ((equivLp 𝕜 E p μ).symm g : α →ₘ[μ] E) = (g : α →ₘ[μ] E) := rfl

theorem coeFn_equivLp [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : ℝ≥0∞) [Fact (1 < p)] (μ : Measure α) (f : Lorentz E p p μ) :
    ⇑(equivLp 𝕜 E p μ f) = ⇑f := rfl

theorem coeFn_equivLp_symm [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : ℝ≥0∞) [Fact (1 < p)] (μ : Measure α) (g : Lp E p μ) :
    ⇑((equivLp 𝕜 E p μ).symm g) = ⇑g := rfl

theorem norm_equivLp_apply_le [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : ℝ≥0∞) [Fact (1 < p)] (μ : Measure α) (f : Lorentz E p p μ) :
    ‖equivLp 𝕜 E p μ f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, norm_def, coeFn_equivLp, ← eLorentzNorm_same_eq_eLpNorm
    (Lorentz.aestronglyMeasurable f)]
  exact ENNReal.toReal_mono (eMaximalLorentzNorm_ne_top f)
    (eLorentzNorm_le_eMaximalLorentzNorm f p p μ)

/-- Indicator of a finite-measure measurable set as an element of `Lorentz E p q μ`. -/
def indicatorConst {μ : Measure α} [NormedAddCommGroup E] (p q : ℝ≥0∞) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (hpq : p = ∞ → q = ∞) (c : E) : Lorentz E p q μ :=
  MemLorentz.toLorentz (s.indicator fun _ ↦ c) <| memLorentz_iff.2
    ⟨aestronglyMeasurable_const.indicator hs, by
      by_cases hp0 : p = 0; · simp [hp0]
      by_cases hq0 : q = 0; · simp [hq0]
      rcases eq_or_ne p ∞ with rfl | hptop
      · obtain rfl := hpq rfl; rw [eLorentzNorm_top_top_eq_eLpNormEssSup]
        exact (eLpNormEssSup_le_of_ae_eNorm_bound (C := ‖c‖ₑ) (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ s <;> simp [hx])).trans_lt eNorm_lt_top
      · rcases eq_or_ne q ∞ with rfl | hqtop
        · rw [eLorentzNorm_indicator_top_right s c hp0 hptop μ]
          exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hμs)
            eNorm_lt_top
        · rw [eLorentzNorm_indicator s c hp0 hptop hq0 hqtop μ]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg
            ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
            (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hμs)) eNorm_lt_top⟩

/-- Coercion, nullity, and norm evaluation for `indicatorConst`. -/
theorem coeFn_indicatorConst {μ : Measure α} [NormedAddCommGroup E] (p q : ℝ≥0∞) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (hpq : p = ∞ → q = ∞) (c : E) :
    ⇑(indicatorConst p q hs hμs hpq c) =ᵐ[μ] s.indicator fun _ ↦ c := MemLorentz.coeFn_toLorentz _

theorem indicatorConst_eq_zero_iff {μ : Measure α} [NormedAddCommGroup E] (p q : ℝ≥0∞)
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (hpq : p = ∞ → q = ∞) (c : E) :
    indicatorConst p q hs hμs hpq c = 0 ↔ μ s = 0 ∨ c = 0 := by
  rw [eq_zero_iff_ae_eq_zero]; refine (EventuallyEq.congr_left
    (coeFn_indicatorConst p q hs hμs hpq c)).trans ?_; rw [EventuallyEq, ae_iff]
  by_cases hc : c = 0
  · simp [hc]
  · simp only [Pi.zero_apply, hc, or_false]; rw [show {a | ¬ s.indicator (fun _ ↦ c) a = 0} = s
      from by ext a; by_cases ha : a ∈ s <;> simp [ha, hc]]

theorem eLorentzNorm_indicatorConst {μ : Measure α} [NormedAddCommGroup E] (p q : ℝ≥0∞)
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (hpq : p = ∞ → q = ∞) (c : E) :
    eLorentzNorm (indicatorConst p q hs hμs hpq c) p q μ =
      eLorentzNorm (s.indicator fun _ ↦ c) p q μ :=
  eLorentzNorm_congr_ae (coeFn_indicatorConst p q hs hμs hpq c) p q

@[simp] theorem indicatorConst_empty {μ : Measure α} [NormedAddCommGroup E] (p q : ℝ≥0∞)
    (hpq : p = ∞ → q = ∞) (c : E) :
    indicatorConst p q MeasurableSet.empty (by simp : μ ∅ ≠ ∞) hpq c = 0 := by
  simp [indicatorConst_eq_zero_iff]
section Multiplier
variable {μ : Measure α} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
private lemma ae_enorm_smul_le_eLpNorm_top {u : α → 𝕜} (hu : MemLp u ∞ μ) (f : Lorentz E p q μ) :
    ∀ᵐ x ∂μ, ‖u x • f x‖ₑ ≤ ‖(fun x ↦ eLpNorm u ∞ μ * ‖f x‖ₑ) x‖ₑ := by
  filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := μ)] with x hx
  rw [eNorm_eq_self, eNorm_smul, eLpNorm_exponent_top hu.aestronglyMeasurable]
  exact mul_le_mul_left hx _

/-- Pointwise multiplication by an `L^∞` function preserves `MemLorentz`. -/
theorem _root_.MeasureTheory.MemLorentz.smul_of_memLp_top {u : α → 𝕜} (hu : MemLp u ∞ μ)
    (f : Lorentz E p q μ) : MemLorentz (fun x ↦ u x • f x) p q μ := by
  refine memLorentz_iff.2 ⟨hu.aestronglyMeasurable.smul (Lorentz.aestronglyMeasurable f),
    (eLorentzNorm_mono_ae (ae_enorm_smul_le_eLpNorm_top hu f) p q).trans_lt ?_⟩
  rw [eLorentzNorm_eq_rearr,
    show μ.decreasingRearrangement (‖(fun x ↦ eLpNorm u ∞ μ * ‖f x‖ₑ) ·‖ₑ) =
      fun s ↦ eLpNorm u ∞ μ * μ.decreasingRearrangement (‖f ·‖ₑ) s from by
        ext s; simpa using μ.decreasingRearrangement_const_mul (‖f ·‖ₑ) (eLpNorm u ∞ μ) s,
    lorentzRearrFunctional_const_mul (μ.measurable_decreasingRearrangement _),
    ← eLorentzNorm_eq_rearr]
  exact ENNReal.mul_lt_top hu.eLpNorm_lt_top (eLorentzNorm_lt_top f)

/-- Calderón norm bound for pointwise `L^∞` multiplication. -/
theorem eMaximalLorentzNorm_smul_le_of_memLp_top {u : α → 𝕜} (hu : MemLp u ∞ μ)
    (f : Lorentz E p q μ) :
    eMaximalLorentzNorm (fun x ↦ u x • f x) p q μ ≤
      eLpNorm u ∞ μ * eMaximalLorentzNorm f p q μ := by
  refine (eMaximalLorentzNorm_mono_ae (ae_enorm_smul_le_eLpNorm_top hu f) p q).trans_eq ?_
  rw [eMaximalLorentzNorm_eq_rearr,
    show μ.maximalRearrangement (‖(fun x ↦ eLpNorm u ∞ μ * ‖f x‖ₑ) ·‖ₑ) =
      fun s ↦ eLpNorm u ∞ μ * μ.maximalRearrangement (‖f ·‖ₑ) s from by
        ext s; simpa using μ.maximalRearrangement_const_mul (‖f ·‖ₑ) (eLpNorm u ∞ μ) s,
    lorentzRearrFunctional_const_mul (μ.measurable_maximalRearrangement _),
    ← eMaximalLorentzNorm_eq_rearr]
variable [Fact (1 < p)] [Fact (1 ≤ q)]
/-- **Bounded multiplication operator** `M_u : L^{p,q}(μ; E) →L[𝕜] L^{p,q}(μ; E)`. -/
def mulCLM (u : α → 𝕜) (hu : MemLp u ∞ μ) : Lorentz E p q μ →L[𝕜] Lorentz E p q μ :=
  let toL (f : Lorentz E p q μ) : Lorentz E p q μ :=
    (MemLorentz.smul_of_memLp_top hu f).toLorentz (fun x ↦ u x • f x)
  LinearMap.mkContinuous
    { toFun := toL
      map_add' := fun f g ↦ ext <| by
        filter_upwards [(MemLorentz.smul_of_memLp_top hu (f + g)).coeFn_toLorentz, coeFn_add
          (toL f) (toL g), (MemLorentz.smul_of_memLp_top hu f).coeFn_toLorentz,
          (MemLorentz.smul_of_memLp_top hu g).coeFn_toLorentz, coeFn_add f g] with
            x h1 h2 h3 h4 ha; simp only [toL, h1, h2, Pi.add_apply, h3, h4, ha, smul_add]
      map_smul' := fun c f ↦ ext <| by
        filter_upwards [(MemLorentz.smul_of_memLp_top hu (c • f)).coeFn_toLorentz, coeFn_smul c
          (toL f), (MemLorentz.smul_of_memLp_top hu f).coeFn_toLorentz, coeFn_smul c f] with
            x h1 h2 h3 hs; dsimp only [toL, RingHom.id_apply] at h1 h2 h3 ⊢
        rw [h1, h2, Pi.smul_apply, h3, hs, Pi.smul_apply, smul_comm] }
    (eLpNorm u ∞ μ).toReal fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, toL]; rw [norm_toLorentz, norm_def]
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_ne_top
        (eMaximalLorentzNorm_ne_top f)) (eMaximalLorentzNorm_smul_le_of_memLp_top hu f)).trans_eq
        ENNReal.toReal_mul

/-- Representative, congruence, norm bound, and algebraic laws for `mulCLM`. -/
theorem coeFn_mulCLM (u : α → 𝕜) (hu : MemLp u ∞ μ) (f : Lorentz E p q μ) :
    ⇑(mulCLM u hu f) =ᵐ[μ] fun x ↦ u x • f x := (MemLorentz.smul_of_memLp_top hu f).coeFn_toLorentz

theorem mulCLM_congr_ae {u v : α → 𝕜} (hu : MemLp u ∞ μ) (hv : MemLp v ∞ μ) (huv : u =ᵐ[μ] v) :
    (mulCLM u hu : Lorentz E p q μ →L[𝕜] Lorentz E p q μ) = mulCLM v hv := by
  ext1 f; refine ext ?_; filter_upwards [coeFn_mulCLM u hu f, coeFn_mulCLM v hv f, huv] with
    x h1 h2 h3; rw [h1, h2, h3]

theorem norm_mulCLM_le (u : α → 𝕜) (hu : MemLp u ∞ μ) :
    ‖(mulCLM u hu : Lorentz E p q μ →L[𝕜] Lorentz E p q μ)‖ ≤ (eLpNorm u ∞ μ).toReal :=
  ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f ↦ by
    rw [norm_def, norm_def, eMaximalLorentzNorm_congr_ae (coeFn_mulCLM u hu f)]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_ne_top
      (eMaximalLorentzNorm_ne_top f)) (eMaximalLorentzNorm_smul_le_of_memLp_top hu f)).trans_eq
      ENNReal.toReal_mul

@[simp] theorem mulCLM_zero :
    (mulCLM (0 : α → 𝕜) MemLp.zero : Lorentz E p q μ →L[𝕜] Lorentz E p q μ) = 0 := by
  ext1 f; refine eq_zero_iff_ae_eq_zero.2 ?_
  filter_upwards [coeFn_mulCLM (0 : α → 𝕜) MemLp.zero f] with x hx; simpa using hx

@[simp] theorem mulCLM_one : (mulCLM (1 : α → 𝕜) (memLp_top_const (1 : 𝕜)) :
    Lorentz E p q μ →L[𝕜] Lorentz E p q μ) = ContinuousLinearMap.id 𝕜 (Lorentz E p q μ) := by
  ext1 f; refine ext ?_
  filter_upwards [coeFn_mulCLM (1 : α → 𝕜) (memLp_top_const (1 : 𝕜)) f] with x hx; simpa using hx

theorem mulCLM_mul {u v : α → 𝕜} (hu : MemLp u ∞ μ) (hv : MemLp v ∞ μ) :
    (mulCLM (u * v) (hu.mul hv) : Lorentz E p q μ →L[𝕜] Lorentz E p q μ) =
      (mulCLM u hu).comp (mulCLM v hv) := by
  ext1 f; refine ext ?_; rw [ContinuousLinearMap.comp_apply]
  filter_upwards [coeFn_mulCLM (u * v) (hu.mul hv) f, coeFn_mulCLM u hu (mulCLM v hv f),
    coeFn_mulCLM v hv f] with x h1 h2 h3; simp only [h1, h2, h3, Pi.mul_apply, mul_smul]

/-- On a `σ`-finite measure space with nontrivial target `E` and `p = ∞ → q = ∞`, two `L^∞`
multipliers induce the same operator on `L^{p,q}(μ; E)` iff they agree `μ`-almost everywhere. -/
theorem mulCLM_eq_iff [SigmaFinite μ] [Nontrivial E] (hpq : p = ∞ → q = ∞)
    {u v : α → 𝕜} (hu : MemLp u ∞ μ) (hv : MemLp v ∞ μ) :
    (mulCLM u hu : Lorentz E p q μ →L[𝕜] Lorentz E p q μ) = mulCLM v hv ↔ u =ᵐ[μ] v := by
  refine ⟨fun h ↦ ?_, mulCLM_congr_ae hu hv⟩; obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  have hae_n : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∈ spanningSets μ n → u x = v x := fun n ↦ by
    let f : Lorentz E p q μ := indicatorConst p q (measurableSet_spanningSets μ n)
      (measure_spanningSets_lt_top μ n).ne hpq e₀
    have hfae : (fun x ↦ u x • f x) =ᵐ[μ] (fun x ↦ v x • f x) :=
      (coeFn_mulCLM u hu f).symm.trans ((by rw [DFunLike.congr_fun h f] : ⇑(mulCLM u hu f) =ᵐ[μ]
        ⇑(mulCLM v hv f)).trans (coeFn_mulCLM v hv f))
    filter_upwards [hfae, coeFn_indicatorConst p q (measurableSet_spanningSets μ n)
      (measure_spanningSets_lt_top μ n).ne hpq e₀] with x hmul hind hmem
    rw [hind, indicator_of_mem hmem, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at hmul
    exact sub_eq_zero.1 (hmul.resolve_right he₀)
  filter_upwards [ae_all_iff.2 hae_n] with x hx
  obtain ⟨n, hn⟩ := mem_iUnion.1 (iUnion_spanningSets μ ▸ mem_univ x); exact hx n hn
end Multiplier
section CompOfMapLeSmul
variable {γ : Type*} [MeasurableSpace γ] [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [Fact (1 < p)] [Fact (1 ≤ q)] {μ : Measure α} {ν : Measure β} {κ : Measure γ}
/-- **Bounded precomposition operator** `C_T : L^{p,q}(ν; E) →L[𝕜] L^{p,q}(μ; E)`. -/
def compOfMapLeSmul {C : ℝ≥0∞} (T : α → β) (hT : Measurable T) (hC : C ≠ ∞)
    (hmap : μ.map T ≤ C • ν) : Lorentz E p q ν →L[𝕜] Lorentz E p q μ :=
  let hqmp : QuasiMeasurePreserving T μ ν :=
    ⟨hT.aemeasurable, Measure.absolutelyContinuous_of_le_smul hmap⟩
  let toL (g : Lorentz E p q ν) : Lorentz E p q μ := ⟨g.val.compQuasiMeasurePreserving T hqmp, by
    rw [mem_Lorentz_iff_eLorentzNorm_lt_top,
      eLorentzNorm_congr_ae (g.val.coeFn_compQuasiMeasurePreserving hqmp) p q]
    exact (eLorentzNorm_comp_le_of_map_le_smul hT hC hmap g p q).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hC) (eLorentzNorm_lt_top g))⟩
  LinearMap.mkContinuous
    { toFun := toL
      map_add' := fun g₁ g₂ ↦ ext <| by
        filter_upwards [((g₁ + g₂ : Lorentz E p q ν).val.coeFn_compQuasiMeasurePreserving hqmp),
          coeFn_add (toL g₁) (toL g₂), g₁.val.coeFn_compQuasiMeasurePreserving hqmp,
          g₂.val.coeFn_compQuasiMeasurePreserving hqmp, hqmp.ae (coeFn_add g₁ g₂)] with
            x h1 h2 h3 h4 ha; simp only [toL, h1, h2, Pi.add_apply, h3, h4, Function.comp_apply, ha]
      map_smul' := fun c g ↦ ext <| by
        filter_upwards [((c • g : Lorentz E p q ν).val.coeFn_compQuasiMeasurePreserving hqmp),
          coeFn_smul c (toL g), g.val.coeFn_compQuasiMeasurePreserving hqmp,
          hqmp.ae (coeFn_smul c g)] with x h1 h2 h3 hs
        simp only [toL, RingHom.id_apply, h1, h2, Pi.smul_apply, h3, Function.comp_apply, hs] }
    (C.toReal ^ (p⁻¹).toReal) fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, toL]; rw [norm_def, norm_def]
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg
        ENNReal.toReal_nonneg hC).ne (eMaximalLorentzNorm_ne_top g))
        ((eMaximalLorentzNorm_congr_ae (g.val.coeFn_compQuasiMeasurePreserving hqmp) p q).trans_le
          (eMaximalLorentzNorm_comp_le_of_map_le_smul hT hC hmap g p q))).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_rpow])

/-- Representative, norm bound, identity, and contravariant functoriality for `compOfMapLeSmul`. -/
theorem coeFn_compOfMapLeSmul {C : ℝ≥0∞} (T : α → β) (hT : Measurable T) (hC : C ≠ ∞)
    (hmap : μ.map T ≤ C • ν) (g : Lorentz E p q ν) :
    ⇑(compOfMapLeSmul (𝕜 := 𝕜) T hT hC hmap g) =ᵐ[μ] g ∘ T :=
  g.val.coeFn_compQuasiMeasurePreserving
    ⟨hT.aemeasurable, Measure.absolutelyContinuous_of_le_smul hmap⟩

theorem norm_compOfMapLeSmul_le {C : ℝ≥0∞} (T : α → β) (hT : Measurable T) (hC : C ≠ ∞)
    (hmap : μ.map T ≤ C • ν) :
    ‖(compOfMapLeSmul T hT hC hmap : Lorentz E p q ν →L[𝕜] Lorentz E p q μ)‖ ≤
      C.toReal ^ (p⁻¹).toReal :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg ENNReal.toReal_nonneg _) fun g ↦ by
    rw [norm_def, norm_def, eMaximalLorentzNorm_congr_ae (coeFn_compOfMapLeSmul (𝕜 := 𝕜) T hT hC
      hmap g)]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg
      ENNReal.toReal_nonneg hC).ne (eMaximalLorentzNorm_ne_top g))
      (eMaximalLorentzNorm_comp_le_of_map_le_smul hT hC hmap g p q)).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_rpow])

theorem compOfMapLeSmul_id_of_le {C : ℝ≥0∞} (hC : C ≠ ∞) (hmap : μ.map id ≤ C • μ) :
    (compOfMapLeSmul id measurable_id hC hmap : Lorentz E p q μ →L[𝕜] Lorentz E p q μ) =
      ContinuousLinearMap.id 𝕜 (Lorentz E p q μ) := by
  ext1 g; exact ext (coeFn_compOfMapLeSmul id measurable_id hC hmap g)

@[simp] theorem compOfMapLeSmul_id : (compOfMapLeSmul (μ := μ) (ν := μ) id measurable_id
    ENNReal.one_ne_top (by rw [Measure.map_id, one_smul]) :
    Lorentz E p q μ →L[𝕜] Lorentz E p q μ) = ContinuousLinearMap.id 𝕜 (Lorentz E p q μ) :=
  compOfMapLeSmul_id_of_le _ _

theorem compOfMapLeSmul_comp_of_le {C₁ C₂ C₁₂ : ℝ≥0∞} {T₁ : α → β} {T₂ : β → γ}
    (hT₁ : Measurable T₁) (hC₁ : C₁ ≠ ∞) (hmap₁ : μ.map T₁ ≤ C₁ • ν)
    (hT₂ : Measurable T₂) (hC₂ : C₂ ≠ ∞) (hmap₂ : ν.map T₂ ≤ C₂ • κ)
    (hC₁₂ : C₁₂ ≠ ∞) (hmap₁₂ : μ.map (T₂ ∘ T₁) ≤ C₁₂ • κ) :
    (compOfMapLeSmul (T₂ ∘ T₁) (hT₂.comp hT₁) hC₁₂ hmap₁₂ :
        Lorentz E p q κ →L[𝕜] Lorentz E p q μ) =
      (compOfMapLeSmul T₁ hT₁ hC₁ hmap₁).comp (compOfMapLeSmul T₂ hT₂ hC₂ hmap₂) := by
  ext1 g; rw [ContinuousLinearMap.comp_apply]
  have hqmp₁ : QuasiMeasurePreserving T₁ μ ν :=
    ⟨hT₁.aemeasurable, Measure.absolutelyContinuous_of_le_smul hmap₁⟩
  refine ext ?_; filter_upwards [coeFn_compOfMapLeSmul (𝕜 := 𝕜) (T₂ ∘ T₁) (hT₂.comp hT₁) hC₁₂
    hmap₁₂ g, coeFn_compOfMapLeSmul (𝕜 := 𝕜) T₁ hT₁ hC₁ hmap₁
      (compOfMapLeSmul (𝕜 := 𝕜) T₂ hT₂ hC₂ hmap₂ g),
    hqmp₁.ae (coeFn_compOfMapLeSmul (𝕜 := 𝕜) T₂ hT₂ hC₂ hmap₂ g)] with x h1 h2 h3
  simp only [h1, h2, Function.comp_apply, h3]

theorem compOfMapLeSmul_comp {C₁ C₂ : ℝ≥0∞} {T₁ : α → β} {T₂ : β → γ}
    (hT₁ : Measurable T₁) (hC₁ : C₁ ≠ ∞) (hmap₁ : μ.map T₁ ≤ C₁ • ν)
    (hT₂ : Measurable T₂) (hC₂ : C₂ ≠ ∞) (hmap₂ : ν.map T₂ ≤ C₂ • κ) :
    (compOfMapLeSmul (μ := μ) (ν := κ) (T₂ ∘ T₁) (hT₂.comp hT₁) (ENNReal.mul_ne_top hC₁ hC₂)
        (by rw [← Measure.map_map hT₂ hT₁]; refine (Measure.map_mono hmap₁ hT₂).trans ?_
            rw [Measure.map_smul _ hT₂.aemeasurable]; refine Measure.le_iff'.2 fun s ↦ ?_
            simp only [smul_apply, smul_eq_mul]
            exact (mul_le_mul_of_nonneg_left (hmap₂ s) zero_le).trans_eq
              (mul_assoc C₁ C₂ (κ s)).symm) : Lorentz E p q κ →L[𝕜] Lorentz E p q μ) =
      (compOfMapLeSmul T₁ hT₁ hC₁ hmap₁).comp (compOfMapLeSmul T₂ hT₂ hC₂ hmap₂) :=
  compOfMapLeSmul_comp_of_le hT₁ hC₁ hmap₁ hT₂ hC₂ hmap₂ _ _
end CompOfMapLeSmul
section Witness
/-- **Non-vacuity and operator witness on `(ℝ, volume)`.** -/
theorem exists_nontrivial_banach_witness [Fact (1 < p)] [Fact (1 ≤ q)] (hpq : p = ∞ → q = ∞) :
    ∃ f : Lorentz ℝ p q volume, f ≠ 0 ∧ 0 < ‖f‖ ∧
      mulCLM (2 : ℝ → ℝ) (memLp_top_const (μ := volume) (2 : ℝ)) f = (2 : ℝ) • f := by
  let f : Lorentz ℝ p q volume := indicatorConst p q measurableSet_Ioo
    (by simp : volume (Ioo (0 : ℝ) 1) ≠ ∞) hpq (1 : ℝ)
  have hf0 : f ≠ 0 := by rw [Ne, indicatorConst_eq_zero_iff]; simp
  refine ⟨f, hf0, norm_pos_iff.2 hf0, ext ?_⟩
  filter_upwards [coeFn_mulCLM (2 : ℝ → ℝ) (memLp_top_const (μ := volume) (2 : ℝ)) f,
    coeFn_smul (2 : ℝ) f] with x h1 h2; simp [h1, h2]
end Witness
end EquivalenceAndOperators
end Lorentz
end MeasureTheory
