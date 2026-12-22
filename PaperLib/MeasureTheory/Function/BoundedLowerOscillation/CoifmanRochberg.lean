module

public import PaperLib.MeasureTheory.Function.BoundedLowerOscillation.Basic
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Integral.Average.Oscillation

/-!
# Coifman--Rochberg Embeddings and Logarithmic Separation for $\mathrm{BLO}$

This module establishes the Coifman--Rochberg comparison theorems linking functions of bounded
lower oscillation ($\mathrm{BLO}$) to $\mathrm{BMO}$ and $L^\infty$ on bounded intervals and on
`ℝ`, together with the canonical logarithmic potentials separating $L^\infty$, $\mathrm{BLO}$, and
$\mathrm{BMO}$:

1. **Coifman--Rochberg bridges between $\mathrm{BLO}$, $\mathrm{BMO}$, and $L^\infty$**: localized
   $\mathrm{BMO}$ seminorm `MeasureTheory.bmoSeminormOn` and its negation symmetry, equivalence of
   ball-based and bounded-interval-based global $\mathrm{BMO}$ and $\mathrm{BLO}$ seminorms on
   `ℝ`, the sharp factor-`2` localized and global embeddings $\mathrm{BLO} \subseteq \mathrm{BMO}$,
   and the symmetric intersection identity
   $\mathrm{BLO}(I_0) \cap (-\mathrm{BLO}(I_0)) = L^\infty(I_0)$ on nondegenerate bounded
   intervals.
2. **Canonical logarithmic separation witnesses**:
   * on `(0, 1)`, `x ↦ -Real.log x` has essential infimum `0`, belongs to $\mathrm{BLO}((0, 1))$
     with exact seminorm `1`, and does not belong to $L^\infty((0, 1))$;
   * on `(0, 1)`, `Real.log` has infinite $\mathrm{BLO}$ seminorm and does not belong to
     $\mathrm{BLO}((0, 1))$, whereas its localized $\mathrm{BMO}$ seminorm agrees with that of
     `-Real.log` and is at most `2`;
   * globally on `ℝ`, the truncated logarithmic potential `x ↦ max 0 (-Real.log |x|)` belongs to
     $\mathrm{BLO}(\mathbb{R}) \setminus L^\infty(\mathbb{R})$ with global $\mathrm{BLO}$ seminorm
     in `[1, 2]`.

## Main declarations

* `MeasureTheory.bmoSeminormOn`, `MeasureTheory.bmoSeminormOn_neg`,
  `MeasureTheory.bmoSeminorm_eq_iSup_isBoundedInterval`, `MeasureTheory.bloSeminorm_eq_iSup_ball`.
* `MeasureTheory.bmoSeminormOn_le_two_mul_bloSeminormOn`,
  `MeasureTheory.bmoSeminorm_le_two_mul_bloSeminorm`, `MeasureTheory.MemBLO.memBMO`,
  `MeasureTheory.memBLOOn_and_memBLOOn_neg_iff_memLp_top`.
* `MeasureTheory.essInf_neg_log_Ioo_zero_one`, `MeasureTheory.memBLOOn_neg_log_Ioo_zero_one`,
  `MeasureTheory.bloSeminormOn_neg_log_Ioo_zero_one`,
  `MeasureTheory.bloSeminormOnReal_neg_log_Ioo_zero_one`,
  `MeasureTheory.not_memLp_top_neg_log_Ioo_zero_one`.
* `MeasureTheory.bloSeminormOn_log_Ioo_zero_one`, `MeasureTheory.not_memBLOOn_log_Ioo_zero_one`,
  `MeasureTheory.bmoSeminormOn_log_Ioo_zero_one_eq_neg_log`,
  `MeasureTheory.bmoSeminormOn_log_Ioo_zero_one_le_two`.
* `MeasureTheory.one_le_bloSeminorm_max_zero_neg_log_abs`,
  `MeasureTheory.bloSeminorm_max_zero_neg_log_abs_le_two`,
  `MeasureTheory.memBLO_max_zero_neg_log_abs`,
  `MeasureTheory.not_memLp_top_max_zero_neg_log_abs`.

## References

* Chao Zhang, *Sharp constants in the one-sided John-Nirenberg inequality for functions of
  bounded lower oscillation*, arXiv:2608.10892 (2026) (source licensed under CC0 1.0).
-/

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Coifman--Rochberg Bridges to BMO and `L^∞` -/

section CoifmanRochbergBridges

/-- Localized $\mathrm{BMO}$ seminorm of `f : ℝ → ℝ` on `I₀ : Set ℝ`. -/
@[expose] public noncomputable def bmoSeminormOn (f : ℝ → ℝ) (I₀ : Set ℝ) : ℝ≥0∞ :=
  ⨆ (I : Set ℝ) (_ : I ⊆ I₀) (_ : IsBoundedInterval I), ⨍⁻ x in I, ‖f x - ⨍ y in I, f y‖ₑ

/-- Definitional unfolding of `MeasureTheory.bmoSeminormOn`. -/
public theorem bmoSeminormOn_def (f : ℝ → ℝ) (I₀ : Set ℝ) :
    bmoSeminormOn f I₀ =
      ⨆ (I : Set ℝ) (_ : I ⊆ I₀) (_ : IsBoundedInterval I),
        ⨍⁻ x in I, ‖f x - ⨍ y in I, f y‖ₑ := rfl

/-- The localized $\mathrm{BMO}$ seminorm is invariant under negation. -/
@[simp]
public theorem bmoSeminormOn_neg (f : ℝ → ℝ) (I₀ : Set ℝ) :
    bmoSeminormOn (-f) I₀ = bmoSeminormOn f I₀ := by
  refine iSup_congr fun I ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  simpa using TauCeti.setLAverage_enorm_const_smul_sub_setAverage
    (μ := volume) (f := f) (-1 : ℝ) I

/-- Equivalence of ball-based `TauCeti.bmoSeminorm` and interval-based supremum on `ℝ`. -/
public theorem bmoSeminorm_eq_iSup_isBoundedInterval (f : ℝ → ℝ) :
    TauCeti.bmoSeminorm f volume =
      ⨆ (I : Set ℝ) (_ : IsBoundedInterval I), ⨍⁻ x in I, ‖f x - ⨍ y in I, f y‖ₑ := by
  refine le_antisymm (TauCeti.bmoSeminorm_le fun c r ↦ ?_) (iSup₂_le fun I hI ↦ ?_)
  · rcases le_or_gt r 0 with hr | hr
    · simp [ball_eq_empty.mpr hr]
    · exact le_iSup₂_of_le (ball c r) (isBoundedInterval_ball c hr) le_rfl
  · obtain ⟨c, ρ, _, _, hae, _, _, _⟩ := hI.exists_ball_ae_eq
    have hrest : volume.restrict I = volume.restrict (ball c ρ) := Measure.restrict_congr_set hae
    rw [hrest]
    exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm f volume c ρ

/-- Equivalence of interval-based `bloSeminorm` and positive-radius ball supremum on `ℝ`. -/
public theorem bloSeminorm_eq_iSup_ball (f : ℝ → ℝ) :
    bloSeminorm f =
      ⨆ (c : ℝ) (r : ℝ) (_ : 0 < r), bloOscillation f (Metric.ball c r) volume := by
  refine le_antisymm (iSup₂_le fun I hI ↦ ?_) (iSup₂_le fun c r ↦ iSup_le fun hr ↦ ?_)
  · obtain ⟨c, r, hr, _, hae, _, _, _⟩ := hI.exists_ball_ae_eq
    rw [bloOscillation_congr_set hae]
    exact le_iSup₂_of_le c r (le_iSup_of_le hr le_rfl)
  · exact bloOscillation_le_bloSeminorm (isBoundedInterval_ball c hr)

/-- **Coifman--Rochberg localized embedding**: `bmoSeminormOn f I₀ ≤ 2 * bloSeminormOn f I₀`. -/
public theorem bmoSeminormOn_le_two_mul_bloSeminormOn (f : ℝ → ℝ) (I₀ : Set ℝ) :
    bmoSeminormOn f I₀ ≤ 2 * bloSeminormOn f I₀ := by
  refine iSup₂_le fun I hsub ↦ iSup_le fun hI ↦ ?_
  rcases eq_top_or_lt_top (bloOscillation f I volume) with htop | hlt
  · have htop_on : bloSeminormOn f I₀ = ∞ :=
      top_unique (htop ▸ bloOscillation_le_bloSeminormOn hsub hI)
    rw [htop_on, ENNReal.mul_top two_ne_zero]
    exact le_top
  · obtain ⟨hfI, hbdd⟩ :=
      (bloOscillation_lt_top_iff hI.volume_pos.ne' hI.volume_lt_top.ne).mp hlt
    let A : ℝ := ⨍ y in I, f y
    let m₀ : ℝ := essInf f (volume.restrict I)
    have hm₀A : m₀ ≤ A := essInf_le_setAverage hI.volume_pos.ne' hI.volume_lt_top.ne hfI hbdd
    have hdiff_int : IntegrableOn (fun x ↦ f x - A) I volume :=
      hfI.sub (integrableOn_const hI.volume_lt_top.ne)
    have hrhs_int : IntegrableOn (fun x ↦ f x + (A - 2 * m₀)) I volume :=
      hfI.add (integrableOn_const hI.volume_lt_top.ne)
    have hae_le : ∀ᵐ x ∂volume.restrict I, ‖f x - A‖ ≤ f x + (A - 2 * m₀) := by
      refine (ae_essInf_le_of_bddBelow hbdd).mono fun x hx ↦ ?_
      rw [Real.norm_eq_abs, show f x - A = (f x - m₀) - (A - m₀) by ring,
        show f x + (A - 2 * m₀) = (f x - m₀) + (A - m₀) by ring]
      exact (abs_sub (f x - m₀) (A - m₀)).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonneg (sub_nonneg.mpr hm₀A)])
    have hint_le : (⨍ x in I, ‖f x - A‖) ≤ 2 * (A - m₀) := by
      have h1 := integral_mono_ae hdiff_int.norm hrhs_int hae_le
      have h2 : (⨍ x in I, (f x + (A - 2 * m₀))) = 2 * (A - m₀) := by
        rw [setAverage_eq, integral_add hfI (integrableOn_const hI.volume_lt_top.ne), smul_add,
          ← setAverage_eq, ← setAverage_eq,
          setAverage_const hI.volume_pos.ne' hI.volume_lt_top.ne]
        dsimp [A]; ring
      calc (⨍ x in I, ‖f x - A‖)
          = (volume.real I)⁻¹ * ∫ x in I, ‖f x - A‖ := by rw [setAverage_eq, smul_eq_mul]
        _ ≤ (volume.real I)⁻¹ * ∫ x in I, (f x + (A - 2 * m₀)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr measureReal_nonneg)
        _ = ⨍ x in I, (f x + (A - 2 * m₀)) := by rw [setAverage_eq, smul_eq_mul]
        _ = 2 * (A - m₀) := h2
    calc (⨍⁻ x in I, ‖f x - A‖ₑ)
        = ENNReal.ofReal (⨍ x in I, ‖f x - A‖) :=
          TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm hdiff_int
      _ ≤ ENNReal.ofReal (2 * (A - m₀)) := ENNReal.ofReal_le_ofReal hint_le
      _ = 2 * ENNReal.ofReal (A - m₀) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      _ = 2 * bloOscillation f I volume := by
          rw [bloOscillation_eq_ofReal_setAverage_sub_essInf hI.volume_pos.ne'
            hI.volume_lt_top.ne hfI hbdd]
      _ ≤ 2 * bloSeminormOn f I₀ := mul_le_mul_right (bloOscillation_le_bloSeminormOn hsub hI) 2

/-- **Coifman--Rochberg global embedding**: `TauCeti.bmoSeminorm f volume ≤ 2 * bloSeminorm f`. -/
public theorem bmoSeminorm_le_two_mul_bloSeminorm (f : ℝ → ℝ) :
    TauCeti.bmoSeminorm f volume ≤ 2 * bloSeminorm f := by
  have hbmo : TauCeti.bmoSeminorm f volume = bmoSeminormOn f univ := by
    rw [bmoSeminorm_eq_iSup_isBoundedInterval, bmoSeminormOn_def]; simp
  have hblo : bloSeminorm f = bloSeminormOn f univ := by simp [bloSeminorm_def, bloSeminormOn_def]
  rw [hbmo, hblo]
  exact bmoSeminormOn_le_two_mul_bloSeminormOn f univ

/-- Every function in `BLO(ℝ)` belongs to `TauCeti.MemBMO f volume`. -/
public theorem MemBLO.memBMO {f : ℝ → ℝ} (hf : MemBLO f) : TauCeti.MemBMO f volume :=
  TauCeti.memBMO_iff.mpr ⟨hf.1, (bmoSeminorm_le_two_mul_bloSeminorm f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.2)⟩

private lemma memBLOOn_of_memLp_top {f : ℝ → ℝ} {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    (hLp : MemLp f ⊤ (volume.restrict I₀)) : MemBLOOn f I₀ := by
  have : Fact (volume I₀ < ∞) := ⟨hI₀.volume_lt_top⟩
  have hf_int : IntegrableOn f I₀ volume := hLp.integrable le_top
  let M : ℝ := (eLpNorm f ⊤ (volume.restrict I₀)).toReal
  have hae_norm : ∀ᵐ x ∂volume.restrict I₀, ‖f x‖ ≤ M := by
    refine (ae_le_eLpNormEssSup (f := f) (μ := volume.restrict I₀)).mono fun x hx ↦ ?_
    have hx' : ENNReal.ofReal ‖f x‖ ≤ ENNReal.ofReal M := by
      rw [ofReal_norm, ENNReal.ofReal_toReal hLp.eLpNorm_lt_top.ne]
      exact hx.trans eLpNormEssSup_le_eLpNorm_top
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx'
  have hle : bloSeminormOn f I₀ ≤ ENNReal.ofReal (2 * M) := by
    rw [bloSeminormOn_def]
    refine iSup₂_le fun I hsub ↦ iSup_le fun hI ↦ ?_
    rw [bloOscillation_of_integrableOn hI.volume_pos.ne' (hf_int.mono_set hsub)]
    have haeI : ∀ᵐ y ∂volume.restrict I, ‖f y‖ ≤ M :=
      ae_restrict_of_ae_restrict_of_subset hsub hae_norm
    have havg : ‖⨍ z in I, f z‖ ≤ M := by
      have hint_norm := integral_mono_ae (hf_int.mono_set hsub).norm
        (integrableOn_const hI.volume_lt_top.ne) haeI
      calc ‖⨍ z in I, f z‖
          = (volume.real I)⁻¹ * ‖∫ z in I, f z‖ := by
            rw [setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
        _ ≤ (volume.real I)⁻¹ * ∫ z in I, M :=
            mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm f).trans hint_norm)
              (inv_nonneg.mpr measureReal_nonneg)
        _ = ⨍ z in I, M := by rw [setAverage_eq, smul_eq_mul]
        _ = M := setAverage_const hI.volume_pos.ne' hI.volume_lt_top.ne M
    refine essSup_le_of_ae_le _ (haeI.mono fun y hy ↦ ENNReal.ofReal_le_ofReal ?_)
    rw [Real.norm_eq_abs] at hy havg
    linarith [abs_le.mp hy, abs_le.mp havg]
  exact ⟨hf_int, hle.trans_lt ENNReal.ofReal_lt_top⟩

/-- **Coifman--Rochberg characterization of `BLO(I₀) ∩ (-BLO(I₀))`**: on any bounded interval `I₀`,
`MemBLOOn f I₀ ∧ MemBLOOn (-f) I₀` holds iff `MemLp f ⊤ (volume.restrict I₀)`. -/
public theorem memBLOOn_and_memBLOOn_neg_iff_memLp_top {f : ℝ → ℝ} {I₀ : Set ℝ}
    (hI₀ : IsBoundedInterval I₀) :
    (MemBLOOn f I₀ ∧ MemBLOOn (-f) I₀) ↔ MemLp f ⊤ (volume.restrict I₀) := by
  refine ⟨fun ⟨hf, hneg⟩ ↦ ?_,
    fun hLp ↦ ⟨memBLOOn_of_memLp_top hI₀ hLp, memBLOOn_of_memLp_top hI₀ hLp.neg⟩⟩
  obtain ⟨m₁, hm₁⟩ := hf.bddBelow_ae_restrict Subset.rfl hI₀
  obtain ⟨m₂, hm₂⟩ := hneg.bddBelow_ae_restrict Subset.rfl hI₀
  refine memLp_top_of_bound hf.1.aestronglyMeasurable (max |m₁| |m₂|) ?_
  filter_upwards [hm₁, hm₂] with x hx₁ hx₂
  rw [Pi.neg_apply] at hx₂
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le m₁, le_max_left |m₁| |m₂|],
    by linarith [neg_abs_le m₂, le_max_right |m₁| |m₂|]⟩

end CoifmanRochbergBridges

/-! ### 2. Canonical Logarithmic Separation Witnesses -/

section LogarithmicSeparationWitnesses

private lemma restrict_ne_zero_of_measure_ne_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : μ s ≠ 0) : μ.restrict s ≠ 0 := fun h0 ↦
  hs (by simpa using congrArg (fun ν : Measure α ↦ ν univ) h0)

private lemma bloOscillation_comp_neg (f : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    bloOscillation (fun x ↦ f (-x)) ((fun x : ℝ ↦ -x) ⁻¹' s) volume =
      bloOscillation f s volume := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.smul₀ (-1 : ℝ) (by norm_num)
  have he_map : volume.map e = volume := by
    simpa [e] using Measure.map_addHaar_smul (volume : Measure ℝ) (r := (-1 : ℝ)) (by norm_num)
  have he : volume.map e = (1 : ℝ≥0∞) • (volume : Measure ℝ) := by simp [he_map]
  have hfn : (fun x ↦ f (-x)) = f ∘ e := by ext x; simp [e]
  have hset : ((fun x : ℝ ↦ -x) ⁻¹' s) = e ⁻¹' s := by ext x; simp [e]
  rw [hfn, hset]
  have hvol : volume (e ⁻¹' s) = volume s := by
    rw [← Measure.map_apply e.measurable hs, he_map]
  by_cases hs₀ : volume s = 0
  · rw [bloOscillation_of_measure_zero (hvol.trans hs₀), bloOscillation_of_measure_zero hs₀]
  · have hpre₀ : volume (e ⁻¹' s) ≠ 0 := hvol.symm ▸ hs₀
    have hint_iff : IntegrableOn (f ∘ e) (e ⁻¹' s) volume ↔ IntegrableOn f s volume := by
      rw [IntegrableOn, IntegrableOn, ← e.measurableEmbedding.integrable_map_iff,
        ← Measure.restrict_map e.measurable hs, he_map]
    by_cases hf : IntegrableOn f s volume
    · rw [bloOscillation_of_integrableOn hpre₀ (hint_iff.mpr hf),
        bloOscillation_of_integrableOn hs₀ hf]
      have havg : (⨍ z in e ⁻¹' s, f (e z)) = ⨍ z in s, f z :=
        TauCeti.setAverage_comp_preimage_of_map_eq_smul he one_ne_zero ENNReal.one_ne_top f s
      let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((⨍ z in s, f z) - f y)
      have heq_fn : (fun y ↦ ENNReal.ofReal ((⨍ z in e ⁻¹' s, (f ∘ e) z) - (f ∘ e) y)) =
          g ∘ e := by
        ext y; dsimp only [Function.comp_apply, g]; rw [havg]
      rw [heq_fn, ← e.measurableEmbedding.essSup_map_measure,
        ← Measure.restrict_map e.measurable hs, he_map]
    · rw [bloOscillation_of_not_integrableOn hpre₀ (mt hint_iff.mp hf),
        bloOscillation_of_not_integrableOn hs₀ hf]

private lemma integrableOn_neg_log_Ioo {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn (fun x ↦ -Real.log x) (Ioo a b) volume :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp intervalIntegrable_log').neg

private lemma setIntegral_neg_log_Ioo {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Ioo a b, -Real.log x = (b - b * Real.log b) - (a - a * Real.log a) := by
  rw [integral_neg, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_log]
  ring

private lemma essInf_neg_log_Ioo_of_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    essInf (fun x ↦ -Real.log x) (volume.restrict (Ioo a b)) = -Real.log b := by
  have hb_pos : 0 < b := ha.trans_lt hab
  have hI : IsBoundedInterval (Ioo a b) := isBoundedInterval_Ioo hab
  have hae_ge : ∀ᵐ x ∂volume.restrict (Ioo a b), -Real.log b ≤ -Real.log x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact neg_le_neg (Real.log_le_log (ha.trans_lt hx.1) hx.2.le)
  have hbdd : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict (Ioo a b), m ≤ -Real.log x := ⟨-Real.log b, hae_ge⟩
  refine le_antisymm ?_
    ((le_essInf_iff_ae_le (restrict_ne_zero_of_measure_ne_zero hI.volume_pos.ne') hbdd).mpr hae_ge)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let δ : ℝ := max ((a + b) / 2) (b * Real.exp (-ε / 2))
  have hδ_lt_b : δ < b := max_lt (by linarith)
    ((mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (by linarith)) hb_pos).trans_eq (mul_one b))
  have hJ : IsBoundedInterval (Ioo δ b) := isBoundedInterval_Ioo hδ_lt_b
  have hsub : Ioo δ b ⊆ Ioo a b :=
    Ioo_subset_Ioo (lt_of_lt_of_le (by linarith) (le_max_left _ _)).le le_rfl
  by_contra hnot
  push Not at hnot
  have haeJ : ∀ᵐ x ∂volume.restrict (Ioo δ b), -Real.log b + ε ≤ -Real.log x :=
    (le_essInf_iff_ae_le (restrict_ne_zero_of_measure_ne_zero hJ.volume_pos.ne')
      ⟨-Real.log b, ae_restrict_of_ae_restrict_of_subset hsub hae_ge⟩).mp
      (hnot.trans (essInf_mono_subset hsub hJ.volume_pos.ne' hbdd))
  have : (ae (volume.restrict (Ioo δ b))).NeBot := ae_restrict_neBot.mpr hJ.volume_pos.ne'
  obtain ⟨x, hx_le, hx_mem⟩ := (haeJ.and (ae_restrict_mem measurableSet_Ioo)).exists
  have h1 := Real.log_lt_log (by positivity) ((le_max_right _ _).trans_lt hx_mem.1)
  rw [Real.log_mul hb_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
  linarith

/-- The essential infimum of `-Real.log` on `Ioo 0 1` equals `0`. -/
public theorem essInf_neg_log_Ioo_zero_one :
    essInf (fun x ↦ -Real.log x) (volume.restrict (Ioo 0 1)) = 0 := by
  simpa using essInf_neg_log_Ioo_of_pos le_rfl zero_lt_one

private lemma neg_log_setAverage_sub_essInf_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (⨍ x in Ioo a b, -Real.log x) -
      essInf (fun x ↦ -Real.log x) (volume.restrict (Ioo a b)) ≤ 1 := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hvol : volume.real (Ioo a b) = b - a :=
    (isBoundedInterval_Ioo hab).volumeReal_eq.trans (by rw [csSup_Ioo hab, csInf_Ioo hab])
  rw [essInf_neg_log_Ioo_of_pos ha hab, setAverage_eq, hvol, smul_eq_mul,
    setIntegral_neg_log_Ioo hab.le]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb0 : b ≠ 0 := hab.ne'
    have heq : (b - 0)⁻¹ * ((b - b * Real.log b) - (0 - 0 * Real.log 0)) - -Real.log b = 1 := by
      field_simp [hb0]; ring
    linarith
  · have hprod : 0 ≤ a * (Real.log b - Real.log a) :=
      mul_nonneg ha_pos.le (sub_nonneg.mpr (Real.log_le_log ha_pos hab.le))
    have hcalc : (b - a)⁻¹ * ((b - b * Real.log b) - (a - a * Real.log a)) - -Real.log b =
        1 - (b - a)⁻¹ * (a * (Real.log b - Real.log a)) := by
      field_simp [hlen.ne']; ring
    rw [hcalc]
    linarith [mul_nonneg (inv_nonneg.mpr hlen.le) hprod]

private lemma neg_log_subinterval_spec {I : Set ℝ} (hsub : I ⊆ Ioo 0 1)
    (hI : IsBoundedInterval I) :
    (∃ m : ℝ, ∀ᵐ x ∂volume.restrict I, m ≤ -Real.log x) ∧
      (⨍ x in I, -Real.log x) - essInf (fun x ↦ -Real.log x) (volume.restrict I) ≤ 1 := by
  have ha : 0 ≤ sInf I := le_csInf ⟨(sInf I + sSup I) / 2,
    hI.Ioo_sInf_sSup_subset ⟨by linarith [hI.sInf_lt_sSup], by linarith [hI.sInf_lt_sSup]⟩⟩
    fun x hx ↦ (hsub hx).1.le
  have hrest : volume.restrict I = volume.restrict (Ioo (sInf I) (sSup I)) :=
    Measure.restrict_congr_set hI.ae_eq_Ioo_sInf_sSup
  refine ⟨⟨-Real.log (sSup I), ?_⟩, ?_⟩
  · rw [hrest]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact neg_le_neg (Real.log_le_log (ha.trans_lt hx.1) hx.2.le)
  · rw [hrest]
    exact neg_log_setAverage_sub_essInf_Ioo ha hI.sInf_lt_sSup

/-- Positive separation witness: `x ↦ -Real.log x` belongs to `BLO(Ioo 0 1)`. -/
public theorem memBLOOn_neg_log_Ioo_zero_one : MemBLOOn (fun x ↦ -Real.log x) (Ioo 0 1) :=
  (memBLOOn_of_forall_setAverage_sub_essInf_le (integrableOn_neg_log_Ioo zero_le_one)
    zero_le_one fun _ hsub hI ↦ neg_log_subinterval_spec hsub hI).1

/-- Exact localized $\mathrm{BLO}$ seminorm `bloSeminormOn (fun x ↦ -Real.log x) (Ioo 0 1) = 1`. -/
public theorem bloSeminormOn_neg_log_Ioo_zero_one :
    bloSeminormOn (fun x ↦ -Real.log x) (Ioo 0 1) = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using (memBLOOn_of_forall_setAverage_sub_essInf_le (integrableOn_neg_log_Ioo zero_le_one)
      zero_le_one fun _ hsub hI ↦ neg_log_subinterval_spec hsub hI).2
  · have hI₀ : IsBoundedInterval (Ioo (0 : ℝ) 1) := isBoundedInterval_Ioo zero_lt_one
    calc (1 : ℝ≥0∞)
        = ENNReal.ofReal ((⨍ x in Ioo (0 : ℝ) 1, -Real.log x) -
            essInf (fun x ↦ -Real.log x) (volume.restrict (Ioo 0 1))) := by
          rw [essInf_neg_log_Ioo_zero_one, sub_zero, setAverage_eq, Real.volume_real_Ioo,
            sub_zero, max_eq_left zero_le_one, inv_one, one_smul,
            setIntegral_neg_log_Ioo zero_le_one]
          simp
      _ = bloOscillation (fun x ↦ -Real.log x) (Ioo 0 1) volume :=
          (bloOscillation_eq_ofReal_setAverage_sub_essInf hI₀.volume_pos.ne' hI₀.volume_lt_top.ne
            (integrableOn_neg_log_Ioo zero_le_one)
            (memBLOOn_neg_log_Ioo_zero_one.bddBelow_ae_restrict Subset.rfl hI₀)).symm
      _ ≤ bloSeminormOn (fun x ↦ -Real.log x) (Ioo 0 1) :=
          bloOscillation_le_bloSeminormOn Subset.rfl hI₀

/-- Real-valued localized $\mathrm{BLO}$ seminorm of `-Real.log` on `Ioo 0 1`. -/
public theorem bloSeminormOnReal_neg_log_Ioo_zero_one :
    bloSeminormOnReal (fun x ↦ -Real.log x) (Ioo 0 1) = 1 := by
  rw [bloSeminormOnReal_def, bloSeminormOn_neg_log_Ioo_zero_one, ENNReal.toReal_one]

/-- Negative separation witness: `Real.log` has infinite localized $\mathrm{BLO}$ seminorm on
`Ioo 0 1`. -/
public theorem bloSeminormOn_log_Ioo_zero_one : bloSeminormOn Real.log (Ioo 0 1) = ∞ := by
  by_contra hne
  have hI₀ : IsBoundedInterval (Ioo (0 : ℝ) 1) := isBoundedInterval_Ioo zero_lt_one
  have hlt : bloOscillation Real.log (Ioo 0 1) volume < ∞ :=
    (bloOscillation_le_bloSeminormOn Subset.rfl hI₀).trans_lt (lt_top_iff_ne_top.mpr hne)
  obtain ⟨_, m, hm⟩ :=
    (bloOscillation_lt_top_iff hI₀.volume_pos.ne' hI₀.volume_lt_top.ne).mp hlt
  let η : ℝ := min (1 / 2) (Real.exp (m - 1))
  have hJ : IsBoundedInterval (Ioo 0 η) :=
    isBoundedInterval_Ioo (lt_min (by positivity) (Real.exp_pos _))
  have hsub : Ioo 0 η ⊆ Ioo 0 1 := Ioo_subset_Ioo le_rfl ((min_le_left _ _).trans (by norm_num))
  have : (ae (volume.restrict (Ioo 0 η))).NeBot := ae_restrict_neBot.mpr hJ.volume_pos.ne'
  obtain ⟨x, hmx, hx_mem⟩ :=
    ((ae_restrict_of_ae_restrict_of_subset hsub hm).and (ae_restrict_mem measurableSet_Ioo)).exists
  have hlog_lt : Real.log x < m - 1 := by
    simpa only [Real.log_exp] using Real.log_lt_log hx_mem.1 (hx_mem.2.trans_le (min_le_right _ _))
  linarith

/-- `Real.log` does not belong to `BLO(Ioo 0 1)`. -/
public theorem not_memBLOOn_log_Ioo_zero_one : ¬ MemBLOOn Real.log (Ioo 0 1) := fun hf ↦
  hf.bloSeminormOn_lt_top.ne bloSeminormOn_log_Ioo_zero_one

/-- Separation of `BLO(Ioo 0 1)` from `L^∞(Ioo 0 1)`: `x ↦ -Real.log x` is not essentially
bounded on `Ioo 0 1`. -/
public theorem not_memLp_top_neg_log_Ioo_zero_one :
    ¬ MemLp (fun x ↦ -Real.log x) ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := fun hLp ↦
  not_memBLOOn_log_Ioo_zero_one (by
    simpa [Pi.neg_def] using
      ((memBLOOn_and_memBLOOn_neg_iff_memLp_top (isBoundedInterval_Ioo zero_lt_one)).mpr hLp).2)

/-- Symmetric localized $\mathrm{BMO}$ seminorm identity between `Real.log` and `-Real.log` on
`Ioo 0 1`. -/
public theorem bmoSeminormOn_log_Ioo_zero_one_eq_neg_log :
    bmoSeminormOn Real.log (Ioo (0 : ℝ) 1) =
      bmoSeminormOn (fun x ↦ -Real.log x) (Ioo (0 : ℝ) 1) := by
  simpa [Pi.neg_def] using (bmoSeminormOn_neg Real.log (Ioo (0 : ℝ) 1)).symm

/-- Although `Real.log ∉ BLO(Ioo 0 1)`, `Real.log` has bounded mean oscillation on `Ioo 0 1`
with `bmoSeminormOn Real.log (Ioo 0 1) ≤ 2`. -/
public theorem bmoSeminormOn_log_Ioo_zero_one_le_two :
    bmoSeminormOn Real.log (Ioo (0 : ℝ) 1) ≤ 2 := by
  calc bmoSeminormOn Real.log (Ioo (0 : ℝ) 1)
      = bmoSeminormOn (fun x ↦ -Real.log x) (Ioo (0 : ℝ) 1) :=
        bmoSeminormOn_log_Ioo_zero_one_eq_neg_log
    _ ≤ 2 * bloSeminormOn (fun x ↦ -Real.log x) (Ioo (0 : ℝ) 1) :=
        bmoSeminormOn_le_two_mul_bloSeminormOn _ _
    _ = 2 := by rw [bloSeminormOn_neg_log_Ioo_zero_one, mul_one]

private lemma intervalIntegrable_max_zero_neg_log_abs (u v : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ max 0 (-Real.log |x|)) volume u v := by
  have hlog : IntervalIntegrable (fun x : ℝ ↦ ‖-Real.log x‖) volume u v :=
    intervalIntegrable_log'.neg.norm
  rw [intervalIntegrable_iff] at hlog ⊢
  have hmeas : Measurable (fun x : ℝ ↦ max 0 (-Real.log |x|)) := by measurability
  refine Integrable.mono hlog hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.log_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
    abs_of_nonneg (le_max_left 0 _)]
  exact max_le (abs_nonneg _) (le_abs_self _)

private lemma locallyIntegrable_max_zero_neg_log_abs :
    LocallyIntegrable (fun x : ℝ ↦ max 0 (-Real.log |x|)) volume := fun x ↦
  ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp
      (intervalIntegrable_max_zero_neg_log_abs (x - 1) (x + 1))⟩

private lemma integral_max_zero_neg_log_zero_to {b : ℝ} (hb : 0 ≤ b) :
    ∫ x in (0 : ℝ)..b, max 0 (-Real.log |x|) = if b ≤ 1 then b - b * Real.log b else 1 := by
  split_ifs with hb1
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp
    · rw [intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ x in Ioo 0 b, max 0 (-Real.log |x|) = ∫ x in Ioo 0 b, -Real.log x :=
        setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
          rw [abs_of_pos hx.1,
            max_eq_right (neg_nonneg.mpr (Real.log_nonpos hx.1.le (hx.2.le.trans hb1)))]
      rw [hcongr, setIntegral_neg_log_Ioo hb]; simp
  · push Not at hb1
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1) (c := b)
      (intervalIntegrable_max_zero_neg_log_abs 0 1)
      (intervalIntegrable_max_zero_neg_log_abs 1 b)]
    have h01 : ∫ x in (0 : ℝ)..1, max 0 (-Real.log |x|) = 1 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ x in Ioo (0 : ℝ) 1, max 0 (-Real.log |x|) =
          ∫ x in Ioo (0 : ℝ) 1, -Real.log x :=
        setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
          rw [abs_of_pos hx.1, max_eq_right (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le))]
      rw [hcongr, setIntegral_neg_log_Ioo zero_le_one]; simp
    have h1b : ∫ x in (1 : ℝ)..b, max 0 (-Real.log |x|) = 0 := by
      rw [intervalIntegral.integral_of_le hb1.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [abs_of_pos (zero_lt_one.trans hx.1),
          max_eq_left (neg_nonpos.mpr (Real.log_nonneg hx.1.le))]
    rw [h01, h1b, add_zero]

private lemma integral_max_zero_neg_log_zero_to_le_one {b : ℝ} (hb : 0 ≤ b) :
    ∫ x in (0 : ℝ)..b, max 0 (-Real.log |x|) ≤ 1 := by
  rcases le_or_gt b 1 with hb1 | hb1
  · calc ∫ x in (0 : ℝ)..b, max 0 (-Real.log |x|)
        ≤ ∫ x in (0 : ℝ)..1, max 0 (-Real.log |x|) :=
          intervalIntegral.integral_mono_interval le_rfl hb hb1
            (ae_of_all _ fun _ ↦ le_max_left 0 _) (intervalIntegrable_max_zero_neg_log_abs 0 1)
      _ = 1 := by rw [integral_max_zero_neg_log_zero_to zero_le_one]; simp
  · rw [integral_max_zero_neg_log_zero_to hb]; simp [not_le.mpr hb1]

private lemma bloOscillation_max_zero_neg_log_abs_Ioo_nonneg {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) : bloOscillation (fun x ↦ max 0 (-Real.log |x|)) (Ioo a b) volume ≤ 2 := by
  let h : ℝ → ℝ := fun x ↦ max 0 (-Real.log |x|)
  have hI : IsBoundedInterval (Ioo a b) := isBoundedInterval_Ioo hab
  have hint : IntegrableOn h (Ioo a b) volume :=
    (locallyIntegrable_max_zero_neg_log_abs.integrableOn_isCompact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hbdd : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict (Ioo a b), m ≤ h x :=
    ⟨0, ae_of_all _ fun _ ↦ le_max_left 0 _⟩
  rcases le_or_gt b 1 with hb1 | hb1
  · have hae : h =ᵐ[volume.restrict (Ioo a b)] fun x ↦ -Real.log x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx_pos : 0 < x := ha.trans_lt hx.1
      dsimp [h]
      rw [abs_of_pos hx_pos,
        max_eq_right (neg_nonneg.mpr (Real.log_nonpos hx_pos.le (hx.2.le.trans hb1)))]
    calc bloOscillation h (Ioo a b) volume
        = bloOscillation (fun x ↦ -Real.log x) (Ioo a b) volume := bloOscillation_congr_ae hae
      _ ≤ bloSeminormOn (fun x ↦ -Real.log x) (Ioo 0 1) :=
          bloOscillation_le_bloSeminormOn (Ioo_subset_Ioo ha hb1) hI
      _ = 1 := bloSeminormOn_neg_log_Ioo_zero_one
      _ ≤ 2 := by norm_num
  · rcases le_or_gt 1 a with ha1 | ha1
    · have hae0 : h =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hx1 : 1 ≤ x := ha1.trans hx.1.le
        dsimp [h]
        rw [abs_of_pos (zero_lt_one.trans_le hx1),
          max_eq_left (neg_nonpos.mpr (Real.log_nonneg hx1))]
      rw [bloOscillation_congr_ae hae0,
        bloOscillation_of_integrableOn hI.volume_pos.ne' (integrableOn_const hI.volume_lt_top.ne),
        setAverage_const hI.volume_pos.ne' hI.volume_lt_top.ne 0]
      simp only [sub_self, ENNReal.ofReal_zero]
      exact essSup_le_of_ae_le 2 (ae_of_all _ fun _ ↦ bot_le)
    · rw [bloOscillation_eq_ofReal_setAverage_sub_essInf hI.volume_pos.ne' hI.volume_lt_top.ne
        hint hbdd]
      have hess_nonneg : 0 ≤ essInf h (volume.restrict (Ioo a b)) :=
        (le_essInf_iff_ae_le (restrict_ne_zero_of_measure_ne_zero hI.volume_pos.ne') hbdd).mpr
          (ae_of_all _ fun _ ↦ le_max_left 0 _)
      have hint_eq : ∫ x in Ioo a b, h x = 1 - (a - a * Real.log a) := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := a) (c := b)
          (intervalIntegrable_max_zero_neg_log_abs 0 a)
          (intervalIntegrable_max_zero_neg_log_abs a b)
        rw [integral_max_zero_neg_log_zero_to ha,
          integral_max_zero_neg_log_zero_to (ha.trans hab.le)] at hadj
        simp only [ha1.le, not_le.mpr hb1, ↓reduceIte] at hadj
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
        linarith
      have halog_np : a * Real.log a ≤ 0 := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp
        · exact mul_nonpos_of_nonneg_of_nonpos ha_pos.le (Real.log_nonpos ha_pos.le ha1.le)
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      have hvol : volume.real (Ioo a b) = b - a :=
        hI.volumeReal_eq.trans (by rw [csSup_Ioo hab, csInf_Ioo hab])
      have havg_le : (⨍ x in Ioo a b, h x) ≤ 1 := by
        rw [setAverage_eq, hvol, smul_eq_mul, hint_eq]
        calc (b - a)⁻¹ * (1 - (a - a * Real.log a))
            ≤ (b - a)⁻¹ * (b - a) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hba_pos.le)
          _ = 1 := inv_mul_cancel₀ hba_pos.ne'
      calc ENNReal.ofReal ((⨍ x in Ioo a b, h x) - essInf h (volume.restrict (Ioo a b)))
          ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ 2 := by norm_num

/-- Lower bound `1 ≤ bloSeminorm (fun x ↦ max 0 (-Real.log |x|))`. -/
public theorem one_le_bloSeminorm_max_zero_neg_log_abs :
    1 ≤ bloSeminorm (fun x ↦ max 0 (-Real.log |x|)) := by
  have hae : (fun x : ℝ ↦ max 0 (-Real.log |x|)) =ᵐ[volume.restrict (Ioo 0 1)]
      fun x ↦ -Real.log x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [abs_of_pos hx.1, max_eq_right (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le))]
  calc (1 : ℝ≥0∞)
      = bloSeminormOn (fun x ↦ -Real.log x) (Ioo 0 1) := bloSeminormOn_neg_log_Ioo_zero_one.symm
    _ = bloSeminormOn (fun x ↦ max 0 (-Real.log |x|)) (Ioo 0 1) := bloSeminormOn_congr_ae hae.symm
    _ ≤ bloSeminorm (fun x ↦ max 0 (-Real.log |x|)) := bloSeminormOn_le_bloSeminorm _ (Ioo 0 1)

/-- Upper bound `bloSeminorm (fun x ↦ max 0 (-Real.log |x|)) ≤ 2`. -/
public theorem bloSeminorm_max_zero_neg_log_abs_le_two :
    bloSeminorm (fun x ↦ max 0 (-Real.log |x|)) ≤ 2 := by
  let h : ℝ → ℝ := fun x ↦ max 0 (-Real.log |x|)
  refine iSup₂_le fun I hI ↦ ?_
  let a : ℝ := sInf I
  let b : ℝ := sSup I
  have hab : a < b := hI.sInf_lt_sSup
  rw [bloOscillation_congr_set hI.ae_eq_Ioo_sInf_sSup]
  rcases le_or_gt 0 a with ha | ha
  · exact bloOscillation_max_zero_neg_log_abs_Ioo_nonneg ha hab
  · rcases le_or_gt b 0 with hb | hb
    · have hpre : Ioo a b = (fun x : ℝ ↦ -x) ⁻¹' Ioo (-b) (-a) := by
        ext x
        simp only [mem_preimage, mem_Ioo]
        exact ⟨fun hx ↦ ⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩,
          fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
      have hcomp : (fun x : ℝ ↦ max 0 (-Real.log |x|)) = fun x ↦ h (-x) := by ext x; simp [h]
      rw [hpre, hcomp, bloOscillation_comp_neg h measurableSet_Ioo]
      exact bloOscillation_max_zero_neg_log_abs_Ioo_nonneg (neg_nonneg.mpr hb) (neg_lt_neg hab)
    · -- Straddling case `a < 0 < b`
      let M : ℝ := max (-a) b
      have hM_pos : 0 < M := lt_of_lt_of_le hb (le_max_right _ _)
      have hM_lt_ba : M < b - a := max_lt (by linarith) (by linarith)
      have hba_pos : 0 < b - a := hM_pos.trans hM_lt_ba
      have hJ : IsBoundedInterval (Ioo a b) := isBoundedInterval_Ioo hab
      have hint : IntegrableOn h (Ioo a b) volume :=
        (locallyIntegrable_max_zero_neg_log_abs.integrableOn_isCompact isCompact_Icc).mono_set
          Ioo_subset_Icc_self
      have hbdd : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict (Ioo a b), m ≤ h x :=
        ⟨0, ae_of_all _ fun _ ↦ le_max_left 0 _⟩
      have hμ : volume.restrict (Ioo a b) ≠ 0 :=
        restrict_ne_zero_of_measure_ne_zero hJ.volume_pos.ne'
      rw [bloOscillation_eq_ofReal_setAverage_sub_essInf hJ.volume_pos.ne' hJ.volume_lt_top.ne
        hint hbdd]
      have hvol : volume.real (Ioo a b) = b - a :=
        hJ.volumeReal_eq.trans (by rw [csSup_Ioo hab, csInf_Ioo hab])
      have hint_split : ∫ x in Ioo a b, h x =
          (∫ x in (0 : ℝ)..(-a), h x) + ∫ x in (0 : ℝ)..b, h x := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
          ← intervalIntegral.integral_add_adjacent_intervals (a := a) (b := 0) (c := b)
            (intervalIntegrable_max_zero_neg_log_abs a 0)
            (intervalIntegrable_max_zero_neg_log_abs 0 b)]
        congr 1
        simpa [h] using intervalIntegral.integral_comp_neg h (a := a) (b := 0)
      rcases le_or_gt 1 M with hM1 | hM1
      · have hess_nonneg : 0 ≤ essInf h (volume.restrict (Ioo a b)) :=
          (le_essInf_iff_ae_le hμ hbdd).mpr (ae_of_all _ fun _ ↦ le_max_left 0 _)
        have hba1 : 1 < b - a := hM1.trans_lt hM_lt_ba
        have hint_le2 : ∫ x in Ioo a b, h x ≤ 2 := by
          rw [hint_split]
          linarith [integral_max_zero_neg_log_zero_to_le_one (neg_pos.mpr ha).le,
            integral_max_zero_neg_log_zero_to_le_one hb.le]
        have havg_le2 : (⨍ x in Ioo a b, h x) ≤ 2 := by
          rw [setAverage_eq, hvol, smul_eq_mul]
          calc (b - a)⁻¹ * ∫ x in Ioo a b, h x
              ≤ (b - a)⁻¹ * 2 := mul_le_mul_of_nonneg_left hint_le2 (inv_nonneg.mpr hba_pos.le)
            _ ≤ 1 * 2 := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hba1.le) zero_le_two
            _ = 2 := one_mul 2
        calc ENNReal.ofReal ((⨍ x in Ioo a b, h x) - essInf h (volume.restrict (Ioo a b)))
            ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by linarith)
          _ = 2 := by norm_num
      · have hae_ne0 : ∀ᵐ x ∂volume.restrict (Ioo a b), x ≠ 0 :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        have hess_ge : -Real.log M ≤ essInf h (volume.restrict (Ioo a b)) := by
          refine (le_essInf_iff_ae_le hμ hbdd).mpr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne0] with x hx hx0
          have habs_lt : |x| < M := abs_lt.mpr
            ⟨lt_of_le_of_lt (neg_le.mp (le_max_left (-a) b)) hx.1,
              lt_of_lt_of_le hx.2 (le_max_right (-a) b)⟩
          dsimp [h]
          exact (neg_le_neg (Real.log_le_log (abs_pos.mpr hx0) habs_lt.le)).trans (le_max_right 0 _)
        let g : ℝ → ℝ := fun x ↦ h x - (-Real.log M)
        have hg_int_M : IntegrableOn g (Ioo (-M) M) volume :=
          ((locallyIntegrable_max_zero_neg_log_abs.integrableOn_isCompact isCompact_Icc).mono_set
            Ioo_subset_Icc_self).sub
            (integrableOn_const (isBoundedInterval_Ioo (neg_lt_self hM_pos)).volume_lt_top.ne)
        have hae_ne0_M : ∀ᵐ x ∂volume.restrict (Ioo (-M) M), x ≠ 0 :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        have hg_nonneg : ∀ᵐ x ∂volume.restrict (Ioo (-M) M), 0 ≤ g x := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne0_M] with x hx hx0
          have hle := neg_le_neg (Real.log_le_log (abs_pos.mpr hx0) (abs_lt.mpr hx).le)
          dsimp [g, h]; linarith [hle.trans (le_max_right 0 (-Real.log |x|))]
        have hint_g_le : ∫ x in Ioo a b, g x ≤ 2 * M := by
          have hsub_M : Ioo a b ⊆ Ioo (-M) M :=
            Ioo_subset_Ioo (neg_le.mp (le_max_left (-a) b)) (le_max_right (-a) b)
          refine (setIntegral_mono_set hg_int_M hg_nonneg (ae_of_all _ hsub_M)).trans_eq ?_
          have hae_g : g =ᵐ[volume.restrict (Ioo (-M) M)] fun x ↦ (-Real.log) x + Real.log M := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            have hlog_np : Real.log |x| ≤ 0 :=
              Real.log_nonpos (abs_nonneg x) ((abs_lt.mpr hx).trans hM1).le
            dsimp [g, h]
            rw [max_eq_right (neg_nonneg.mpr hlog_np), Real.log_abs]; ring
          rw [integral_congr_ae hae_g, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith : -M ≤ M),
            intervalIntegral.integral_add intervalIntegrable_log'.neg intervalIntegrable_const,
            Pi.neg_def, intervalIntegral.integral_neg, integral_log,
            intervalIntegral.integral_const, Real.log_neg_eq_log]
          simp only [smul_eq_mul]; ring
        have havg_sub : (⨍ x in Ioo a b, h x) - (-Real.log M) ≤ 2 := by
          have havg_g : (⨍ x in Ioo a b, g x) = (⨍ x in Ioo a b, h x) - (-Real.log M) := by
            dsimp [g]
            rw [setAverage_eq, integral_sub hint (integrableOn_const hJ.volume_lt_top.ne),
              smul_sub, ← setAverage_eq, ← setAverage_eq,
              setAverage_const hJ.volume_pos.ne' hJ.volume_lt_top.ne]
          rw [← havg_g, setAverage_eq, hvol, smul_eq_mul]
          calc (b - a)⁻¹ * ∫ x in Ioo a b, g x
              ≤ (b - a)⁻¹ * (2 * M) :=
                mul_le_mul_of_nonneg_left hint_g_le (inv_nonneg.mpr hba_pos.le)
            _ ≤ (b - a)⁻¹ * (2 * (b - a)) :=
                mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hba_pos.le)
            _ = 2 := by field_simp [hba_pos.ne']
        calc ENNReal.ofReal ((⨍ x in Ioo a b, h x) - essInf h (volume.restrict (Ioo a b)))
            ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by linarith)
          _ = 2 := by norm_num

/-- Global positive separation witness: `x ↦ max 0 (-Real.log |x|)` belongs to `BLO(ℝ)`. -/
public theorem memBLO_max_zero_neg_log_abs : MemBLO (fun x ↦ max 0 (-Real.log |x|)) :=
  ⟨locallyIntegrable_max_zero_neg_log_abs,
    bloSeminorm_max_zero_neg_log_abs_le_two.trans_lt ENNReal.ofNat_lt_top⟩

/-- Global separation of `BLO(ℝ)` from `L^∞(ℝ)`: `x ↦ max 0 (-Real.log |x|)` is not essentially
bounded on `ℝ`. -/
public theorem not_memLp_top_max_zero_neg_log_abs :
    ¬ MemLp (fun x ↦ max 0 (-Real.log |x|)) ⊤ volume := fun hLp ↦ by
  have hae : (fun x : ℝ ↦ max 0 (-Real.log |x|)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ -Real.log x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [abs_of_pos hx.1, max_eq_right (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le))]
  exact not_memLp_top_neg_log_Ioo_zero_one ((memLp_congr_ae hae).mp (hLp.restrict (Ioo (0 : ℝ) 1)))

end LogarithmicSeparationWitnesses

end MeasureTheory
