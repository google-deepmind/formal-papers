module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Discrete-Continuous `ℓ^q L^p` Decoupling and Broad–Narrow Calculus

Discrete-continuous `ℓ^q(s; L^p(μ))` mixed norms, `(ℓ^q, L^p)` decoupling, optimal decoupling
constants, triangle and Hölder bounds, Hilbert orthogonality and disjoint-support identities,
exponent monotonicity and Minkowski square-function dominance, multi-scale multiplicativity,
measure-scaling invariance, Bourgain–Guth broad–narrow decomposition, and flat sharpness witnesses.

## Main declarations

* `MeasureTheory.finsetLpMixedNorm`, `MeasureTheory.HasLpDecoupling`,
  `MeasureTheory.decouplingConst`, `MeasureTheory.hasLpDecoupling_decouplingConst`,
  `MeasureTheory.decouplingConst_le_iff`.
* `MeasureTheory.eLpNorm_sum_le_finsetLpMixedNorm_one`,
  `MeasureTheory.eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm`,
  `MeasureTheory.eLpNorm_sum_eq_finsetLpMixedNorm_two_of_inner_eq_zero`,
  `MeasureTheory.eLpNorm_sum_eq_finsetLpMixedNorm_of_ae_disjoint`.
* `MeasureTheory.finsetLpMixedNorm_anti_left`, `MeasureTheory.finsetLpMixedNorm_le_card_rpow_mul`,
  `MeasureTheory.lintegral_rpow_sum_rpow_le_finsetLpMixedNorm`,
  `MeasureTheory.eLpNorm_rpow_sum_sq_le_finsetLpMixedNorm_two`.
* `MeasureTheory.HasLpDecoupling.biUnion`, `MeasureTheory.decouplingConst_biUnion_le`.
* `MeasureTheory.eLpNorm_comp_measurableEquiv_of_map_eq_smul`,
  `MeasureTheory.finsetLpMixedNorm_comp_measurableEquiv_of_map_eq_smul`,
  `MeasureTheory.decouplingConst_comp_measurableEquiv_of_map_eq_smul`.
* `MeasureTheory.sum_le_sup_add_sum_offDiag_rpow_half`,
  `MeasureTheory.sum_le_sup_add_card_sub_one_mul_sup_offDiag_rpow_half`,
  `MeasureTheory.eLpNorm_sum_le_finsetLpMixedNorm_add_sum_offDiag`,
  `MeasureTheory.eLpNorm_sum_le_of_offDiag_bilinear_bound`.
* `MeasureTheory.decouplingConst_range_memLp_eq`,
  `MeasureTheory.not_hasLpDecoupling_range_memLp_one`,
  `MeasureTheory.hasLpDecoupling_range_support_subset_Ico_self`,
  `MeasureTheory.hasLpDecoupling_range_support_subset_Ico_two`,
  `MeasureTheory.exists_hasLpDecoupling`, `MeasureTheory.exists_not_hasLpDecoupling`.

## Source correspondence

* `MeasureTheory.finsetLpMixedNorm`,
  `MeasureTheory.HasLpDecoupling`, `MeasureTheory.decouplingConst`,
  `MeasureTheory.HasLpDecoupling.biUnion`, `MeasureTheory.eLpNorm_sum_le_of_offDiag_bilinear_bound`
* `MeasureTheory.finsetLpMixedNorm`,
  `MeasureTheory.finsetLpMixedNorm_def`, `MeasureTheory.finsetLpMixedNorm_zero_left`,
  `MeasureTheory.finsetLpMixedNorm_top_left`, `MeasureTheory.finsetLpMixedNorm_empty`,
  `MeasureTheory.finsetLpMixedNorm_of_ne_zero_of_ne_top`, `MeasureTheory.HasLpDecoupling`,
  `MeasureTheory.finsetLpMixedNorm_singleton`, `MeasureTheory.hasLpDecoupling_def`,
  `MeasureTheory.hasLpDecoupling_iff`, `MeasureTheory.hasLpDecoupling_empty`,
  `MeasureTheory.hasLpDecoupling_singleton`, `MeasureTheory.decouplingConst`,
  `MeasureTheory.decouplingConst_def`, `MeasureTheory.hasLpDecoupling_decouplingConst`,
  `MeasureTheory.decouplingConst_le_iff`, `MeasureTheory.decouplingConst_empty`,
  `MeasureTheory.decouplingConst_singleton_le_one`
*
  `MeasureTheory.eLpNorm_sum_le_finsetLpMixedNorm_one`,
  `MeasureTheory.eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm`,
  `MeasureTheory.eLpNorm_sum_le_card_mul_finsetLpMixedNorm_top`,
  `MeasureTheory.decouplingConst_le_card_rpow`,
  `MeasureTheory.eLpNorm_sum_eq_finsetLpMixedNorm_two_of_inner_eq_zero`,
  `MeasureTheory.eLpNorm_sum_eq_finsetLpMixedNorm_of_ae_disjoint`
* `MeasureTheory.finsetLpMixedNorm_anti_left`,
  `MeasureTheory.finsetLpMixedNorm_le_card_rpow_mul`, `MeasureTheory.decouplingConst_mono_left`,
  `MeasureTheory.HasLpDecoupling.of_exponent_le`,
  `MeasureTheory.HasLpDecoupling.card_rpow_mul_of_exponent_le`,
  `MeasureTheory.decouplingConst_le_card_rpow_mul_decouplingConst`,
  `MeasureTheory.lintegral_rpow_sum_rpow_le_finsetLpMixedNorm`,
  `MeasureTheory.eLpNorm_rpow_sum_sq_le_finsetLpMixedNorm_two`
* `MeasureTheory.HasLpDecoupling.biUnion`,
  `MeasureTheory.decouplingConst_biUnion_le`
*
  `MeasureTheory.eLpNorm_comp_measurableEquiv_of_map_eq_smul`,
  `MeasureTheory.memLp_comp_measurableEquiv_iff_of_map_eq_smul`,
  `MeasureTheory.finsetLpMixedNorm_comp_measurableEquiv_of_map_eq_smul`,
  `MeasureTheory.hasLpDecoupling_comp_measurableEquiv_iff_of_map_eq_smul`,
  `MeasureTheory.decouplingConst_comp_measurableEquiv_of_map_eq_smul`
*
  `MeasureTheory.sum_le_sup_add_sum_offDiag_rpow_half`,
  `MeasureTheory.sum_le_sup_add_card_sub_one_mul_sup_offDiag_rpow_half`,
  `MeasureTheory.eLpNorm_sum_le_finsetLpMixedNorm_add_sum_offDiag`,
  `MeasureTheory.eLpNorm_sum_le_of_offDiag_bilinear_bound`
* `MeasureTheory.unitIntervalIndicator`,
  `MeasureTheory.unitIntervalIndicator_def`, `MeasureTheory.unitIntervalIndicator_apply`,
  `MeasureTheory.memLp_unitIntervalIndicator`, `MeasureTheory.eLpNorm_unitIntervalIndicator`,
  `MeasureTheory.eLpNorm_sum_range_unitIntervalIndicator`, `MeasureTheory.exists_hasLpDecoupling`,
  `MeasureTheory.finsetLpMixedNorm_range_unitIntervalIndicator`,
  `MeasureTheory.decouplingConst_range_memLp_eq`, `MeasureTheory.exists_not_hasLpDecoupling`,
  `MeasureTheory.one_lt_decouplingConst_range_memLp`,
  `MeasureTheory.not_hasLpDecoupling_range_memLp_lt`,
  `MeasureTheory.not_hasLpDecoupling_range_memLp_one`,
  `MeasureTheory.hasLpDecoupling_range_support_subset_Ico_self`,
  `MeasureTheory.hasLpDecoupling_range_support_subset_Ico_two`
-/

@[expose] public section

open Set Function Finset Filter
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

section MixedNorm
variable {ι X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- The discrete-continuous `ℓ^q(s; L^p(μ))` mixed norm of `f : ι → X → E` over `s : Finset ι`. -/
noncomputable def finsetLpMixedNorm (s : Finset ι) (q p : ℝ≥0∞) (f : ι → X → E)
    (μ : Measure X) : ℝ≥0∞ :=
  if q = 0 then 0 else if q = ∞ then s.sup (fun i ↦ eLpNorm (f i) p μ)
  else (∑ i ∈ s, eLpNorm (f i) p μ ^ q.toReal) ^ (1 / q.toReal)

lemma finsetLpMixedNorm_def (s : Finset ι) (q p : ℝ≥0∞) (f : ι → X → E) (μ : Measure X) :
    finsetLpMixedNorm s q p f μ =
      if q = 0 then 0 else if q = ∞ then s.sup (fun i ↦ eLpNorm (f i) p μ)
      else (∑ i ∈ s, eLpNorm (f i) p μ ^ q.toReal) ^ (1 / q.toReal) := rfl

@[simp, grind =] lemma finsetLpMixedNorm_zero_left (s : Finset ι) (p : ℝ≥0∞) (f : ι → X → E)
    (μ : Measure X) : finsetLpMixedNorm s 0 p f μ = 0 := by simp [finsetLpMixedNorm]

@[simp, grind =] lemma finsetLpMixedNorm_top_left (s : Finset ι) (p : ℝ≥0∞) (f : ι → X → E)
    (μ : Measure X) : finsetLpMixedNorm s ∞ p f μ = s.sup fun i ↦ eLpNorm (f i) p μ := by
  simp [finsetLpMixedNorm]

/-- Explicit `ℓ^q(s; L^p(μ))` sum formula when `q ≠ 0` and `q ≠ ∞`. -/
lemma finsetLpMixedNorm_of_ne_zero_of_ne_top (s : Finset ι) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq_top : q ≠ ∞) (p : ℝ≥0∞) (f : ι → X → E) (μ : Measure X) :
    finsetLpMixedNorm s q p f μ = (∑ i ∈ s, eLpNorm (f i) p μ ^ q.toReal) ^ (1 / q.toReal) := by
  simp [finsetLpMixedNorm, hq0, hq_top]

@[simp, grind =] lemma finsetLpMixedNorm_empty (q p : ℝ≥0∞) (f : ι → X → E) (μ : Measure X) :
    finsetLpMixedNorm ∅ q p f μ = 0 := by
  rcases eq_or_ne q 0 with rfl | hq0; · simp
  rcases eq_or_ne q ∞ with rfl | hq_top; · simp
  simp [finsetLpMixedNorm, hq0, hq_top, ENNReal.toReal_pos hq0 hq_top]

@[simp] lemma finsetLpMixedNorm_singleton (i : ι) {q : ℝ≥0∞} (hq0 : q ≠ 0) (p : ℝ≥0∞)
    (f : ι → X → E) (μ : Measure X) : finsetLpMixedNorm {i} q p f μ = eLpNorm (f i) p μ := by
  rcases eq_or_ne q ∞ with rfl | hq_top; · simp
  rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hq_top, sum_singleton, ← ENNReal.rpow_mul,
    mul_one_div_cancel (ENNReal.toReal_pos hq0 hq_top).ne', ENNReal.rpow_one]

@[simp, grind =] lemma finsetLpMixedNorm_zero_fun (s : Finset ι) (q p : ℝ≥0∞) (μ : Measure X) :
    finsetLpMixedNorm s q p (fun _ _ ↦ (0 : E)) μ = 0 := by
  rcases eq_or_ne q 0 with rfl | hq0; · simp
  rcases eq_or_ne q ∞ with rfl | hq_top; · simp
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hq_top]; simp [hq, ENNReal.zero_rpow_of_pos hq]

lemma finsetLpMixedNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : 𝕜) (s : Finset ι) (q p : ℝ≥0∞) (f : ι → X → E) (μ : Measure X) :
    finsetLpMixedNorm s q p (fun i x ↦ c • f i x) μ = ‖c‖ₑ * finsetLpMixedNorm s q p f μ := by
  rcases eq_or_ne q 0 with rfl | hq0; · simp
  rcases eq_or_ne q ∞ with rfl | hq_top
  · simp only [finsetLpMixedNorm_top_left]
    simp_rw [show ∀ i, (fun x ↦ c • f i x) = c • f i from fun _ ↦ rfl, eLpNorm_const_smul]
    exact (apply_sup_eq_sup_comp_of_linearOrder (fun x : ℝ≥0∞ ↦ ‖c‖ₑ * x)
      (fun _ _ hxy ↦ mul_le_mul_right hxy ‖c‖ₑ) (by simp)).symm
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hq_top,
    finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hq_top]
  simp_rw [show ∀ i, eLpNorm (fun x ↦ c • f i x) p μ ^ q.toReal =
    ‖c‖ₑ ^ q.toReal * eLpNorm (f i) p μ ^ q.toReal from fun i ↦ by
      change eLpNorm (c • f i) p μ ^ q.toReal = _
      rw [eLpNorm_const_smul, ENNReal.mul_rpow_of_nonneg _ _ hq.le], ← mul_sum]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hq).le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]

lemma finsetLpMixedNorm_congr {s₁ s₂ : Finset ι} (hs : s₁ = s₂) {q p : ℝ≥0∞}
    {f g : ι → X → E} {μ : Measure X} (hfg : ∀ i ∈ s₁, eLpNorm (f i) p μ = eLpNorm (g i) p μ) :
    finsetLpMixedNorm s₁ q p f μ = finsetLpMixedNorm s₂ q p g μ := by
  subst hs; rcases eq_or_ne q 0 with rfl | hq0; · simp
  rcases eq_or_ne q ∞ with rfl | hq_top; · exact sup_congr rfl hfg
  simp only [finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hq_top]
  exact congrArg (· ^ (1 / q.toReal)) (sum_congr rfl fun i hi ↦ by rw [hfg i hi])

lemma finsetLpMixedNorm_mono_finset {s₁ s₂ : Finset ι} (hs : s₁ ⊆ s₂) (q p : ℝ≥0∞)
    (f : ι → X → E) (μ : Measure X) :
    finsetLpMixedNorm s₁ q p f μ ≤ finsetLpMixedNorm s₂ q p f μ := by
  rcases eq_or_ne q 0 with rfl | hq0; · simp
  rcases eq_or_ne q ∞ with rfl | hq_top; · exact sup_mono hs
  rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hq_top,
    finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hq_top]
  exact ENNReal.rpow_le_rpow (sum_le_sum_of_subset hs) (by positivity)

lemma finsetLpMixedNorm_lt_top_of_memLp {s : Finset ι} {q p : ℝ≥0∞} {f : ι → X → E}
    {μ : Measure X} (hf : ∀ i ∈ s, MemLp (f i) p μ) : finsetLpMixedNorm s q p f μ < ∞ := by
  rcases eq_or_ne q 0 with rfl | hq0; · simp
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [finsetLpMixedNorm_top_left, Finset.sup_lt_iff (bot_lt_top : (⊥ : ℝ≥0∞) < ∞)]
    exact fun i hi ↦ (hf i hi).eLpNorm_lt_top
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hq_top]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  rw [ne_eq, ENNReal.sum_eq_top]; push Not
  exact fun i hi ↦ (ENNReal.rpow_lt_top_of_nonneg hq.le (hf i hi).eLpNorm_lt_top.ne).ne

lemma finsetLpMixedNorm_eq_zero_iff {s : Finset ι} {q p : ℝ≥0∞} (hq0 : q ≠ 0)
    {f : ι → X → E} {μ : Measure X} :
    finsetLpMixedNorm s q p f μ = 0 ↔ ∀ i ∈ s, eLpNorm (f i) p μ = 0 := by
  rcases eq_or_ne q ∞ with rfl | hq_top; · simp
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hq_top, ENNReal.rpow_eq_zero_iff]
  simp [hq, hq.not_gt]

/-- The `(ℓ^q, L^p)` decoupling property for `s` and `V` on `(X, μ)` with constant `D`. -/
def HasLpDecoupling (s : Finset ι) (V : ι → Set (X → E)) (q p D : ℝ≥0∞) (μ : Measure X) : Prop :=
  ∀ f : ι → X → E, (∀ i ∈ s, MemLp (f i) p μ) → (∀ i ∈ s, f i ∈ V i) →
    eLpNorm (∑ i ∈ s, f i) p μ ≤ D * finsetLpMixedNorm s q p f μ

lemma hasLpDecoupling_def (s : Finset ι) (V : ι → Set (X → E)) (q p D : ℝ≥0∞) (μ : Measure X) :
    HasLpDecoupling s V q p D μ = ∀ f : ι → X → E, (∀ i ∈ s, MemLp (f i) p μ) →
      (∀ i ∈ s, f i ∈ V i) → eLpNorm (∑ i ∈ s, f i) p μ ≤ D * finsetLpMixedNorm s q p f μ := rfl

@[simp, grind =] lemma hasLpDecoupling_iff {s : Finset ι} {V : ι → Set (X → E)} {q p D : ℝ≥0∞}
    {μ : Measure X} : HasLpDecoupling s V q p D μ ↔ ∀ f : ι → X → E, (∀ i ∈ s, MemLp (f i) p μ) →
      (∀ i ∈ s, f i ∈ V i) → eLpNorm (∑ i ∈ s, f i) p μ ≤ D * finsetLpMixedNorm s q p f μ := Iff.rfl

lemma HasLpDecoupling.mono_const {s : Finset ι} {V : ι → Set (X → E)} {q p D₁ D₂ : ℝ≥0∞}
    {μ : Measure X} (h : HasLpDecoupling s V q p D₁ μ) (hD : D₁ ≤ D₂) :
    HasLpDecoupling s V q p D₂ μ := fun f hf hV ↦ (h f hf hV).trans (mul_le_mul_left hD _)

/-- An empty index set trivially satisfies `(ℓ^q, L^p)` decoupling with any constant `D`. -/
lemma hasLpDecoupling_empty (V : ι → Set (X → E)) (q p D : ℝ≥0∞) (μ : Measure X) :
    HasLpDecoupling ∅ V q p D μ := fun _ _ _ ↦ by simp

/-- A singleton index set `{i}` satisfies `(ℓ^q, L^p)` decoupling with constant `1` when `q ≠ 0`. -/
lemma hasLpDecoupling_singleton (i : ι) (V : ι → Set (X → E)) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (p : ℝ≥0∞) (μ : Measure X) : HasLpDecoupling {i} V q p 1 μ := fun _ _ _ ↦ by simp [hq0]

private lemma eLpNorm_sum_eq_zero_of_finsetLpMixedNorm_eq_zero {s : Finset ι} {q p : ℝ≥0∞}
    (hq0 : q ≠ 0) {f : ι → X → E} {μ : Measure X} (hf : ∀ i ∈ s, MemLp (f i) p μ)
    (h0 : finsetLpMixedNorm s q p f μ = 0) : eLpNorm (∑ i ∈ s, f i) p μ = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact eLpNorm_exponent_zero
      (aestronglyMeasurable_sum s fun i hi ↦ (hf i hi).aestronglyMeasurable)
  have h_each : ∀ i ∈ s, f i =ᵐ[μ] 0 := fun i hi ↦
    (eLpNorm_eq_zero_iff hp0).1 ((finsetLpMixedNorm_eq_zero_iff hq0).1 h0 i hi)
  have hsum : ∑ i ∈ s, f i =ᵐ[μ] 0 := by
    filter_upwards [(ae_ball_iff s.countable_toSet).2 h_each] with x hx; simp [sum_eq_zero hx]
  rw [eLpNorm_congr_ae hsum, eLpNorm_zero]

lemma hasLpDecoupling_top_const (s : Finset ι) (V : ι → Set (X → E)) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (p : ℝ≥0∞) (μ : Measure X) : HasLpDecoupling s V q p ∞ μ := fun f hf _ ↦ by
  by_cases h0 : finsetLpMixedNorm s q p f μ = 0
  · rw [eLpNorm_sum_eq_zero_of_finsetLpMixedNorm_eq_zero hq0 hf h0]; exact zero_le
  · rw [ENNReal.top_mul h0]; exact le_top

/-- The optimal `(ℓ^q, L^p)` decoupling constant for `s : Finset ι` and `V` on `(X, μ)`. -/
noncomputable def decouplingConst (s : Finset ι) (V : ι → Set (X → E)) (q p : ℝ≥0∞)
    (μ : Measure X) : ℝ≥0∞ := sInf {D : ℝ≥0∞ | HasLpDecoupling s V q p D μ}

lemma decouplingConst_def (s : Finset ι) (V : ι → Set (X → E)) (q p : ℝ≥0∞) (μ : Measure X) :
    decouplingConst s V q p μ = sInf {D : ℝ≥0∞ | HasLpDecoupling s V q p D μ} := rfl

/-- Whenever `q ≠ 0`, `s` satisfies `(ℓ^q, L^p)` decoupling with `decouplingConst s V q p μ`. -/
theorem hasLpDecoupling_decouplingConst (s : Finset ι) (V : ι → Set (X → E)) {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (p : ℝ≥0∞) (μ : Measure X) :
    HasLpDecoupling s V q p (decouplingConst s V q p μ) μ := fun f hf hV ↦ by
  set A := finsetLpMixedNorm s q p f μ
  rcases eq_or_ne A 0 with hA0 | hA0
  · rw [eLpNorm_sum_eq_zero_of_finsetLpMixedNorm_eq_zero hq0 hf hA0]; exact zero_le
  · have hA_top : A ≠ ∞ := (finsetLpMixedNorm_lt_top_of_memLp hf).ne
    rw [← ENNReal.div_le_iff_le_mul (Or.inl hA0) (Or.inl hA_top)]
    exact le_sInf fun D hD ↦ (ENNReal.div_le_iff_le_mul (Or.inl hA0) (Or.inl hA_top)).2 (hD f hf hV)

/-- For `q ≠ 0`, `decouplingConst s V q p μ ≤ D` iff `HasLpDecoupling s V q p D μ`. -/
theorem decouplingConst_le_iff {s : Finset ι} {V : ι → Set (X → E)} {q : ℝ≥0∞} (hq0 : q ≠ 0)
    {p D : ℝ≥0∞} {μ : Measure X} : decouplingConst s V q p μ ≤ D ↔ HasLpDecoupling s V q p D μ :=
  ⟨fun h ↦ (hasLpDecoupling_decouplingConst s V hq0 p μ).mono_const h, fun h ↦ sInf_le h⟩

@[simp] lemma decouplingConst_empty (V : ι → Set (X → E)) (q p : ℝ≥0∞) (μ : Measure X) :
    decouplingConst ∅ V q p μ = 0 :=
  nonpos_iff_eq_zero.1 (sInf_le (hasLpDecoupling_empty V q p 0 μ))

/-- The optimal `(ℓ^q, L^p)` decoupling constant of a singleton `{i}` is at most `1` (`q ≠ 0`). -/
lemma decouplingConst_singleton_le_one (i : ι) (V : ι → Set (X → E)) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (p : ℝ≥0∞) (μ : Measure X) : decouplingConst {i} V q p μ ≤ 1 :=
  sInf_le (hasLpDecoupling_singleton i V hq0 p μ)

end MixedNorm

section TrivialAndOrthogonality
variable {ι X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- Universal `ℓ^1 L^p` triangle decoupling (`1 ≤ p`). -/
theorem eLpNorm_sum_le_finsetLpMixedNorm_one (s : Finset ι) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : ι → X → E) (μ : Measure X) : eLpNorm (∑ i ∈ s, f i) p μ ≤ finsetLpMixedNorm s 1 p f μ := by
  rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ one_ne_zero ENNReal.one_ne_top]
  simpa using eLpNorm_sum_le (f := f) (s := s) (μ := μ) hp

/-- Universal `ℓ^q L^p` Hölder ceiling for finite `q ∈ [1, ∞)` and `p ∈ [1, ∞]`. -/
theorem eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm (s : Finset ι) {q p : ℝ≥0∞}
    (hp : 1 ≤ p) (hq1 : 1 ≤ q) (hq_top : q ≠ ∞) (f : ι → X → E) (μ : Measure X) :
    eLpNorm (∑ i ∈ s, f i) p μ ≤
      (#s : ℝ≥0∞) ^ (1 - 1 / q.toReal) * finsetLpMixedNorm s q p f μ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hqr1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq1
  have hq_pos : 0 < q.toReal := zero_lt_one.trans_le hqr1
  have hq_inv : 0 ≤ 1 / q.toReal := (one_div_pos.2 hq_pos).le
  refine (eLpNorm_sum_le hp).trans ?_
  rw [show ∑ i ∈ s, eLpNorm (f i) p μ =
    ((∑ i ∈ s, eLpNorm (f i) p μ) ^ q.toReal) ^ (1 / q.toReal) by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]]
  refine (ENNReal.rpow_le_rpow (ENNReal.rpow_sum_le_const_mul_sum_rpow s _ hqr1) hq_inv).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq_inv, ← ENNReal.rpow_mul, sub_mul, one_mul,
    mul_one_div_cancel hq_pos.ne', finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hq_top]

/-- Universal `ℓ^∞ L^p` triangle bound (`1 ≤ p`). -/
theorem eLpNorm_sum_le_card_mul_finsetLpMixedNorm_top (s : Finset ι) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : ι → X → E) (μ : Measure X) :
    eLpNorm (∑ i ∈ s, f i) p μ ≤ (#s : ℝ≥0∞) * finsetLpMixedNorm s ∞ p f μ := by
  rw [finsetLpMixedNorm_top_left]
  exact (eLpNorm_sum_le hp).trans ((sum_le_sum fun i hi ↦
    le_sup (f := fun j ↦ eLpNorm (f j) p μ) hi).trans_eq (by simp))

/-- Universal Hölder upper bound on the optimal decoupling constant (`1 ≤ p`, `1 ≤ q < ∞`). -/
theorem decouplingConst_le_card_rpow (s : Finset ι) (V : ι → Set (X → E)) {q p : ℝ≥0∞}
    (hp : 1 ≤ p) (hq1 : 1 ≤ q) (hq_top : q ≠ ∞) (μ : Measure X) :
    decouplingConst s V q p μ ≤ (#s : ℝ≥0∞) ^ (1 - 1 / q.toReal) :=
  sInf_le fun f _ _ ↦ eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm s hp hq1 hq_top f μ

/-- Exact `ℓ^2 L^2` Hilbert orthogonality decoupling for pairwise `L^2`-orthogonal packets. -/
theorem eLpNorm_sum_eq_finsetLpMixedNorm_two_of_inner_eq_zero {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {s : Finset ι} {f : ι → X → H}
    {μ : Measure X} (hf : ∀ i ∈ s, MemLp (f i) 2 μ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ x, ⟪f i x, f j x⟫_𝕜 ∂μ = 0) :
    eLpNorm (∑ i ∈ s, f i) 2 μ = finsetLpMixedNorm s 2 2 f μ := by
  classical
  let g : ι → Lp H 2 μ := fun i ↦ if hi : i ∈ s then (hf i hi).toLp (f i) else 0
  have hg_coe : ∀ i ∈ s, (g i : X → H) =ᵐ[μ] f i := fun i hi ↦ by
    simpa only [g, dite_eq_left hi] using (hf i hi).coeFn_toLp
  have hg_norm : ∀ i ∈ s, ‖g i‖ₑ = eLpNorm (f i) 2 μ := fun i hi ↦ by
    simp only [g, dite_eq_left hi, MeasureTheory.Lp.eNorm_toLp]
  have hsum_coe : (⇑(∑ i ∈ s, g i) : X → H) =ᵐ[μ] ∑ i ∈ s, f i := by
    filter_upwards [Lp.coeFn_fun_finsetSum s g,
      (ae_ball_iff s.countable_toSet).2 hg_coe] with x hx1 hx2
    rw [hx1, Finset.sum_apply]; exact sum_congr rfl fun i hi ↦ hx2 i hi
  have hg_orth : Pairwise fun i j ↦ ⟪g i, g j⟫_𝕜 = 0 := fun i j hij ↦ by
    dsimp only
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · rw [L2.inner_def]
        have hae : (fun x ↦ ⟪(g i : X → H) x, (g j : X → H) x⟫_𝕜) =ᵐ[μ]
            fun x ↦ ⟪f i x, f j x⟫_𝕜 := by
          filter_upwards [hg_coe i hi, hg_coe j hj] with x hxi hxj; rw [hxi, hxj]
        rw [integral_congr_ae hae, horth i hi j hj hij]
      · simp [g, hj]
    · simp [g, hi]
  have hpyth : ‖∑ i ∈ s, g i‖ ^ 2 = ∑ i ∈ s, ‖g i‖ ^ 2 :=
    TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hg_orth.set_pairwise s)
  have hpyth_nn : (‖∑ i ∈ s, g i‖₊ : ℝ≥0∞) ^ (2 : ℝ) = ∑ i ∈ s, (‖g i‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
    have hnn : ‖∑ i ∈ s, g i‖₊ ^ 2 = ∑ i ∈ s, ‖g i‖₊ ^ 2 := by ext; simpa using hpyth
    simpa [ENNReal.rpow_two] using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hnn
  rw [← eLpNorm_congr_ae hsum_coe, ← MeasureTheory.Lp.eNorm_def,
    finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
    show (2 : ℝ≥0∞).toReal = 2 by simp,
    show ‖∑ i ∈ s, g i‖ₑ = ((‖∑ i ∈ s, g i‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel (two_ne_zero' ℝ), ENNReal.rpow_one,
        eNorm_eq_nnNorm], hpyth_nn]
  exact congrArg (· ^ (1 / (2 : ℝ))) (sum_congr rfl fun i hi ↦ by
    rw [← eNorm_eq_nnNorm, hg_norm i hi])

/-- Disjoint-support `ℓ^p L^p` identity (`0 < p < ∞`) for almost-everywhere disjoint packets. -/
theorem eLpNorm_sum_eq_finsetLpMixedNorm_of_ae_disjoint {s : Finset ι} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {f : ι → X → E} {μ : Measure X}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ᵐ x ∂μ, f i x = 0 ∨ f j x = 0) :
    eLpNorm (∑ i ∈ s, f i) p μ = finsetLpMixedNorm s p p f μ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (aestronglyMeasurable_sum s hf),
    finsetLpMixedNorm_of_ne_zero_of_ne_top _ hp0 hp_top]
  congr 1
  have hae_all : ∀ᵐ x ∂μ, ∀ i ∈ (s : Set ι), ∀ j ∈ (s : Set ι), i ≠ j → f i x = 0 ∨ f j x = 0 := by
    rw [ae_ball_iff s.countable_toSet]; intro i hi; rw [ae_ball_iff s.countable_toSet]; intro j hj
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne ↦ (hne hij).elim
    · exact (hdisj i hi j hj hij).mono fun _ hx _ ↦ hx
  have hpt : (fun x ↦ ‖(∑ i ∈ s, f i) x‖ₑ ^ p.toReal) =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, ‖f i x‖ₑ ^ p.toReal := by
    filter_upwards [hae_all] with x hx
    rw [Finset.sum_apply]
    by_cases hex : ∃ i ∈ s, f i x ≠ 0
    · rcases hex with ⟨i₀, hi₀, hne₀⟩
      have hother : ∀ j ∈ s, j ≠ i₀ → f j x = 0 := fun j hj hji ↦
        (hx i₀ hi₀ j hj hji.symm).resolve_left hne₀
      rw [sum_eq_single i₀ (fun j hj hji ↦ hother j hj hji) (fun hnot ↦ (hnot hi₀).elim),
        sum_eq_single i₀
          (fun j hj hji ↦ by simp [hother j hj hji, ENNReal.zero_rpow_of_pos hp_pos])
          (fun hnot ↦ (hnot hi₀).elim)]
    · push Not at hex
      rw [sum_eq_zero hex, sum_eq_zero fun i hi ↦ by
        simp [hex i hi, ENNReal.zero_rpow_of_pos hp_pos]]
      simp [ENNReal.zero_rpow_of_pos hp_pos]
  rw [lintegral_congr_ae hpt, lintegral_finsetSum' s fun i hi ↦ (hf i hi).eNorm.pow_const p.toReal]
  exact sum_congr rfl fun i hi ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hf i hi), ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]

end TrivialAndOrthogonality

section ExponentAndMinkowski
variable {ι X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- Discrete `ℓ^q` nesting (`0 < q₁ ≤ q₂ ≤ ∞`). -/
theorem finsetLpMixedNorm_anti_left (s : Finset ι) {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁)
    (hq : q₁ ≤ q₂) (p : ℝ≥0∞) (f : ι → X → E) (μ : Measure X) :
    finsetLpMixedNorm s q₂ p f μ ≤ finsetLpMixedNorm s q₁ p f μ := by
  rcases eq_or_ne q₁ ∞ with rfl | hq₁_top
  · obtain rfl : q₂ = ∞ := top_le_iff.1 hq; exact le_rfl
  have hq₁_pos : 0 < q₁.toReal := ENNReal.toReal_pos hq₁.ne' hq₁_top
  rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq₁.ne' hq₁_top]
  rcases eq_or_ne q₂ ∞ with rfl | hq₂_top
  · rw [finsetLpMixedNorm_top_left]; refine Finset.sup_le fun i hi ↦ ?_
    rw [show eLpNorm (f i) p μ = (eLpNorm (f i) p μ ^ q₁.toReal) ^ (1 / q₁.toReal) by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hq₁_pos.ne', ENNReal.rpow_one]]
    exact ENNReal.rpow_le_rpow
      (single_le_sum (f := fun j ↦ eLpNorm (f j) p μ ^ q₁.toReal) (fun _ _ ↦ zero_le) hi)
      (one_div_pos.2 hq₁_pos).le
  · have hq₂_0 : q₂ ≠ 0 := (hq₁.trans_le hq).ne'
    rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq₂_0 hq₂_top]
    have htsum := ENNReal.Lq_le_Lp_tsum (fun i : s ↦ eLpNorm (f i) p μ) hq₁_pos
      (ENNReal.toReal_mono hq₂_top hq)
    rwa [tsum_fintype, tsum_fintype,
      s.sum_coe_sort (fun i ↦ eLpNorm (f i) p μ ^ q₂.toReal),
      s.sum_coe_sort (fun i ↦ eLpNorm (f i) p μ ^ q₁.toReal)] at htsum

/-- Reverse Hölder comparison between discrete exponents (`0 < q₁ ≤ q₂ < ∞`). -/
theorem finsetLpMixedNorm_le_card_rpow_mul (s : Finset ι) {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁)
    (hq : q₁ ≤ q₂) (hq₂_top : q₂ ≠ ∞) (p : ℝ≥0∞) (f : ι → X → E) (μ : Measure X) :
    finsetLpMixedNorm s q₁ p f μ ≤
      (#s : ℝ≥0∞) ^ (1 / q₁.toReal - 1 / q₂.toReal) * finsetLpMixedNorm s q₂ p f μ := by
  have hq₁_top : q₁ ≠ ∞ := ne_top_of_le_ne_top hq₂_top hq
  have hq₂_0 : q₂ ≠ 0 := (hq₁.trans_le hq).ne'
  have hq₁_pos : 0 < q₁.toReal := ENNReal.toReal_pos hq₁.ne' hq₁_top
  have hq₂_pos : 0 < q₂.toReal := ENNReal.toReal_pos hq₂_0 hq₂_top
  have hr : 1 ≤ q₂.toReal / q₁.toReal := (one_le_div hq₁_pos).2 (ENNReal.toReal_mono hq₂_top hq)
  have hinv : 0 ≤ 1 / q₂.toReal := (one_div_pos.2 hq₂_pos).le
  rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq₁.ne' hq₁_top,
    finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq₂_0 hq₂_top]
  have hpow : (∑ i ∈ s, eLpNorm (f i) p μ ^ q₁.toReal) ^ (q₂.toReal / q₁.toReal) ≤
      (#s : ℝ≥0∞) ^ (q₂.toReal / q₁.toReal - 1) * ∑ i ∈ s, eLpNorm (f i) p μ ^ q₂.toReal := by
    refine (ENNReal.rpow_sum_le_const_mul_sum_rpow s _ hr).trans_eq ?_
    congr 2; ext i; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq₁_pos.ne']
  rw [show (∑ i ∈ s, eLpNorm (f i) p μ ^ q₁.toReal) ^ (1 / q₁.toReal) =
    ((∑ i ∈ s, eLpNorm (f i) p μ ^ q₁.toReal) ^ (q₂.toReal / q₁.toReal)) ^ (1 / q₂.toReal) by
      rw [← ENNReal.rpow_mul, div_mul_div_cancel₀' hq₂_pos.ne']]
  refine (ENNReal.rpow_le_rpow hpow hinv).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hinv, ← ENNReal.rpow_mul]
  congr 2; field_simp [hq₁_pos.ne', hq₂_pos.ne']

/-- Monotonicity of `(ℓ^q, L^p)` decoupling in the discrete exponent (`0 < q₁ ≤ q₂`). -/
theorem HasLpDecoupling.of_exponent_le {s : Finset ι} {V : ι → Set (X → E)} {q₁ q₂ p D : ℝ≥0∞}
    {μ : Measure X} (h : HasLpDecoupling s V q₂ p D μ) (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) :
    HasLpDecoupling s V q₁ p D μ :=
  fun f hf hV ↦ (h f hf hV).trans (mul_le_mul_right (finsetLpMixedNorm_anti_left s hq₁ hq p f μ) D)

/-- Reverse Hölder transfer of `(ℓ^q, L^p)` decoupling from `q₁` to `q₂` (`0 < q₁ ≤ q₂ < ∞`). -/
theorem HasLpDecoupling.card_rpow_mul_of_exponent_le {s : Finset ι} {V : ι → Set (X → E)}
    {q₁ q₂ p D : ℝ≥0∞} {μ : Measure X} (h : HasLpDecoupling s V q₁ p D μ)
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (hq₂_top : q₂ ≠ ∞) :
    HasLpDecoupling s V q₂ p ((#s : ℝ≥0∞) ^ (1 / q₁.toReal - 1 / q₂.toReal) * D) μ :=
  fun f hf hV ↦ ((h f hf hV).trans
    (mul_le_mul_right (finsetLpMixedNorm_le_card_rpow_mul s hq₁ hq hq₂_top p f μ) D)).trans_eq
    (by rw [← mul_assoc, mul_comm D])

/-- Monotonicity of the optimal `(ℓ^q, L^p)` decoupling constant in `q` (`0 < q₁ ≤ q₂`). -/
theorem decouplingConst_mono_left {s : Finset ι} {V : ι → Set (X → E)} {q₁ q₂ p : ℝ≥0∞}
    {μ : Measure X} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) :
    decouplingConst s V q₁ p μ ≤ decouplingConst s V q₂ p μ :=
  sInf_le ((hasLpDecoupling_decouplingConst s V (hq₁.trans_le hq).ne' p μ).of_exponent_le hq₁ hq)

/-- Reverse Hölder comparison for optimal `(ℓ^q, L^p)` decoupling constants (`0 < q₁ ≤ q₂ < ∞`). -/
theorem decouplingConst_le_card_rpow_mul_decouplingConst {s : Finset ι} {V : ι → Set (X → E)}
    {q₁ q₂ p : ℝ≥0∞} {μ : Measure X} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (hq₂_top : q₂ ≠ ∞) :
    decouplingConst s V q₂ p μ ≤
      (#s : ℝ≥0∞) ^ (1 / q₁.toReal - 1 / q₂.toReal) * decouplingConst s V q₁ p μ :=
  sInf_le ((hasLpDecoupling_decouplingConst s V hq₁.ne' p μ).card_rpow_mul_of_exponent_le
    hq₁ hq hq₂_top)

/-- Minkowski `ℓ^q`-to-`L^p` dominance (`1 ≤ q ≤ p < ∞` on an `SFinite` measure space). -/
theorem lintegral_rpow_sum_rpow_le_finsetLpMixedNorm {s : Finset ι} {q p : ℝ≥0∞}
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hp_top : p ≠ ∞) {f : ι → X → E} {μ : Measure X} [SFinite μ]
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    (∫⁻ x, (∑ i ∈ s, ‖f i x‖ₑ ^ q.toReal) ^ (p.toReal / q.toReal) ∂μ) ^ (1 / p.toReal) ≤
      finsetLpMixedNorm s q p f μ := by
  let _ : MeasurableSpace s := ⊤
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_top : q ≠ ∞ := ne_top_of_le_ne_top hp_top hqp
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (hq1.trans hqp)).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hr : 1 ≤ p.toReal / q.toReal := (one_le_div hq_pos).2 (ENNReal.toReal_mono hp_top hqp)
  let G : X → s → ℝ≥0∞ := fun x j ↦ ‖f j.val x‖ₑ ^ q.toReal
  have hG_meas : AEMeasurable (uncurry G) (μ.prod Measure.count) := by
    classical
    let F : s → X × s → ℝ≥0∞ := fun j z ↦ if z.2 = j then G z.1 j else 0
    rw [show uncurry G = fun z ↦ ∑ j ∈ (univ : Finset s), F j z by ext ⟨x, j⟩; simp [F]]
    refine Finset.aemeasurable_fun_sum (univ : Finset s) fun j _ ↦ ?_
    have hslice : AEMeasurable (fun z : X × s ↦ G z.1 j) (μ.prod Measure.count) :=
      ((hf j.val j.property).eNorm.pow_const q.toReal).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    exact (hslice.indicator (measurable_snd (measurableSet_singleton j))).congr
      (Eventually.of_forall fun z ↦ by by_cases hz : z.2 = j <;> simp [F, Set.indicator, hz])
  have hsum_eq : ∀ x, ∑ i ∈ s, ‖f i x‖ₑ ^ q.toReal = ∫⁻ j : s, G x j ∂Measure.count := fun x ↦ by
    rw [lintegral_count, tsum_fintype, ← Finset.sum_attach s]; rfl
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := μ) (ν := Measure.count) hG_meas hr
  have hlhs :
      (∫⁻ x, (∑ i ∈ s, ‖f i x‖ₑ ^ q.toReal) ^ (p.toReal / q.toReal) ∂μ) ^ (1 / p.toReal) =
      ((∫⁻ x, (∫⁻ j : s, G x j ∂Measure.count) ^ (p.toReal / q.toReal) ∂μ) ^
        (1 / (p.toReal / q.toReal))) ^ (1 / q.toReal) := by
    simp_rw [hsum_eq]; rw [← ENNReal.rpow_mul, one_div_div]
    congr 1; field_simp [hq_pos.ne', hp_pos.ne']
  rw [hlhs, finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hq_top]
  refine ENNReal.rpow_le_rpow (hmink.trans_eq ?_) (one_div_pos.2 hq_pos).le
  rw [lintegral_count, tsum_fintype, ← Finset.sum_attach s]; refine sum_congr rfl fun j _ ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hf j.val j.property)]
  simp_rw [show ∀ x, G x j ^ (p.toReal / q.toReal) = ‖f j.val x‖ₑ ^ p.toReal from fun x ↦ by
    dsimp [G]; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq_pos.ne'], one_div_div]
  rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp_pos.ne']

/-- Square-function specialization (`2 ≤ p < ∞`) on an `SFinite` measure space. -/
theorem eLpNorm_rpow_sum_sq_le_finsetLpMixedNorm_two {s : Finset ι} {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hp_top : p ≠ ∞) {f : ι → X → E} {μ : Measure X} [SFinite μ]
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    eLpNorm (fun x ↦ (∑ i ∈ s, ‖f i x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) p μ ≤
      finsetLpMixedNorm s 2 p f μ := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (∑ i ∈ s, ‖f i x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) μ :=
    ((Finset.aemeasurable_fun_sum s fun i hi ↦
      (hf i hi).eNorm.pow_const (2 : ℝ)).pow_const (1 / (2 : ℝ))).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_two.trans_le hp2).ne' hp_top hmeas]
  refine (lintegral_rpow_sum_rpow_le_finsetLpMixedNorm one_le_two hp2 hp_top hf).trans_eq' ?_
  congr 1; refine lintegral_congr fun x ↦ ?_
  rw [eNorm_eq_self, ← ENNReal.rpow_mul, show (2 : ℝ≥0∞).toReal = 2 by simp, one_div_mul_eq_div]

end ExponentAndMinkowski

section MultiScale
variable {ι κ X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- Multi-scale `(ℓ^q, L^p)` decoupling multiplicativity across disjoint tile refinements
`s.biUnion T` (`1 ≤ p`, `q ≠ 0`) under sum-closure of `V i` over `T i`. -/
theorem HasLpDecoupling.biUnion [DecidableEq κ] {s : Finset ι} {T : ι → Finset κ}
    {V : ι → Set (X → E)} {W : κ → Set (X → E)} {q p D₁ D₂ : ℝ≥0∞} {μ : Measure X}
    (hp : 1 ≤ p) (hq0 : q ≠ 0) (hdisj : (s : Set ι).PairwiseDisjoint T)
    (hsum_mem : ∀ i ∈ s, ∀ g : κ → X → E, (∀ j ∈ T i, MemLp (g j) p μ) →
      (∀ j ∈ T i, g j ∈ W j) → (∑ j ∈ T i, g j) ∈ V i)
    (h₁ : HasLpDecoupling s V q p D₁ μ)
    (h₂ : ∀ i ∈ s, HasLpDecoupling (T i) W q p D₂ μ) :
    HasLpDecoupling (s.biUnion T) W q p (D₁ * D₂) μ := by
  intro g hg hW
  let F : ι → X → E := fun i ↦ ∑ j ∈ T i, g j
  have hF_mem : ∀ i ∈ s, MemLp (F i) p μ := fun i hi ↦
    (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).2
      ((eLpNorm_sum_le hp).trans_lt (ENNReal.sum_lt_top.2 fun j hj ↦
        (hg j (mem_biUnion.2 ⟨i, hi, hj⟩)).eLpNorm_lt_top))
  have hF_V : ∀ i ∈ s, F i ∈ V i := fun i hi ↦
    hsum_mem i hi g (fun j hj ↦ hg j (mem_biUnion.2 ⟨i, hi, hj⟩))
      (fun j hj ↦ hW j (mem_biUnion.2 ⟨i, hi, hj⟩))
  have hF_le : ∀ i ∈ s, eLpNorm (F i) p μ ≤ D₂ * finsetLpMixedNorm (T i) q p g μ :=
    fun i hi ↦ h₂ i hi g (fun j hj ↦ hg j (mem_biUnion.2 ⟨i, hi, hj⟩))
      (fun j hj ↦ hW j (mem_biUnion.2 ⟨i, hi, hj⟩))
  have hmix : finsetLpMixedNorm s q p F μ ≤ D₂ * finsetLpMixedNorm (s.biUnion T) q p g μ := by
    rcases eq_or_ne q ∞ with rfl | hq_top
    · rw [finsetLpMixedNorm_top_left, finsetLpMixedNorm_top_left, Finset.sup_biUnion]
      refine Finset.sup_le fun i hi ↦ (hF_le i hi).trans ?_
      rw [finsetLpMixedNorm_top_left]
      exact mul_le_mul_right (le_sup (f := fun i ↦ (T i).sup (fun j ↦ eLpNorm (g j) p μ)) hi) D₂
    · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
      have hq_inv : 0 ≤ 1 / q.toReal := (one_div_pos.2 hq_pos).le
      rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hq_top,
        finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hq_top, Finset.sum_biUnion hdisj]
      have hstep : ∑ i ∈ s, eLpNorm (F i) p μ ^ q.toReal ≤
          D₂ ^ q.toReal * ∑ i ∈ s, ∑ j ∈ T i, eLpNorm (g j) p μ ^ q.toReal := by
        rw [mul_sum]; refine sum_le_sum fun i hi ↦ (ENNReal.rpow_le_rpow (hF_le i hi)
          hq_pos.le).trans_eq ?_
        rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hq_top,
          ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
      refine (ENNReal.rpow_le_rpow hstep hq_inv).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq_inv, ← ENNReal.rpow_mul,
        mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
  rw [Finset.sum_biUnion hdisj]
  exact ((h₁ F hF_mem hF_V).trans (mul_le_mul_right hmix D₁)).trans_eq (mul_assoc _ _ _).symm

/-- Submultiplicativity of `decouplingConst` across disjoint tile refinements `s.biUnion T`. -/
theorem decouplingConst_biUnion_le [DecidableEq κ] {s : Finset ι} {T : ι → Finset κ}
    {V : ι → Set (X → E)} {W : κ → Set (X → E)} {q p : ℝ≥0∞} {μ : Measure X}
    (hp : 1 ≤ p) (hq0 : q ≠ 0) (hdisj : (s : Set ι).PairwiseDisjoint T)
    (hsum_mem : ∀ i ∈ s, ∀ g : κ → X → E, (∀ j ∈ T i, MemLp (g j) p μ) →
      (∀ j ∈ T i, g j ∈ W j) → (∑ j ∈ T i, g j) ∈ V i) :
    decouplingConst (s.biUnion T) W q p μ ≤
      decouplingConst s V q p μ * s.sup (fun i ↦ decouplingConst (T i) W q p μ) := by
  rcases s.eq_empty_or_nonempty with rfl | _
  · simp
  · exact sInf_le <| HasLpDecoupling.biUnion hp hq0 hdisj hsum_mem
      (hasLpDecoupling_decouplingConst s V hq0 p μ) fun i hi ↦
        (hasLpDecoupling_decouplingConst (T i) W hq0 p μ).mono_const
          (le_sup (f := fun j ↦ decouplingConst (T j) W q p μ) hi)

end MultiScale

section MeasureScaling
variable {ι X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]

/-- Measure-scaling formula for `eLpNorm` under `T : X ≃ᵐ Y` with `Measure.map T μ = c • ν`. -/
theorem eLpNorm_comp_measurableEquiv_of_map_eq_smul (T : X ≃ᵐ Y) {μ : Measure X} {ν : Measure Y}
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ∞) (hmap : Measure.map T μ = c • ν)
    (p : ℝ≥0∞) (h : Y → E) :
    eLpNorm (h ∘ T) p μ = c ^ (1 / p.toReal) * eLpNorm h p ν := by
  by_cases hh : AEStronglyMeasurable h ν
  · rcases eq_or_ne p 0 with rfl | hp0
    · simp [hh, T.measurableEmbedding.aestronglyMeasurable_map_iff.1 (hmap ▸ hh.smul_measure c)]
    · rcases eq_or_ne p ∞ with rfl | hp_top
      · rw [← T.measurableEmbedding.eLpNorm_map_measure, hmap]
        simp [eLpNorm_exponent_top hh, eLpNorm_exponent_top (hh.smul_measure c),
          eLpNormEssSup, essSup_ennreal_smul_measure hc0]
      · rw [← T.measurableEmbedding.eLpNorm_map_measure, hmap,
          eLpNorm_smul_measure_of_ne_zero_of_ne_top hp0 hp_top,
          smul_eq_mul, one_div, ENNReal.toReal_inv, one_div]
  · have hh_smul : ¬ AEStronglyMeasurable h (c • ν) := fun hsm ↦ hh <| by
      rw [show ν = c⁻¹ • (c • ν) by rw [smul_smul, ENNReal.inv_mul_cancel hc0 hc_top, one_smul]]
      exact hsm.smul_measure c⁻¹
    have hh_comp : ¬ AEStronglyMeasurable (h ∘ T) μ := by
      rw [← T.measurableEmbedding.aestronglyMeasurable_map_iff, hmap]; exact hh_smul
    rw [eLpNorm_of_not_aestronglyMeasurable hh_comp, eLpNorm_of_not_aestronglyMeasurable hh,
      ENNReal.mul_top]
    exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc0) hc_top).ne'

/-- Equivalence of `MemLp` under pullback along a measure-scaling measurable equivalence `T`. -/
theorem memLp_comp_measurableEquiv_iff_of_map_eq_smul (T : X ≃ᵐ Y) {μ : Measure X} {ν : Measure Y}
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ∞) (hmap : Measure.map T μ = c • ν)
    {p : ℝ≥0∞} {h : Y → E} : MemLp (h ∘ T) p μ ↔ MemLp h p ν := by
  rw [← T.memLp_map_measure_iff, hmap]
  refine ⟨fun hh ↦ ?_, fun hh ↦ hh.of_measure_le_smul hc_top le_rfl⟩
  rw [show ν = c⁻¹ • (c • ν) by rw [smul_smul, ENNReal.inv_mul_cancel hc0 hc_top, one_smul]]
  exact hh.of_measure_le_smul (ENNReal.inv_ne_top.2 hc0) le_rfl

/-- Measure-scaling formula for `finsetLpMixedNorm` (`q ≠ 0`) under `Measure.map T μ = c • ν`. -/
theorem finsetLpMixedNorm_comp_measurableEquiv_of_map_eq_smul (T : X ≃ᵐ Y)
    {μ : Measure X} {ν : Measure Y} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ∞)
    (hmap : Measure.map T μ = c • ν) (s : Finset ι) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (p : ℝ≥0∞) (f : ι → Y → E) :
    finsetLpMixedNorm s q p (fun i ↦ f i ∘ T) μ =
      c ^ (1 / p.toReal) * finsetLpMixedNorm s q p f ν := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · simp only [finsetLpMixedNorm_top_left,
      eLpNorm_comp_measurableEquiv_of_map_eq_smul T hc0 hc_top hmap p]
    exact (apply_sup_eq_sup_comp_of_linearOrder (fun x : ℝ≥0∞ ↦ c ^ (1 / p.toReal) * x)
      (fun _ _ hxy ↦ mul_le_mul_right hxy _) (by simp)).symm
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hq_top,
    finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hq_top]
  simp_rw [show ∀ i, eLpNorm (f i ∘ T) p μ ^ q.toReal =
    (c ^ (1 / p.toReal)) ^ q.toReal * eLpNorm (f i) p ν ^ q.toReal from fun i ↦ by
      rw [eLpNorm_comp_measurableEquiv_of_map_eq_smul T hc0 hc_top hmap p (f i),
        ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le], ← mul_sum]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hq_pos).le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]

/-- Exact invariance of `HasLpDecoupling` (`q ≠ 0`) under `T : X ≃ᵐ Y` scaling `μ` to `c • ν`. -/
theorem hasLpDecoupling_comp_measurableEquiv_iff_of_map_eq_smul (T : X ≃ᵐ Y)
    {μ : Measure X} {ν : Measure Y} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ∞)
    (hmap : Measure.map T μ = c • ν) (s : Finset ι) (V : ι → Set (Y → E))
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (p D : ℝ≥0∞) :
    HasLpDecoupling s (fun i ↦ (· ∘ T) '' V i) q p D μ ↔ HasLpDecoupling s V q p D ν := by
  have hc_pos : c ^ (1 / p.toReal) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc0) hc_top).ne'
  have hc_fin : c ^ (1 / p.toReal) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hc_top).ne
  constructor
  · intro hD f hf hV
    have hfT : ∀ i ∈ s, MemLp (f i ∘ T) p μ := fun i hi ↦
      (memLp_comp_measurableEquiv_iff_of_map_eq_smul T hc0 hc_top hmap).2 (hf i hi)
    have hbound := hD (fun i ↦ f i ∘ T) hfT fun i hi ↦ ⟨f i, hV i hi, rfl⟩
    rw [show (∑ i ∈ s, (f i ∘ T)) = (∑ i ∈ s, f i) ∘ T by ext x; simp [Finset.sum_apply],
      eLpNorm_comp_measurableEquiv_of_map_eq_smul T hc0 hc_top hmap p,
      finsetLpMixedNorm_comp_measurableEquiv_of_map_eq_smul T hc0 hc_top hmap s hq0 p f,
      ← mul_assoc, mul_comm D (c ^ (1 / p.toReal)), mul_assoc] at hbound
    have hinv := mul_le_mul_right hbound (c ^ (1 / p.toReal))⁻¹
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc_pos hc_fin, one_mul, one_mul] at hinv
  · intro hD g hg hV
    classical
    let f : ι → Y → E := fun i ↦ if hi : i ∈ s then (hV i hi).choose else fun _ ↦ 0
    have hf_eq : ∀ i ∈ s, f i ∘ T = g i := fun i hi ↦ by
      simpa only [f, dite_eq_left hi] using (hV i hi).choose_spec.2
    have hf_V : ∀ i ∈ s, f i ∈ V i := fun i hi ↦ by
      simpa only [f, dite_eq_left hi] using (hV i hi).choose_spec.1
    have hf_mem : ∀ i ∈ s, MemLp (f i) p ν := fun i hi ↦
      (memLp_comp_measurableEquiv_iff_of_map_eq_smul T hc0 hc_top hmap).1
        ((hf_eq i hi).symm ▸ hg i hi)
    rw [show ∑ i ∈ s, g i = (∑ i ∈ s, f i) ∘ T by
      ext x; simp only [Finset.sum_apply, Function.comp_apply]
      exact sum_congr rfl fun i hi ↦ (congrFun (hf_eq i hi) x).symm,
      finsetLpMixedNorm_congr (g := fun i ↦ f i ∘ T) rfl fun i hi ↦ by rw [hf_eq i hi],
      eLpNorm_comp_measurableEquiv_of_map_eq_smul T hc0 hc_top hmap p,
      finsetLpMixedNorm_comp_measurableEquiv_of_map_eq_smul T hc0 hc_top hmap s hq0 p f,
      ← mul_assoc, mul_comm D (c ^ (1 / p.toReal)), mul_assoc]
    exact mul_le_mul_right (hD f hf_mem hf_V) _

/-- Exact invariance of `decouplingConst` (`q ≠ 0`) under `T : X ≃ᵐ Y` scaling `μ` to `c • ν`. -/
theorem decouplingConst_comp_measurableEquiv_of_map_eq_smul (T : X ≃ᵐ Y)
    {μ : Measure X} {ν : Measure Y} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ∞)
    (hmap : Measure.map T μ = c • ν) (s : Finset ι) (V : ι → Set (Y → E))
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (p : ℝ≥0∞) :
    decouplingConst s (fun i ↦ (· ∘ T) '' V i) q p μ = decouplingConst s V q p ν := by
  simp only [decouplingConst,
    hasLpDecoupling_comp_measurableEquiv_iff_of_map_eq_smul T hc0 hc_top hmap s V hq0 p]

end MeasureScaling

section BroadNarrow
variable {ι X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- Pointwise Bourgain–Guth broad–narrow bound in off-diagonal sum form. -/
theorem sum_le_sup_add_sum_offDiag_rpow_half (s : Finset ι) (a : ι → ℝ≥0∞) :
    ∑ i ∈ s, a i ≤ s.sup a + ∑ ij ∈ s.offDiag, (a ij.1 * a ij.2) ^ (1 / 2 : ℝ) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs; · simp
  obtain ⟨i₀, hi₀, hsup⟩ := exists_mem_eq_sup s hs a
  rw [← add_sum_erase s a hi₀, ← hsup]; refine add_le_add le_rfl ?_
  let emb : ι ↪ ι × ι := ⟨fun j ↦ (i₀, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hsub : (s.erase i₀).map emb ⊆ s.offDiag := fun ij hij ↦ by
    rcases mem_map.1 hij with ⟨j, hj, rfl⟩
    exact mem_offDiag.2 ⟨hi₀, mem_of_mem_erase hj, (ne_of_mem_erase hj).symm⟩
  refine ((sum_le_sum (g := fun j ↦ (a i₀ * a j) ^ (1 / 2 : ℝ)) fun j hj ↦ ?_).trans_eq
    (sum_map (s.erase i₀) emb (fun ij ↦ (a ij.1 * a ij.2) ^ (1 / 2 : ℝ))).symm).trans
    (sum_le_sum_of_subset hsub)
  rw [one_div, ENNReal.le_rpow_inv_iff zero_lt_two, ENNReal.rpow_two, sq]
  exact mul_le_mul_left (hsup ▸ le_sup (mem_of_mem_erase hj)) _

/-- Pointwise Bourgain–Guth broad–narrow bound in off-diagonal supremum form. -/
theorem sum_le_sup_add_card_sub_one_mul_sup_offDiag_rpow_half (s : Finset ι) (a : ι → ℝ≥0∞) :
    ∑ i ∈ s, a i ≤ s.sup a +
      ((#s - 1 : ℕ) : ℝ≥0∞) * s.offDiag.sup (fun ij ↦ (a ij.1 * a ij.2) ^ (1 / 2 : ℝ)) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs; · simp
  obtain ⟨i₀, hi₀, hsup⟩ := exists_mem_eq_sup s hs a
  rw [← add_sum_erase s a hi₀, ← hsup]; refine add_le_add le_rfl ?_
  refine (sum_le_sum (g := fun _ ↦ s.offDiag.sup (fun ij ↦ (a ij.1 * a ij.2) ^ (1 / 2 : ℝ)))
    fun j hj ↦ ?_).trans_eq (by simp [card_erase_of_mem hi₀])
  have hij : (i₀, j) ∈ s.offDiag :=
    mem_offDiag.2 ⟨hi₀, mem_of_mem_erase hj, (ne_of_mem_erase hj).symm⟩
  refine le_trans ?_ (le_sup (f := fun ij ↦ (a ij.1 * a ij.2) ^ (1 / 2 : ℝ)) hij)
  rw [one_div, ENNReal.le_rpow_inv_iff zero_lt_two, ENNReal.rpow_two, sq]
  exact mul_le_mul_left (hsup ▸ le_sup (mem_of_mem_erase hj)) _

/-- Global `L^p` Bourgain–Guth broad–narrow reduction (`1 ≤ p < ∞`). -/
theorem eLpNorm_sum_le_finsetLpMixedNorm_add_sum_offDiag {s : Finset ι}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : ι → X → E} {μ : Measure X}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    eLpNorm (∑ i ∈ s, f i) p μ ≤
      finsetLpMixedNorm s p p f μ +
        ∑ ij ∈ s.offDiag, eLpNorm (fun x ↦ (‖f ij.1 x‖ₑ * ‖f ij.2 x‖ₑ) ^ (1 / 2 : ℝ)) p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let M : X → ℝ≥0∞ := fun x ↦ s.sup (fun i ↦ ‖f i x‖ₑ)
  let G : ι × ι → X → ℝ≥0∞ := fun ij x ↦ (‖f ij.1 x‖ₑ * ‖f ij.2 x‖ₑ) ^ (1 / 2 : ℝ)
  have hM_meas : AEStronglyMeasurable M μ :=
    ((AEMeasurable.biSup (s : Set ι) s.countable_toSet fun i hi ↦ (hf i hi).eNorm).congr
      (Eventually.of_forall fun x ↦
        (Finset.sup_eq_iSup s fun i ↦ ‖f i x‖ₑ).symm)).aestronglyMeasurable
  have hpt : ∀ x, ‖(∑ i ∈ s, f i) x‖ₑ ≤ ‖(M + ∑ ij ∈ s.offDiag, G ij) x‖ₑ := fun x ↦ by
    rw [Finset.sum_apply, Pi.add_apply, Finset.sum_apply, eNorm_eq_self]
    exact (eNorm_sum_le s (fun i ↦ f i x)).trans (sum_le_sup_add_sum_offDiag_rpow_half s _)
  have hM_le : eLpNorm M p μ ≤ finsetLpMixedNorm s p p f μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hM_meas,
      finsetLpMixedNorm_of_ne_zero_of_ne_top _ hp0 hp_top]
    refine ENNReal.rpow_le_rpow
      ((lintegral_mono (g := fun x ↦ ∑ i ∈ s, ‖f i x‖ₑ ^ p.toReal) fun x ↦ ?_).trans_eq ?_)
      (one_div_pos.2 hp_pos).le
    · rw [eNorm_eq_self]
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp [M, ENNReal.zero_rpow_of_pos hp_pos]
      · obtain ⟨i₀, hi₀, hsup⟩ := exists_mem_eq_sup s hs (fun i ↦ ‖f i x‖ₑ)
        dsimp [M]; rw [hsup]
        exact single_le_sum (f := fun i ↦ ‖f i x‖ₑ ^ p.toReal) (fun _ _ ↦ zero_le) hi₀
    · rw [lintegral_finsetSum' s fun i hi ↦ (hf i hi).eNorm.pow_const p.toReal]
      exact sum_congr rfl fun i hi ↦ by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hf i hi), ← ENNReal.rpow_mul,
          one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  exact ((eLpNorm_mono_eNorm (aestronglyMeasurable_sum s hf) hpt).trans
    (eLpNorm_add_le hp)).trans (add_le_add hM_le (eLpNorm_sum_le hp))

private lemma sum_offDiag_rpow_half_le (s : Finset ι) (c : ι → ℝ≥0∞) :
    ∑ ij ∈ s.offDiag, c ij.1 ^ (1 / 2 : ℝ) * c ij.2 ^ (1 / 2 : ℝ) ≤
      (#s : ℝ≥0∞) ^ (3 / 2 : ℝ) * (∑ i ∈ s, c i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  classical
  have hsub : s.offDiag ⊆ s ×ˢ s := fun ij hij ↦
    mem_product.2 ⟨(mem_offDiag.1 hij).1, (mem_offDiag.1 hij).2.1⟩
  have h1 : (∑ i ∈ s, c i ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤ (#s : ℝ≥0∞) * ∑ i ∈ s, c i := by
    refine (ENNReal.rpow_sum_le_const_mul_sum_rpow s _ one_le_two).trans_eq ?_
    rw [show (2 : ℝ) - 1 = 1 by ring, ENNReal.rpow_one]
    exact congrArg _ (sum_congr rfl fun i _ ↦ by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (two_ne_zero' ℝ), ENNReal.rpow_one])
  have h2 : ∑ i ∈ s, c i ≤
      (#s : ℝ≥0∞) ^ (1 / 2 : ℝ) * (∑ i ∈ s, c i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [show ∑ i ∈ s, c i = ((∑ i ∈ s, c i) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel (two_ne_zero' ℝ), ENNReal.rpow_one]]
    refine (ENNReal.rpow_le_rpow (ENNReal.rpow_sum_le_const_mul_sum_rpow s c one_le_two)
      (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]; congr 2; ring
  calc
    ∑ ij ∈ s.offDiag, c ij.1 ^ (1 / 2 : ℝ) * c ij.2 ^ (1 / 2 : ℝ)
      ≤ (∑ i ∈ s, c i ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        refine (sum_le_sum_of_subset hsub).trans_eq ?_
        rw [sum_product]; dsimp only; rw [← sum_mul_sum, ENNReal.rpow_two, sq]
    _ ≤ (#s : ℝ≥0∞) * ((#s : ℝ≥0∞) ^ (1 / 2 : ℝ) * (∑ i ∈ s, c i ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
        h1.trans (mul_le_mul_right h2 (#s : ℝ≥0∞))
    _ = (#s : ℝ≥0∞) ^ (3 / 2 : ℝ) * (∑ i ∈ s, c i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← mul_assoc]; congr 1; nth_rw 1 [← ENNReal.rpow_one (#s : ℝ≥0∞)]
        rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity)]; congr 1; ring

/-- Bilinear transversal `ℓ^2 L^p` decoupling reduction (`2 ≤ p < ∞`) from off-diagonal bounds. -/
theorem eLpNorm_sum_le_of_offDiag_bilinear_bound {s : Finset ι} {p B : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hp_top : p ≠ ∞) {f : ι → X → E} {μ : Measure X}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ)
    (hbilin : ∀ ij ∈ s.offDiag,
      eLpNorm (fun x ↦ (‖f ij.1 x‖ₑ * ‖f ij.2 x‖ₑ) ^ (1 / 2 : ℝ)) p μ ≤
        B * eLpNorm (f ij.1) p μ ^ (1 / 2 : ℝ) * eLpNorm (f ij.2) p μ ^ (1 / 2 : ℝ)) :
    eLpNorm (∑ i ∈ s, f i) p μ ≤
      (1 + B * (#s : ℝ≥0∞) ^ (3 / 2 : ℝ)) * finsetLpMixedNorm s 2 p f μ := by
  have hbroad : ∑ ij ∈ s.offDiag,
      eLpNorm (fun x ↦ (‖f ij.1 x‖ₑ * ‖f ij.2 x‖ₑ) ^ (1 / 2 : ℝ)) p μ ≤
        B * (#s : ℝ≥0∞) ^ (3 / 2 : ℝ) * finsetLpMixedNorm s 2 p f μ := by
    refine ((sum_le_sum fun ij hij ↦ (hbilin ij hij).trans_eq (mul_assoc _ _ _)).trans_eq
      (mul_sum _ _ _).symm).trans ((mul_le_mul_right
        (sum_offDiag_rpow_half_le s (fun i ↦ eLpNorm (f i) p μ)) B).trans_eq ?_)
    rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top]; simp [mul_assoc]
  exact ((eLpNorm_sum_le_finsetLpMixedNorm_add_sum_offDiag (one_le_two.trans hp2) hp_top hf).trans
    (add_le_add (finsetLpMixedNorm_anti_left s zero_lt_two hp2 p f μ) hbroad)).trans_eq
    (by rw [add_mul, one_mul])

end BroadNarrow

section FlatSharpness

/-- The unit-interval indicator function `1_{[0, 1]} : ℝ → ℝ`. -/
noncomputable def unitIntervalIndicator : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)

lemma unitIntervalIndicator_def :
    unitIntervalIndicator = (Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ) := rfl

@[simp, grind =] lemma unitIntervalIndicator_apply (x : ℝ) :
    unitIntervalIndicator x = ((Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)) x := rfl

/-- The unit-interval indicator `1_{[0, 1]}` belongs to `L^p(ℝ, volume)` for every `p : ℝ≥0∞`. -/
theorem memLp_unitIntervalIndicator (p : ℝ≥0∞) : MemLp unitIntervalIndicator p volume :=
  memLp_indicator_const p measurableSet_Icc.nullMeasurableSet (1 : ℝ)
    (Or.inr (Real.volume_Icc ▸ ENNReal.ofReal_ne_top))

/-- For every `p ≠ 0`, `‖1_{[0, 1]}‖_{L^p(volume)} = 1`. -/
theorem eLpNorm_unitIntervalIndicator {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    eLpNorm unitIntervalIndicator p (volume : Measure ℝ) = 1 := by
  have hvol : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) = 1 := by rw [Real.volume_Icc]; norm_num
  rw [unitIntervalIndicator_def,
    eLpNorm_indicator_const' measurableSet_Icc.nullMeasurableSet (by simp [hvol]) hp0, hvol]; simp

/-- Constructive interference of `N` identical unit-interval packets on `(ℝ, volume)` (`p ≠ 0`). -/
theorem eLpNorm_sum_range_unitIntervalIndicator (N : ℕ) {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    eLpNorm (∑ _k ∈ range N, unitIntervalIndicator) p (volume : Measure ℝ) = (N : ℝ≥0∞) := by
  rw [show (∑ _k ∈ range N, unitIntervalIndicator) = (N : ℝ) • unitIntervalIndicator by
    ext x; simp [Finset.sum_apply], eLpNorm_const_smul, eLpNorm_unitIntervalIndicator hp0,
    mul_one, Real.eNorm_natCast]

/-- Mixed `ℓ^q(range N; L^p(volume))` norm of `N` unit-interval packets (`0 < q < ∞`, `p ≠ 0`). -/
theorem finsetLpMixedNorm_range_unitIntervalIndicator (N : ℕ) {q p : ℝ≥0∞}
    (hq0 : q ≠ 0) (hq_top : q ≠ ∞) (hp0 : p ≠ 0) :
    finsetLpMixedNorm (range N) q p (fun _ ↦ unitIntervalIndicator) (volume : Measure ℝ) =
      (N : ℝ≥0∞) ^ (1 / q.toReal) := by
  rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hq_top]
  simp [eLpNorm_unitIntervalIndicator hp0]

/-- Sharpness of the Hölder ceiling on `(ℝ, volume)` for unconstrained `L^p` packets (`1 ≤ N`). -/
theorem decouplingConst_range_memLp_eq {N : ℕ} (hN : 1 ≤ N) {q p : ℝ≥0∞}
    (hp : 1 ≤ p) (hq1 : 1 ≤ q) (hq_top : q ≠ ∞) :
    decouplingConst (range N) (fun _ ↦ {g : ℝ → ℝ | MemLp g p volume}) q p volume =
      (N : ℝ≥0∞) ^ (1 - 1 / q.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  refine le_antisymm ?_ ?_
  · simpa [card_range] using decouplingConst_le_card_rpow (range N)
      (fun _ ↦ {g : ℝ → ℝ | MemLp g p volume}) hp hq1 hq_top volume
  have hD := hasLpDecoupling_decouplingConst (range N)
    (fun _ ↦ {g : ℝ → ℝ | MemLp g p volume}) hq0 p volume (fun _ ↦ unitIntervalIndicator)
    (fun _ _ ↦ memLp_unitIntervalIndicator p) (fun _ _ ↦ memLp_unitIntervalIndicator p)
  rw [eLpNorm_sum_range_unitIntervalIndicator N hp0,
    finsetLpMixedNorm_range_unitIntervalIndicator N hq0 hq_top hp0] at hD
  have hN_pos : (0 : ℝ≥0∞) < (N : ℝ≥0∞) := Nat.cast_pos.2 hN
  have hN_top : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
  have hpow0 : (N : ℝ≥0∞) ^ (1 / q.toReal) ≠ 0 := (ENNReal.rpow_pos hN_pos hN_top).ne'
  have hpow_top : (N : ℝ≥0∞) ^ (1 / q.toReal) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hN_top).ne
  have hprod : (N : ℝ≥0∞) ^ (1 - 1 / q.toReal) * (N : ℝ≥0∞) ^ (1 / q.toReal) ≤
      decouplingConst (range N) (fun _ ↦ {g : ℝ → ℝ | MemLp g p volume}) q p volume *
        (N : ℝ≥0∞) ^ (1 / q.toReal) := by
    rwa [← ENNReal.rpow_add _ _ hN_pos.ne' hN_top, sub_add_cancel, ENNReal.rpow_one]
  have hinv := mul_le_mul_left hprod ((N : ℝ≥0∞) ^ (1 / q.toReal))⁻¹
  rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hpow0 hpow_top, mul_one, mul_one] at hinv

/-- Strict inequality `1 < decouplingConst` over `range N` on `(ℝ, volume)` (`2 ≤ N`, `1 < q`). -/
theorem one_lt_decouplingConst_range_memLp {N : ℕ} (hN : 2 ≤ N) {q p : ℝ≥0∞}
    (hp : 1 ≤ p) (hq1 : 1 < q) (hq_top : q ≠ ∞) :
    1 < decouplingConst (range N) (fun _ ↦ {g : ℝ → ℝ | MemLp g p volume}) q p volume := by
  rw [decouplingConst_range_memLp_eq (by omega) hp hq1.le hq_top]
  have hqr1 : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).2 hq1
  exact ENNReal.one_lt_rpow (by exact_mod_cast (Nat.one_lt_two.trans_le hN))
    (sub_pos.2 ((div_lt_one (zero_lt_one.trans hqr1)).2 hqr1))

/-- Failure of `(ℓ^q, L^p)` decoupling on `(ℝ, volume)` for `D < N^{1 - 1/q}` (`1 ≤ N`). -/
theorem not_hasLpDecoupling_range_memLp_lt {N : ℕ} (hN : 1 ≤ N) {q p D : ℝ≥0∞}
    (hp : 1 ≤ p) (hq1 : 1 ≤ q) (hq_top : q ≠ ∞)
    (hD : D < (N : ℝ≥0∞) ^ (1 - 1 / q.toReal)) :
    ¬ HasLpDecoupling (range N) (fun _ ↦ {g : ℝ → ℝ | MemLp g p volume}) q p D volume :=
  fun hdec ↦ hD.not_ge ((decouplingConst_range_memLp_eq hN hp hq1 hq_top).symm.trans_le
    (sInf_le hdec))

/-- Failure of `(ℓ^q, L^p)` decoupling at `D = 1` over `range N` (`2 ≤ N`, `1 < q < ∞`). -/
theorem not_hasLpDecoupling_range_memLp_one {N : ℕ} (hN : 2 ≤ N) {q p : ℝ≥0∞}
    (hp : 1 ≤ p) (hq1 : 1 < q) (hq_top : q ≠ ∞) :
    ¬ HasLpDecoupling (range N) (fun _ ↦ {g : ℝ → ℝ | MemLp g p volume}) q p 1 volume :=
  fun hdec ↦ (one_lt_decouplingConst_range_memLp hN hp hq1 hq_top).not_ge (sInf_le hdec)

/-- Disjoint-interval `(ℓ^p, L^p)` decoupling witness on `(ℝ, volume)` (`0 < p < ∞`). -/
theorem hasLpDecoupling_range_support_subset_Ico_self (N : ℕ) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    HasLpDecoupling (range N)
      (fun k : ℕ ↦ {g : ℝ → ℝ | Function.support g ⊆ Set.Ico (k : ℝ) ((k : ℝ) + 1)})
      p p 1 volume := by
  intro f hf hsupp
  rw [one_mul, eLpNorm_sum_eq_finsetLpMixedNorm_of_ae_disjoint hp0 hp_top
    (fun k hk ↦ (hf k hk).aestronglyMeasurable)]
  intro i hi j hj hij; refine Eventually.of_forall fun x ↦ ?_
  by_contra! hboth
  have hxi : x ∈ Set.Ico (i : ℝ) ((i : ℝ) + 1) := hsupp i hi hboth.1
  have hxj : x ∈ Set.Ico (j : ℝ) ((j : ℝ) + 1) := hsupp j hj hboth.2
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · linarith [hxi.2, hxj.1, (show (i : ℝ) + 1 ≤ (j : ℝ) by exact_mod_cast Nat.succ_le_of_lt hlt)]
  · exact hij rfl
  · linarith [hxj.2, hxi.1, (show (j : ℝ) + 1 ≤ (i : ℝ) by exact_mod_cast Nat.succ_le_of_lt hgt)]

/-- Disjoint-interval `(ℓ^2, L^p)` decoupling witness on `(ℝ, volume)` (`2 ≤ p < ∞`). -/
theorem hasLpDecoupling_range_support_subset_Ico_two (N : ℕ) {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hp_top : p ≠ ∞) :
    HasLpDecoupling (range N)
      (fun k : ℕ ↦ {g : ℝ → ℝ | Function.support g ⊆ Set.Ico (k : ℝ) ((k : ℝ) + 1)})
      2 p 1 volume :=
  (hasLpDecoupling_range_support_subset_Ico_self N (zero_lt_two.trans_le hp2).ne'
    hp_top).of_exponent_le zero_lt_two hp2

/-- Non-vacuity witness on `(ℝ, volume)` for `HasLpDecoupling` at `D = 1` (`2 ≤ p < ∞`). -/
theorem exists_hasLpDecoupling {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp_top : p ≠ ∞) :
    ∃ (s : Finset ℕ) (W : ℕ → Set (ℝ → ℝ)), 2 ≤ #s ∧
      (∀ k ∈ s, ∃ g ∈ W k, MemLp g p volume ∧ eLpNorm g p volume ≠ 0) ∧
      HasLpDecoupling s W 2 p 1 volume := by
  refine ⟨range 2, fun k ↦ {g : ℝ → ℝ | Function.support g ⊆ Set.Ico (k : ℝ) ((k : ℝ) + 1)},
    by simp, fun k _ ↦ ?_, hasLpDecoupling_range_support_subset_Ico_two 2 hp2 hp_top⟩
  have hvol : (volume : Measure ℝ) (Set.Ico (k : ℝ) ((k : ℝ) + 1)) = 1 := by
    rw [Real.volume_Ico]; norm_num
  refine ⟨(Set.Ico (k : ℝ) ((k : ℝ) + 1)).indicator fun _ ↦ (1 : ℝ), Set.support_indicator_subset,
    memLp_indicator_const p measurableSet_Ico.nullMeasurableSet (1 : ℝ) (Or.inr (by simp [hvol])),
    ?_⟩
  rw [eLpNorm_indicator_const' measurableSet_Ico.nullMeasurableSet (by simp [hvol])
    (zero_lt_two.trans_le hp2).ne', hvol]; simp

/-- Non-tautology witness on `(ℝ, volume)` failing `HasLpDecoupling` at `D = 1` (`1 < q < ∞`). -/
theorem exists_not_hasLpDecoupling {q p : ℝ≥0∞} (hp : 1 ≤ p) (hq1 : 1 < q) (hq_top : q ≠ ∞) :
    ∃ (s : Finset ℕ) (V : ℕ → Set (ℝ → ℝ)), 2 ≤ #s ∧ ¬ HasLpDecoupling s V q p 1 volume :=
  ⟨range 2, fun _ ↦ {g : ℝ → ℝ | MemLp g p volume}, by simp,
    not_hasLpDecoupling_range_memLp_one le_rfl hp hq1 hq_top⟩

end FlatSharpness

end MeasureTheory
