module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Quasi-Invariant Measures Under Measurable Self-Maps and Quantitative $L^\infty$ Density Bounds

Reusable API for mutually absolutely continuous measures (`MutuallyAbsolutelyContinuous`),
quasi-invariant measures under measurable self-maps (`IsQuasiInvariantUnder`), quantitative
two-sided Radon--Nikodym density bounds, $L^\infty$ (`MemLp ... ∞`) membership for both
$[0, \infty]$- and real-valued densities, weighted measure-sum domination, and separating
witnesses on `Bool`. Unlike group-action quasi-invariance
(`PaperLib.MeasureTheory.Group.QuasiInvariant`), a general measurable self-map can be
quasi-measure-preserving ($f_* \mu \ll \mu$) without satisfying $\mu \ll f_* \mu$.

## Main declarations

- **Mutual absolute continuity**: `MutuallyAbsolutelyContinuous`,
  `mutuallyAbsolutelyContinuous_def`, `mutuallyAbsolutelyContinuous_iff`, `.refl`, `.rfl`,
  `.symm`, `.trans`, `.of_eq`, `.absolutelyContinuous_left`, `.absolutelyContinuous_right`,
  `.measure_eq_zero_iff`, `.ae_eq`, `.ae_iff`, `.ae_eq_iff`, `.map`, `.of_le_smul_and_le_smul`,
  `.of_smul_le_and_le_smul`, `equivalence_mutuallyAbsolutelyContinuous`,
  `ae_iff_of_mutuallyAbsolutelyContinuous`, `mutuallyAbsolutelyContinuous_zero_iff`,
  `mutuallyAbsolutelyContinuous_smul_self`.
- **Quasi-invariant self-maps**: `IsQuasiInvariantUnder`, `isQuasiInvariantUnder_def`,
  `isQuasiInvariantUnder_iff`, `.measurable`, `.mutuallyAbsolutelyContinuous`,
  `.absolutelyContinuous_map`, `.map_absolutelyContinuous`, `.quasiMeasurePreserving`,
  `.preimage_eq_zero_iff`, `.id`, `.comp`, `.iterate`, `.of_mutuallyAbsolutelyContinuous`,
  `.congr_ae`, `MeasurePreserving.isQuasiInvariantUnder`,
  `isQuasiInvariantUnder_of_smul_le_map_and_map_le_smul`.
- **Quantitative Radon--Nikodym, $L^\infty$, and sum domination**: `le_inv_smul_of_smul_le`,
  `smul_le_iff_le_inv_smul`, `inv_smul_le_of_le_smul`, `sigmaFinite_of_le_smul`,
  `rnDeriv_le_of_le_smul`, `rnDeriv_le_iff_le_smul`, `rnDeriv_toReal_le_of_le_smul`,
  `le_rnDeriv_of_smul_le`, `le_rnDeriv_iff_smul_le`,
  `rnDeriv_pos_ae_of_mutuallyAbsolutelyContinuous`,
  `rnDeriv_pos_and_ne_top_ae_of_mutuallyAbsolutelyContinuous`,
  `rnDeriv_toReal_pos_ae_of_mutuallyAbsolutelyContinuous`,
  `eLpNormEssSup_rnDeriv_le_of_le_smul`, `eLpNorm_rnDeriv_top_le_of_le_smul`,
  `eLpNormEssSup_toReal_rnDeriv_le_of_le_smul`, `memLp_rnDeriv_top_of_ae_le`,
  `memLp_rnDeriv_top_of_le_smul`, `memLp_toReal_rnDeriv_top_of_ae_le`,
  `memLp_toReal_rnDeriv_top_of_le_smul`, `memLp_toReal_rnDeriv_top_of_le_ofReal_smul`,
  `rnDeriv_self_map_le_of_smul_le_map`,
  `isQuasiInvariantUnder_and_rnDeriv_bounds_of_smul_le_map_and_map_le_smul`,
  `smul_le_map_and_map_le_smul_iff`, `sum_smul_le_tsum_mul_smul`, `le_smul_of_tsum_le`.
- **Witnesses on `Bool`**: `boolWeightedMeasure`, `boolWeightedMeasure_def`,
  `isProbabilityMeasure_boolWeightedMeasure`, `isQuasiInvariantUnder_boolWeightedMeasure_not`,
  `not_measurePreserving_boolWeightedMeasure_not`, `rnDeriv_map_not_boolWeightedMeasure_false`,
  `rnDeriv_map_not_boolWeightedMeasure_true`, `memLp_rnDeriv_map_not_boolWeightedMeasure_top`,
  `memLp_toReal_rnDeriv_map_not_boolWeightedMeasure_top`,
  `exists_isQuasiInvariantUnder_and_not_measurePreserving`, `boolUniformMeasure`,
  `boolUniformMeasure_def`, `isProbabilityMeasure_boolUniformMeasure`,
  `quasiMeasurePreserving_boolUniformMeasure_const_false`,
  `not_isQuasiInvariantUnder_boolUniformMeasure_const_false`,
  `exists_quasiMeasurePreserving_and_not_isQuasiInvariantUnder`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Part 1: Mutual absolute continuity -/

section MutuallyAbsolutelyContinuous

variable {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ ν ρ : Measure α}

/-- Two measures `μ` and `ν` on the same measurable space are *mutually absolutely continuous*
(equivalent) if `μ ≪ ν` and `ν ≪ μ`. -/
def MutuallyAbsolutelyContinuous (μ ν : Measure α) : Prop := μ ≪ ν ∧ ν ≪ μ

theorem mutuallyAbsolutelyContinuous_def (μ ν : Measure α) :
    MutuallyAbsolutelyContinuous μ ν ↔ μ ≪ ν ∧ ν ≪ μ := Iff.rfl

@[simp, grind =]
theorem mutuallyAbsolutelyContinuous_iff (μ ν : Measure α) :
    MutuallyAbsolutelyContinuous μ ν ↔ μ ≪ ν ∧ ν ≪ μ := Iff.rfl

namespace MutuallyAbsolutelyContinuous

theorem absolutelyContinuous_left (h : MutuallyAbsolutelyContinuous μ ν) : μ ≪ ν := h.1

theorem absolutelyContinuous_right (h : MutuallyAbsolutelyContinuous μ ν) : ν ≪ μ := h.2

@[refl] protected theorem refl (μ : Measure α) : MutuallyAbsolutelyContinuous μ μ :=
  ⟨.refl μ, .refl μ⟩

protected theorem rfl : MutuallyAbsolutelyContinuous μ μ := .refl μ

@[symm] protected theorem symm (h : MutuallyAbsolutelyContinuous μ ν) :
    MutuallyAbsolutelyContinuous ν μ := ⟨h.2, h.1⟩

@[trans] protected theorem trans (h₁ : MutuallyAbsolutelyContinuous μ ν)
    (h₂ : MutuallyAbsolutelyContinuous ν ρ) : MutuallyAbsolutelyContinuous μ ρ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

theorem of_eq (h : μ = ν) : MutuallyAbsolutelyContinuous μ ν := h ▸ .rfl

theorem measure_eq_zero_iff (h : MutuallyAbsolutelyContinuous μ ν) (s : Set α) :
    μ s = 0 ↔ ν s = 0 := ⟨fun hs ↦ h.2 hs, fun hs ↦ h.1 hs⟩

theorem ae_eq (h : MutuallyAbsolutelyContinuous μ ν) : ae μ = ae ν :=
  le_antisymm h.1.ae_le h.2.ae_le

theorem ae_iff (h : MutuallyAbsolutelyContinuous μ ν) {p : α → Prop} :
    (∀ᵐ x ∂μ, p x) ↔ (∀ᵐ x ∂ν, p x) := by rw [h.ae_eq]

theorem ae_eq_iff (h : MutuallyAbsolutelyContinuous μ ν) {f g : α → δ} :
    f =ᵐ[μ] g ↔ f =ᵐ[ν] g := by rw [Filter.EventuallyEq, Filter.EventuallyEq, h.ae_eq]

/-- Pushforward by a measurable map preserves mutual absolute continuity. -/
protected theorem map (h : MutuallyAbsolutelyContinuous μ ν) {f : α → β} (hf : Measurable f) :
    MutuallyAbsolutelyContinuous (μ.map f) (ν.map f) := ⟨h.1.map hf, h.2.map hf⟩

/-- Two measures dominating each other up to `ℝ≥0∞` scalar multiples are equivalent. -/
theorem of_le_smul_and_le_smul {C₁ C₂ : ℝ≥0∞} (h₁ : μ ≤ C₁ • ν) (h₂ : ν ≤ C₂ • μ) :
    MutuallyAbsolutelyContinuous μ ν :=
  ⟨Measure.absolutelyContinuous_of_le_smul h₁, Measure.absolutelyContinuous_of_le_smul h₂⟩

/-- If `c • μ ≤ ν` (`c ≠ 0`) and `ν ≤ C • μ`, then `μ` and `ν` are equivalent
(neither `c ≠ ∞` nor `C ≠ ∞` is required). -/
theorem of_smul_le_and_le_smul {c C : ℝ≥0∞} (hc : c ≠ 0) (hlow : c • μ ≤ ν)
    (hhigh : ν ≤ C • μ) : MutuallyAbsolutelyContinuous μ ν :=
  ⟨(Measure.absolutelyContinuous_smul hc).trans (Measure.absolutelyContinuous_of_le hlow),
    Measure.absolutelyContinuous_of_le_smul hhigh⟩

end MutuallyAbsolutelyContinuous

/-- Equivalence-relation witness for `MutuallyAbsolutelyContinuous`. -/
theorem equivalence_mutuallyAbsolutelyContinuous :
    Equivalence (@MutuallyAbsolutelyContinuous α _) :=
  ⟨MutuallyAbsolutelyContinuous.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Almost-everywhere properties agree for mutually absolutely continuous measures. -/
theorem ae_iff_of_mutuallyAbsolutelyContinuous (h : MutuallyAbsolutelyContinuous μ ν)
    {p : α → Prop} : (∀ᵐ x ∂μ, p x) ↔ (∀ᵐ x ∂ν, p x) := h.ae_iff

/-- A measure is mutually absolutely continuous with `0` iff it equals `0`. -/
theorem mutuallyAbsolutelyContinuous_zero_iff :
    MutuallyAbsolutelyContinuous μ 0 ↔ μ = 0 := by simp [mutuallyAbsolutelyContinuous_iff]

/-- Scaling by a nonzero `ℝ≥0∞` constant yields a mutually absolutely continuous measure. -/
theorem mutuallyAbsolutelyContinuous_smul_self {c : ℝ≥0∞} (hc : c ≠ 0) :
    MutuallyAbsolutelyContinuous (c • μ) μ :=
  ⟨Measure.smul_absolutelyContinuous, Measure.absolutelyContinuous_smul hc⟩

end MutuallyAbsolutelyContinuous

/-! ### Part 2: Quasi-invariant measurable self-maps -/

section IsQuasiInvariantUnder

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {f g : α → α}

/-- A measure `μ` on `α` is *quasi-invariant under a measurable self-map* `f : α → α` if `f` is
measurable and `μ` is mutually absolutely continuous with its pushforward `μ.map f`. -/
def IsQuasiInvariantUnder (μ : Measure α) (f : α → α) : Prop :=
  Measurable f ∧ MutuallyAbsolutelyContinuous μ (μ.map f)

theorem isQuasiInvariantUnder_def (μ : Measure α) (f : α → α) :
    IsQuasiInvariantUnder μ f ↔ Measurable f ∧ MutuallyAbsolutelyContinuous μ (μ.map f) := Iff.rfl

@[simp, grind =]
theorem isQuasiInvariantUnder_iff (μ : Measure α) (f : α → α) :
    IsQuasiInvariantUnder μ f ↔ Measurable f ∧ μ ≪ μ.map f ∧ μ.map f ≪ μ := Iff.rfl

namespace IsQuasiInvariantUnder

protected theorem measurable (h : IsQuasiInvariantUnder μ f) : Measurable f := h.1

protected theorem mutuallyAbsolutelyContinuous (h : IsQuasiInvariantUnder μ f) :
    MutuallyAbsolutelyContinuous μ (μ.map f) := h.2

protected theorem absolutelyContinuous_map (h : IsQuasiInvariantUnder μ f) : μ ≪ μ.map f := h.2.1

protected theorem map_absolutelyContinuous (h : IsQuasiInvariantUnder μ f) : μ.map f ≪ μ := h.2.2

protected theorem quasiMeasurePreserving (h : IsQuasiInvariantUnder μ f) :
    QuasiMeasurePreserving f μ μ := ⟨h.measurable.aemeasurable, h.map_absolutelyContinuous⟩

/-- A measurable set has `μ`-measure zero iff its preimage under `f` has `μ`-measure zero. -/
protected theorem preimage_eq_zero_iff (h : IsQuasiInvariantUnder μ f) {s : Set α}
    (hs : MeasurableSet s) : μ (f ⁻¹' s) = 0 ↔ μ s = 0 := by
  rw [← Measure.map_apply h.measurable hs]
  exact (h.mutuallyAbsolutelyContinuous.measure_eq_zero_iff s).symm

/-- Every measure is quasi-invariant under the identity map. -/
protected theorem id (μ : Measure α) : IsQuasiInvariantUnder μ id :=
  ⟨measurable_id, by rw [Measure.map_id]⟩

/-- Quasi-invariance is closed under composition of measurable self-maps. -/
protected theorem comp (hg : IsQuasiInvariantUnder μ g) (hf : IsQuasiInvariantUnder μ f) :
    IsQuasiInvariantUnder μ (g ∘ f) := by
  refine ⟨hg.measurable.comp hf.measurable, ?_⟩
  rw [← Measure.map_map hg.measurable hf.measurable]
  exact hg.mutuallyAbsolutelyContinuous.trans (hf.mutuallyAbsolutelyContinuous.map hg.measurable)

/-- Quasi-invariance is closed under iteration. -/
protected theorem iterate (hf : IsQuasiInvariantUnder μ f) :
    ∀ n : ℕ, IsQuasiInvariantUnder μ f^[n]
  | 0 => .id μ
  | n + 1 => by rw [Function.iterate_succ']; exact hf.comp (hf.iterate n)

/-- Quasi-invariance transfers across mutually absolutely continuous measures. -/
protected theorem of_mutuallyAbsolutelyContinuous (h : IsQuasiInvariantUnder μ f)
    (hμν : MutuallyAbsolutelyContinuous μ ν) : IsQuasiInvariantUnder ν f :=
  ⟨h.measurable, hμν.symm.trans (h.mutuallyAbsolutelyContinuous.trans (hμν.map h.measurable))⟩

/-- Quasi-invariance transfers across `μ`-almost-everywhere equal measurable maps. -/
protected theorem congr_ae (h : IsQuasiInvariantUnder μ f) (hg : Measurable g)
    (hfg : f =ᵐ[μ] g) : IsQuasiInvariantUnder μ g :=
  ⟨hg, by rw [← Measure.map_congr hfg]; exact h.mutuallyAbsolutelyContinuous⟩

end IsQuasiInvariantUnder

/-- Every measure-preserving self-map is quasi-invariant. -/
theorem MeasurePreserving.isQuasiInvariantUnder (hf : MeasurePreserving f μ μ) :
    IsQuasiInvariantUnder μ f := ⟨hf.measurable, by rw [hf.map_eq]⟩

/-- If `f` is measurable, `c • μ ≤ μ.map f` (`c ≠ 0`), and `μ.map f ≤ C • μ`, then `μ` is
quasi-invariant under `f` (without requiring `c ≠ ∞` or `C ≠ ∞`). -/
theorem isQuasiInvariantUnder_of_smul_le_map_and_map_le_smul {c C : ℝ≥0∞}
    (hf : Measurable f) (hc : c ≠ 0) (hlow : c • μ ≤ μ.map f) (hhigh : μ.map f ≤ C • μ) :
    IsQuasiInvariantUnder μ f :=
  ⟨hf, (Measure.absolutelyContinuous_smul hc).trans (Measure.absolutelyContinuous_of_le hlow),
    (QuasiMeasurePreserving.of_map_le_smul hf.aemeasurable hhigh).absolutelyContinuous⟩

end IsQuasiInvariantUnder

/-! ### Part 3: Quantitative Radon--Nikodym domination and $L^\infty$ bounds -/

section RadonNikodymBounds

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- Inverting a nonzero finite `ℝ≥0∞` scalar lower bound `c • μ ≤ ν` yields `μ ≤ c⁻¹ • ν`. -/
theorem le_inv_smul_of_smul_le {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) (h : c • μ ≤ ν) :
    μ ≤ c⁻¹ • ν := Measure.le_iff.2 fun s _ ↦
  calc μ s = (c⁻¹ * c) * μ s := by rw [ENNReal.inv_mul_cancel hc0 hct, one_mul]
    _ = c⁻¹ * (c * μ s) := mul_assoc _ _ _
    _ ≤ c⁻¹ * ν s := mul_le_mul_right (h s) c⁻¹

/-- Equivalence between `c • μ ≤ ν` and `μ ≤ c⁻¹ • ν` for nonzero finite `c : ℝ≥0∞`. -/
theorem smul_le_iff_le_inv_smul {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) :
    c • μ ≤ ν ↔ μ ≤ c⁻¹ • ν :=
  ⟨le_inv_smul_of_smul_le hc0 hct, fun h ↦ Measure.le_iff.2 fun s _ ↦
    calc (c • μ) s = c * μ s := rfl
      _ ≤ c * (c⁻¹ * ν s) := mul_le_mul_right (h s) c
      _ = (c * c⁻¹) * ν s := (mul_assoc _ _ _).symm
      _ = ν s := by rw [ENNReal.mul_inv_cancel hc0 hct, one_mul]⟩

/-- Inverting a nonzero finite scalar upper bound `μ ≤ C • ν` yields `C⁻¹ • μ ≤ ν`. -/
theorem inv_smul_le_of_le_smul {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCt : C ≠ ∞) (h : μ ≤ C • ν) :
    C⁻¹ • μ ≤ ν :=
  (smul_le_iff_le_inv_smul (ENNReal.inv_ne_zero.2 hCt) (ENNReal.inv_ne_top.2 hC0)).2
    (by rwa [inv_inv])

/-- Any measure dominated by a finite scalar multiple of a `σ`-finite measure is `σ`-finite. -/
theorem sigmaFinite_of_le_smul [SigmaFinite ν] {C : ℝ≥0∞} (hC : C ≠ ∞) (h : μ ≤ C • ν) :
    SigmaFinite μ := by
  have : SigmaFinite (C • ν) :=
    ⟨⟨{ set := spanningSets ν, set_mem := fun _ ↦ Set.mem_univ _,
        finite := fun i ↦ ENNReal.mul_lt_top hC.lt_top (measure_spanningSets_lt_top ν i),
        spanning := iUnion_spanningSets ν }⟩⟩
  exact Measure.sigmaFinite_of_le (C • ν) h

/-- Upper Radon--Nikodym bound: if `ν` is `σ`-finite and `μ ≤ C • ν`, then `μ.rnDeriv ν x ≤ C`
`ν`-a.e. Neither `HaveLebesgueDecomposition μ ν` nor `C ≠ ∞` is required. -/
theorem rnDeriv_le_of_le_smul [SigmaFinite ν] {C : ℝ≥0∞} (h : μ ≤ C • ν) :
    ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ C :=
  ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν) fun s _ _ ↦
    calc ∫⁻ x in s, μ.rnDeriv ν x ∂ν ≤ μ s := Measure.setLIntegral_rnDeriv_le s
      _ ≤ (C • ν) s := h s
      _ = ∫⁻ _ in s, C ∂ν := by simp

/-- Characterization of `μ ≤ C • ν` via `μ.rnDeriv ν` under `HaveLebesgueDecomposition`, `μ ≪ ν`. -/
theorem rnDeriv_le_iff_le_smul [μ.HaveLebesgueDecomposition ν] [SigmaFinite ν] (hμν : μ ≪ ν)
    {C : ℝ≥0∞} : (∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ C) ↔ μ ≤ C • ν :=
  ⟨fun hae ↦ Measure.le_iff.2 fun s hs ↦
    calc μ s = ∫⁻ x in s, μ.rnDeriv ν x ∂ν := (Measure.setLIntegral_rnDeriv' hμν hs).symm
      _ ≤ ∫⁻ _ in s, C ∂ν := setLIntegral_mono_ae' hs (hae.mono fun _ hx _ ↦ hx)
      _ = (C • ν) s := by simp, rnDeriv_le_of_le_smul⟩

/-- Real-valued upper bound from `μ ≤ ENNReal.ofReal c • ν` (`0 ≤ c` guards negative clamping). -/
theorem rnDeriv_toReal_le_of_le_smul [SigmaFinite ν] {c : ℝ} (hc : 0 ≤ c)
    (h : μ ≤ ENNReal.ofReal c • ν) : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ c := by
  filter_upwards [rnDeriv_le_of_le_smul h] with x hx using ENNReal.toReal_le_of_le_ofReal hc hx

/-- Lower Radon--Nikodym bound: if `μ` has a Lebesgue decomposition w.r.t. `σ`-finite `ν` and
`c • ν ≤ μ`, then `c ≤ μ.rnDeriv ν x` `ν`-a.e. (without requiring `μ ≪ ν`). -/
theorem le_rnDeriv_of_smul_le [μ.HaveLebesgueDecomposition ν] [SigmaFinite ν] {c : ℝ≥0∞}
    (h : c • ν ≤ μ) : ∀ᵐ x ∂ν, c ≤ μ.rnDeriv ν x := by
  obtain ⟨E, hEm, hsingE, hνEc⟩ := Measure.mutuallySingular_singularPart μ ν
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (f := fun _ ↦ c) measurable_const
    fun s hs _ ↦ ?_
  have hν_eq : ν (s ∩ E) = ν s := by
    have := measure_inter_add_sdiff s hEm (μ := ν)
    rwa [measure_mono_null (Set.sdiff_subset_compl s E) hνEc, add_zero] at this
  have hμ_eq : μ (s ∩ E) = ∫⁻ x in s ∩ E, μ.rnDeriv ν x ∂ν := by
    conv_lhs => rw [Measure.haveLebesgueDecomposition_add μ ν]
    change (μ.singularPart ν) (s ∩ E) + ν.withDensity (μ.rnDeriv ν) (s ∩ E) = _
    rw [measure_mono_null inter_subset_right hsingE, zero_add, withDensity_apply _ (hs.inter hEm)]
  calc ∫⁻ _ in s, c ∂ν = c * ν s := by simp
    _ = (c • ν) (s ∩ E) := by rw [← hν_eq]; rfl
    _ ≤ μ (s ∩ E) := h (s ∩ E)
    _ = ∫⁻ x in s ∩ E, μ.rnDeriv ν x ∂ν := hμ_eq
    _ ≤ ∫⁻ x in s, μ.rnDeriv ν x ∂ν := lintegral_mono_set inter_subset_left

/-- Characterization of `c • ν ≤ μ` via `μ.rnDeriv ν` without assuming `μ ≪ ν`. -/
theorem le_rnDeriv_iff_smul_le [μ.HaveLebesgueDecomposition ν] [SigmaFinite ν] {c : ℝ≥0∞} :
    (∀ᵐ x ∂ν, c ≤ μ.rnDeriv ν x) ↔ c • ν ≤ μ :=
  ⟨fun hae ↦ Measure.le_iff.2 fun s hs ↦
    calc (c • ν) s = ∫⁻ _ in s, c ∂ν := by simp
      _ ≤ ∫⁻ x in s, μ.rnDeriv ν x ∂ν := setLIntegral_mono_ae' hs (hae.mono fun _ hx _ ↦ hx)
      _ ≤ μ s := Measure.setLIntegral_rnDeriv_le s, le_rnDeriv_of_smul_le⟩

/-- Under mutual absolute continuity and a Lebesgue decomposition, `μ.rnDeriv ν > 0` `ν`-a.e. -/
theorem rnDeriv_pos_ae_of_mutuallyAbsolutelyContinuous [μ.HaveLebesgueDecomposition ν]
    (h : MutuallyAbsolutelyContinuous μ ν) : ∀ᵐ x ∂ν, 0 < μ.rnDeriv ν x :=
  h.2.ae_le (Measure.rnDeriv_pos h.1)

/-- Under mutual absolute continuity with `σ`-finite `μ`, `0 < μ.rnDeriv ν x ≠ ∞` `ν`-a.e. -/
theorem rnDeriv_pos_and_ne_top_ae_of_mutuallyAbsolutelyContinuous [SigmaFinite μ]
    [μ.HaveLebesgueDecomposition ν] (h : MutuallyAbsolutelyContinuous μ ν) :
    ∀ᵐ x ∂ν, 0 < μ.rnDeriv ν x ∧ μ.rnDeriv ν x ≠ ∞ :=
  (rnDeriv_pos_ae_of_mutuallyAbsolutelyContinuous h).and (Measure.rnDeriv_ne_top μ ν)

/-- Under mutual absolute continuity with `σ`-finite `μ`, `(μ.rnDeriv ν ·).toReal > 0` `ν`-a.e. -/
theorem rnDeriv_toReal_pos_ae_of_mutuallyAbsolutelyContinuous [SigmaFinite μ]
    [μ.HaveLebesgueDecomposition ν] (h : MutuallyAbsolutelyContinuous μ ν) :
    ∀ᵐ x ∂ν, 0 < (μ.rnDeriv ν x).toReal :=
  (rnDeriv_pos_and_ne_top_ae_of_mutuallyAbsolutelyContinuous h).mono fun _ hx ↦
    ENNReal.toReal_pos hx.1.ne' hx.2

/-- Essential-supremum bound `eLpNormEssSup (μ.rnDeriv ν) ν ≤ C` from `μ ≤ C • ν`. -/
theorem eLpNormEssSup_rnDeriv_le_of_le_smul [SigmaFinite ν] {C : ℝ≥0∞} (h : μ ≤ C • ν) :
    eLpNormEssSup (μ.rnDeriv ν) ν ≤ C :=
  eLpNormEssSup_le_of_ae_eNorm_bound (rnDeriv_le_of_le_smul h)

/-- $L^\infty$-seminorm bound `eLpNorm (μ.rnDeriv ν) ∞ ν ≤ C` from `μ ≤ C • ν`. -/
theorem eLpNorm_rnDeriv_top_le_of_le_smul [SigmaFinite ν] {C : ℝ≥0∞} (h : μ ≤ C • ν) :
    eLpNorm (μ.rnDeriv ν) ∞ ν ≤ C := by
  rw [eLpNorm_exponent_top (μ.measurable_rnDeriv ν).aestronglyMeasurable]
  exact eLpNormEssSup_rnDeriv_le_of_le_smul h

/-- Essential-supremum bound for `(μ.rnDeriv ν ·).toReal` from `μ ≤ C • ν`. -/
theorem eLpNormEssSup_toReal_rnDeriv_le_of_le_smul [SigmaFinite ν] {C : ℝ≥0∞} (h : μ ≤ C • ν) :
    eLpNormEssSup (fun x ↦ (μ.rnDeriv ν x).toReal) ν ≤ C :=
  eLpNormEssSup_le_of_ae_eNorm_bound <| (rnDeriv_le_of_le_smul h).mono fun _ hx ↦ by
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le.trans hx

/-- $L^\infty(\nu)$ membership of `[0, ∞]`-valued `μ.rnDeriv ν` from an a.e. finite bound. -/
theorem memLp_rnDeriv_top_of_ae_le {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hae : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ C) : MemLp (μ.rnDeriv ν) ∞ ν := by
  rw [memLp_exponent_top (μ.measurable_rnDeriv ν).aestronglyMeasurable]
  exact (eLpNormEssSup_le_of_ae_eNorm_bound hae).trans_lt hC.lt_top

/-- $L^\infty(\nu)$ membership of `[0, ∞]`-valued `μ.rnDeriv ν` from `μ ≤ C • ν` (`C ≠ ∞`). -/
theorem memLp_rnDeriv_top_of_le_smul [SigmaFinite ν] {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : μ ≤ C • ν) : MemLp (μ.rnDeriv ν) ∞ ν :=
  memLp_rnDeriv_top_of_ae_le hC (rnDeriv_le_of_le_smul h)

/-- $L^\infty(\nu)$ membership of real-valued `(μ.rnDeriv ν ·).toReal` from an a.e. bound. -/
theorem memLp_toReal_rnDeriv_top_of_ae_le {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hae : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ C) : MemLp (fun x ↦ (μ.rnDeriv ν x).toReal) ∞ ν :=
  memLp_top_of_bound (μ.measurable_rnDeriv ν).ennreal_toReal.aestronglyMeasurable C.toReal <|
    hae.mono fun _ hx ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.toReal_mono hC hx

/-- $L^\infty(\nu)$ membership of real-valued `(μ.rnDeriv ν ·).toReal` from `μ ≤ C • ν`. -/
theorem memLp_toReal_rnDeriv_top_of_le_smul [SigmaFinite ν] {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : μ ≤ C • ν) : MemLp (fun x ↦ (μ.rnDeriv ν x).toReal) ∞ ν :=
  memLp_toReal_rnDeriv_top_of_ae_le hC (rnDeriv_le_of_le_smul h)

/-- $L^\infty(\nu)$ membership of `(μ.rnDeriv ν ·).toReal` from `μ ≤ ENNReal.ofReal c • ν`. -/
theorem memLp_toReal_rnDeriv_top_of_le_ofReal_smul [SigmaFinite ν] {c : ℝ}
    (h : μ ≤ ENNReal.ofReal c • ν) : MemLp (fun x ↦ (μ.rnDeriv ν x).toReal) ∞ ν :=
  memLp_toReal_rnDeriv_top_of_le_smul ENNReal.ofReal_ne_top h

end RadonNikodymBounds

/-! ### Part 4: Two-sided bounded-density theorems and weighted-sum domination -/

section TwoSidedMapBounds

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}

/-- Upper Radon--Nikodym bound for `μ` against `μ.map f` from `c • μ ≤ μ.map f` (`0 < c < ∞`). -/
theorem rnDeriv_self_map_le_of_smul_le_map [SigmaFinite (μ.map f)] {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hct : c ≠ ∞) (h : c • μ ≤ μ.map f) :
    ∀ᵐ x ∂(μ.map f), μ.rnDeriv (μ.map f) x ≤ c⁻¹ :=
  rnDeriv_le_of_le_smul (le_inv_smul_of_smul_le hc0 hct h)

/-- Two-sided bounded-density package for a measurable self-map `f : α → α` on a `σ`-finite
measure space `(α, μ)`: if `c • μ ≤ μ.map f ≤ C • μ` (`0 < c < ∞`, `C < ∞`), then `μ.map f` is
`σ`-finite, `μ` is quasi-invariant under `f`, both Radon--Nikodym derivatives satisfy sharp
two-sided a.e. bounds (`C⁻¹ ≤ dμ/d(f_*μ) ≤ c⁻¹` and `c ≤ d(f_*μ)/dμ ≤ C`), and both `[0, ∞]`-
and real-valued versions belong to $L^\infty$. -/
theorem isQuasiInvariantUnder_and_rnDeriv_bounds_of_smul_le_map_and_map_le_smul
    [SigmaFinite μ] {c C : ℝ≥0∞} (hf : Measurable f)
    (hc0 : c ≠ 0) (hct : c ≠ ∞) (hCt : C ≠ ∞)
    (hlow : c • μ ≤ μ.map f) (hhigh : μ.map f ≤ C • μ) :
    IsQuasiInvariantUnder μ f ∧
    (∀ᵐ x ∂(μ.map f), C⁻¹ ≤ μ.rnDeriv (μ.map f) x ∧ μ.rnDeriv (μ.map f) x ≤ c⁻¹) ∧
    (∀ᵐ x ∂μ, c ≤ (μ.map f).rnDeriv μ x ∧ (μ.map f).rnDeriv μ x ≤ C) ∧
    MemLp (μ.rnDeriv (μ.map f)) ∞ (μ.map f) ∧ MemLp ((μ.map f).rnDeriv μ) ∞ μ ∧
    MemLp (fun x ↦ (μ.rnDeriv (μ.map f) x).toReal) ∞ (μ.map f) ∧
    MemLp (fun x ↦ ((μ.map f).rnDeriv μ x).toReal) ∞ μ := by
  have : SigmaFinite (μ.map f) := sigmaFinite_of_le_smul hCt hhigh
  have hle_inv : μ ≤ c⁻¹ • μ.map f := le_inv_smul_of_smul_le hc0 hct hlow
  have hcinv_top : c⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hc0
  have hlow_inv : ∀ᵐ x ∂(μ.map f), C⁻¹ ≤ μ.rnDeriv (μ.map f) x := by
    by_cases hC0 : C = 0
    · have h0 : μ.map f = 0 := le_antisymm (by simpa [hC0] using hhigh) bot_le; simp [h0]
    · exact le_rnDeriv_of_smul_le (inv_smul_le_of_le_smul hC0 hCt hhigh)
  exact ⟨isQuasiInvariantUnder_of_smul_le_map_and_map_le_smul hf hc0 hlow hhigh,
    hlow_inv.and (rnDeriv_le_of_le_smul hle_inv),
    (le_rnDeriv_of_smul_le hlow).and (rnDeriv_le_of_le_smul hhigh),
    memLp_rnDeriv_top_of_le_smul hcinv_top hle_inv, memLp_rnDeriv_top_of_le_smul hCt hhigh,
    memLp_toReal_rnDeriv_top_of_le_smul hcinv_top hle_inv,
    memLp_toReal_rnDeriv_top_of_le_smul hCt hhigh⟩

/-- Two-sided bounded-density equivalence: when `μ` is `σ`-finite and `μ.map f` admits a Lebesgue
decomposition w.r.t. `μ`, `c • μ ≤ μ.map f ∧ μ.map f ≤ C • μ` (`c ≠ 0`) is equivalent to
quasi-invariance and `c ≤ (μ.map f).rnDeriv μ ≤ C` `μ`-a.e. (`HaveLebesgueDecomposition` guards
against Mathlib's totalized `rnDeriv = 0` default). -/
theorem smul_le_map_and_map_le_smul_iff [SigmaFinite μ] [(μ.map f).HaveLebesgueDecomposition μ]
    {c C : ℝ≥0∞} (hf : Measurable f) (hc0 : c ≠ 0) :
    (c • μ ≤ μ.map f ∧ μ.map f ≤ C • μ) ↔
      IsQuasiInvariantUnder μ f ∧
        ∀ᵐ x ∂μ, c ≤ (μ.map f).rnDeriv μ x ∧ (μ.map f).rnDeriv μ x ≤ C :=
  ⟨fun ⟨hlow, hhigh⟩ ↦ ⟨isQuasiInvariantUnder_of_smul_le_map_and_map_le_smul hf hc0 hlow hhigh,
      (le_rnDeriv_of_smul_le hlow).and (rnDeriv_le_of_le_smul hhigh)⟩,
   fun ⟨hqi, hb⟩ ↦ ⟨(le_rnDeriv_iff_smul_le (μ := μ.map f) (ν := μ)).1 (hb.mono fun _ h ↦ h.1),
      (rnDeriv_le_iff_le_smul hqi.map_absolutelyContinuous).1 (hb.mono fun _ h ↦ h.2)⟩⟩

/-- Weighted measure-sum domination: if `ν i ≤ C i • ρ` whenever `w i ≠ 0`, then
`Measure.sum (fun i ↦ w i • ν i) ≤ (∑' i, w i * C i) • ρ` for arbitrary index types `ι`. -/
theorem sum_smul_le_tsum_mul_smul {ι : Type*} (w C : ι → ℝ≥0∞) (ν : ι → Measure α)
    (ρ : Measure α) (h : ∀ i, w i ≠ 0 → ν i ≤ C i • ρ) :
    Measure.sum (fun i ↦ w i • ν i) ≤ (∑' i, w i * C i) • ρ :=
  Measure.le_iff.2 fun s hs ↦
    calc Measure.sum (fun i ↦ w i • ν i) s
        = ∑' i, w i * ν i s := by rw [Measure.sum_apply _ hs]; rfl
      _ ≤ ∑' i, (w i * C i) * ρ s := tsum_le_tsum fun i ↦ by
          by_cases hw : w i = 0
          · simp [hw]
          · calc w i * ν i s ≤ w i * (C i * ρ s) := mul_le_mul_right (h i hw s) (w i)
              _ = (w i * C i) * ρ s := (mul_assoc _ _ _).symm
      _ = (∑' i, w i * C i) * ρ s := ENNReal.tsum_mul_right

/-- If `μ ≤ Measure.sum (fun i ↦ w i • ν i)`, each active summand satisfies `ν i ≤ C i • ρ`,
and `∑' i, w i * C i ≤ M`, then `μ ≤ M • ρ`. -/
theorem le_smul_of_tsum_le {ι : Type*} {w C : ι → ℝ≥0∞} {ν : ι → Measure α} {ρ : Measure α}
    {M : ℝ≥0∞} (hμ : μ ≤ Measure.sum (fun i ↦ w i • ν i))
    (h : ∀ i, w i ≠ 0 → ν i ≤ C i • ρ) (hsum : ∑' i, w i * C i ≤ M) : μ ≤ M • ρ :=
  hμ.trans <| (sum_smul_le_tsum_mul_smul w C ν ρ h).trans <|
    Measure.le_iff.2 fun s _ ↦ mul_le_mul_left hsum (ρ s)

end TwoSidedMapBounds

/-! ### Part 5: Nontrivial positive and negative witnesses on `Bool` -/

section Witnesses

private lemma withDensity_dirac_eq {b : Bool} (g : Bool → ℝ≥0∞) :
    (Measure.dirac b).withDensity g = g b • Measure.dirac b := by
  ext s _; classical
  rw [withDensity_apply _ MeasurableSet.of_discrete, setLIntegral_dirac]
  by_cases hb : b ∈ s <;> simp [hb]

private lemma boolProb_of_div {a b c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) (h : a + b = c) :
    IsProbabilityMeasure ((a / c) • Measure.dirac false + (b / c) • Measure.dirac true) := by
  refine ⟨?_⟩
  have h1 : a / c + b / c = 1 := by rw [← ENNReal.add_div, h, ENNReal.div_self hc0 hct]
  simpa [smul_eq_mul] using h1

/-- Weighted probability measure on `Bool` assigning `1 / 3` to `false` and `2 / 3` to `true`.
Strictly quasi-invariant (non-invariant) witness under `Bool.not`. -/
noncomputable def boolWeightedMeasure : Measure Bool :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac false + (2 / 3 : ℝ≥0∞) • Measure.dirac true

theorem boolWeightedMeasure_def : boolWeightedMeasure =
    (1 / 3 : ℝ≥0∞) • Measure.dirac false + (2 / 3 : ℝ≥0∞) • Measure.dirac true := rfl

@[simp, grind =] theorem boolWeightedMeasure_apply_singleton_false :
    boolWeightedMeasure {false} = 1 / 3 := by simp [boolWeightedMeasure]

@[simp, grind =] theorem boolWeightedMeasure_apply_singleton_true :
    boolWeightedMeasure {true} = 2 / 3 := by simp [boolWeightedMeasure]

/-- `boolWeightedMeasure` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_boolWeightedMeasure : IsProbabilityMeasure boolWeightedMeasure :=
  boolProb_of_div (by norm_num) (by simp) (by norm_num)

private theorem map_not_boolWeightedMeasure :
    boolWeightedMeasure.map Bool.not =
      (2 / 3 : ℝ≥0∞) • Measure.dirac false + (1 / 3 : ℝ≥0∞) • Measure.dirac true := by
  have hm := measurable_of_finite Bool.not
  rw [boolWeightedMeasure_def, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, Measure.map_dirac' hm,
    Bool.not_false, Bool.not_true, add_comm]

private theorem map_not_boolWeightedMeasure_eq_withDensity :
    boolWeightedMeasure.map Bool.not =
      boolWeightedMeasure.withDensity (fun b : Bool ↦ if b then (1 / 2 : ℝ≥0∞) else 2) := by
  have h1 : (1 / 3 : ℝ≥0∞) * 2 = 2 / 3 := by rw [one_div, div_eq_mul_inv, mul_comm]
  have h2 : (2 / 3 : ℝ≥0∞) * (1 / 2) = 1 / 3 := by
    rw [mul_comm, one_div, div_eq_mul_inv, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul, one_div]
  rw [map_not_boolWeightedMeasure, boolWeightedMeasure_def, withDensity_add_measure,
    withDensity_smul_measure, withDensity_smul_measure, withDensity_dirac_eq, withDensity_dirac_eq]
  simp only [Bool.false_eq_true, ↓reduceIte, smul_smul, h1, h2]

private lemma inv_two_le_two : (2 : ℝ≥0∞)⁻¹ ≤ 2 :=
  (ENNReal.inv_le_one.2 (by norm_num)).trans (by norm_num)

private theorem half_smul_le_map_not_boolWeightedMeasure :
    (1 / 2 : ℝ≥0∞) • boolWeightedMeasure ≤ boolWeightedMeasure.map Bool.not := by
  rw [map_not_boolWeightedMeasure_eq_withDensity, ← withDensity_const]
  exact withDensity_mono <| ae_of_all _ fun b ↦ by cases b <;> simp [inv_two_le_two]

private theorem map_not_boolWeightedMeasure_le_two_smul :
    boolWeightedMeasure.map Bool.not ≤ (2 : ℝ≥0∞) • boolWeightedMeasure := by
  rw [map_not_boolWeightedMeasure_eq_withDensity, ← withDensity_const]
  exact withDensity_mono <| ae_of_all _ fun b ↦ by cases b <;> simp [inv_two_le_two]

/-- `boolWeightedMeasure` is quasi-invariant under `Bool.not`. -/
theorem isQuasiInvariantUnder_boolWeightedMeasure_not :
    IsQuasiInvariantUnder boolWeightedMeasure Bool.not :=
  isQuasiInvariantUnder_of_smul_le_map_and_map_le_smul (measurable_of_finite Bool.not) (by simp)
    half_smul_le_map_not_boolWeightedMeasure map_not_boolWeightedMeasure_le_two_smul

/-- `boolWeightedMeasure` is strictly NOT invariant (`MeasurePreserving`) under `Bool.not`. -/
theorem not_measurePreserving_boolWeightedMeasure_not :
    ¬ MeasurePreserving Bool.not boolWeightedMeasure boolWeightedMeasure := by
  intro hmp
  have h := congr_arg (fun m : Measure Bool ↦ m {false}) hmp.map_eq
  rw [map_not_boolWeightedMeasure, boolWeightedMeasure_apply_singleton_false,
    show ((2 / 3 : ℝ≥0∞) • Measure.dirac false +
      (1 / 3 : ℝ≥0∞) • Measure.dirac true) {false} = 2 / 3 by simp] at h
  have hmul := congr_arg (· * (3 : ℝ≥0∞)) h
  rw [ENNReal.div_mul_cancel (by norm_num) (by simp),
    ENNReal.div_mul_cancel (by norm_num) (by simp)] at hmul
  norm_num at hmul

private theorem eq_of_ae_boolWeightedMeasure {f g : Bool → ℝ≥0∞}
    (h : f =ᵐ[boolWeightedMeasure] g) (b : Bool) : f b = g b := by
  have hne : boolWeightedMeasure {b} ≠ 0 := by cases b <;> simp
  by_contra hne_eq
  exact hne (measure_mono_null (Set.singleton_subset_iff.2 hne_eq) (ae_iff.1 h))

private theorem rnDeriv_map_not_boolWeightedMeasure_ae :
    (boolWeightedMeasure.map Bool.not).rnDeriv boolWeightedMeasure =ᵐ[boolWeightedMeasure]
      fun b : Bool ↦ if b then (1 / 2 : ℝ≥0∞) else 2 := by
  have : IsProbabilityMeasure boolWeightedMeasure := isProbabilityMeasure_boolWeightedMeasure
  rw [map_not_boolWeightedMeasure_eq_withDensity]
  exact Measure.rnDeriv_withDensity boolWeightedMeasure (measurable_of_finite _)

/-- Exact Radon--Nikodym derivative of `boolWeightedMeasure.map Bool.not` at `false` is `2`. -/
theorem rnDeriv_map_not_boolWeightedMeasure_false :
    (boolWeightedMeasure.map Bool.not).rnDeriv boolWeightedMeasure false = 2 :=
  eq_of_ae_boolWeightedMeasure rnDeriv_map_not_boolWeightedMeasure_ae false

/-- Exact Radon--Nikodym derivative of `boolWeightedMeasure.map Bool.not` at `true` is `1 / 2`. -/
theorem rnDeriv_map_not_boolWeightedMeasure_true :
    (boolWeightedMeasure.map Bool.not).rnDeriv boolWeightedMeasure true = 1 / 2 :=
  eq_of_ae_boolWeightedMeasure rnDeriv_map_not_boolWeightedMeasure_ae true

/-- `[0, ∞]`-valued density of `boolWeightedMeasure.map Bool.not` belongs to $L^\infty$. -/
theorem memLp_rnDeriv_map_not_boolWeightedMeasure_top :
    MemLp ((boolWeightedMeasure.map Bool.not).rnDeriv boolWeightedMeasure)
      ∞ boolWeightedMeasure := by
  have : IsProbabilityMeasure boolWeightedMeasure := isProbabilityMeasure_boolWeightedMeasure
  exact memLp_rnDeriv_top_of_le_smul (by simp) map_not_boolWeightedMeasure_le_two_smul

/-- Real-valued density of `boolWeightedMeasure.map Bool.not` belongs to $L^\infty$. -/
theorem memLp_toReal_rnDeriv_map_not_boolWeightedMeasure_top :
    MemLp (fun b ↦ ((boolWeightedMeasure.map Bool.not).rnDeriv boolWeightedMeasure b).toReal)
      ∞ boolWeightedMeasure := by
  have : IsProbabilityMeasure boolWeightedMeasure := isProbabilityMeasure_boolWeightedMeasure
  exact memLp_toReal_rnDeriv_top_of_le_smul (by simp) map_not_boolWeightedMeasure_le_two_smul

/-- Positive witness: a probability measure on `Bool` that is quasi-invariant under `Bool.not`
yet strictly not `MeasurePreserving`. -/
theorem exists_isQuasiInvariantUnder_and_not_measurePreserving :
    ∃ (μ : Measure Bool) (f : Bool → Bool),
      IsProbabilityMeasure μ ∧ IsQuasiInvariantUnder μ f ∧ ¬ MeasurePreserving f μ μ :=
  ⟨boolWeightedMeasure, Bool.not, isProbabilityMeasure_boolWeightedMeasure,
    isQuasiInvariantUnder_boolWeightedMeasure_not, not_measurePreserving_boolWeightedMeasure_not⟩

/-- Uniform probability measure on `Bool` assigning `1 / 2` to each point. Separates
`QuasiMeasurePreserving` from `IsQuasiInvariantUnder`. -/
noncomputable def boolUniformMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

theorem boolUniformMeasure_def : boolUniformMeasure =
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true := rfl

@[simp, grind =] theorem boolUniformMeasure_apply_singleton_false :
    boolUniformMeasure {false} = 1 / 2 := by simp [boolUniformMeasure]

@[simp, grind =] theorem boolUniformMeasure_apply_singleton_true :
    boolUniformMeasure {true} = 1 / 2 := by simp [boolUniformMeasure]

/-- `boolUniformMeasure` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_boolUniformMeasure : IsProbabilityMeasure boolUniformMeasure :=
  boolProb_of_div (by norm_num) (by simp) (by norm_num)

/-- The constant map `fun _ ↦ false` is quasi-measure-preserving for `boolUniformMeasure`. -/
theorem quasiMeasurePreserving_boolUniformMeasure_const_false :
    QuasiMeasurePreserving (fun _ : Bool ↦ false) boolUniformMeasure boolUniformMeasure := by
  have : IsProbabilityMeasure boolUniformMeasure := isProbabilityMeasure_boolUniformMeasure
  refine QuasiMeasurePreserving.of_map_le_smul (C := (2 : ℝ≥0∞)) measurable_const.aemeasurable ?_
  rw [Measure.map_const, measure_univ, one_smul, boolUniformMeasure_def, smul_add, smul_smul,
    smul_smul, show (2 : ℝ≥0∞) * (1 / 2) = 1 by
      rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by simp)], one_smul]
  exact Measure.le_iff.2 fun _ _ ↦ le_self_add

/-- The constant map `fun _ ↦ false` is NOT quasi-invariant for `boolUniformMeasure`:
`boolUniformMeasure {true} = 1 / 2 ≠ 0` while its pushforward assigns mass `0` to `{true}`. -/
theorem not_isQuasiInvariantUnder_boolUniformMeasure_const_false :
    ¬ IsQuasiInvariantUnder boolUniformMeasure (fun _ : Bool ↦ false) := by
  intro hqi
  have hnull : (boolUniformMeasure.map (fun _ : Bool ↦ false)) {true} = 0 := by
    rw [Measure.map_apply measurable_const MeasurableSet.of_discrete]; simp
  have hzero := hqi.absolutelyContinuous_map hnull
  rw [boolUniformMeasure_apply_singleton_true] at hzero
  exact (ENNReal.div_ne_zero.2 ⟨by norm_num, by simp⟩) hzero

/-- Negative witness: a probability measure on `Bool` and a measurable self-map that is
`QuasiMeasurePreserving` yet strictly NOT `IsQuasiInvariantUnder`. -/
theorem exists_quasiMeasurePreserving_and_not_isQuasiInvariantUnder :
    ∃ (μ : Measure Bool) (f : Bool → Bool),
      IsProbabilityMeasure μ ∧ QuasiMeasurePreserving f μ μ ∧ ¬ IsQuasiInvariantUnder μ f :=
  ⟨boolUniformMeasure, fun _ ↦ false, isProbabilityMeasure_boolUniformMeasure,
    quasiMeasurePreserving_boolUniformMeasure_const_false,
    not_isQuasiInvariantUnder_boolUniformMeasure_const_false⟩

end Witnesses

end MeasureTheory
