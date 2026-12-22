module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.PSeries

/-!
# Finite-Measure Integrable and Superlevel-Finite Function Spaces

This module develops the function spaces $L^1_G(S)$ (`MeasureTheory.MemFiniteMeasureIntegrableOn`)
and $L^1_H(S)$ (`MeasureTheory.MemSuperlevelFiniteOn`) on subsets $S \subseteq \mathbb{R}$, which
govern global absolute continuity on arbitrary (possibly unbounded) intervals:

1. **Finite-measure integrable and superlevel-finite spaces**:
   `MeasureTheory.MemFiniteMeasureIntegrableOn` (functions a.e. strongly measurable on $S$ and
   integrable on every measurable subset $K \subseteq S$ of finite measure) and
   `MeasureTheory.MemSuperlevelFiniteOn` (functions a.e. strongly measurable on $S$ with a
   superlevel set $\{x \in S \mid M \le \|f(x)\|\}$ of finite measure for some $M > 0$).
2. **Algebraic closure, monotonicity, a.e. congruence, and standard space inclusions**: closure
   under addition, negation, subtraction, real scalar multiplication, and pointwise norm; subset
   monotonicity and a.e. congruence; embeddings $L^1(S) \subseteq L^1_G(S)$,
   $L^\infty(S) \subseteq L^1_G(S)$, and $L^1_G(S) \subseteq L^1_{\mathrm{loc}}(S)$.
3. **Inclusion $L^1_G(S) \subseteq L^1_H(S)$ and $L^1(S) + L^\infty(S)$ decomposition**:
   `MeasureTheory.MemFiniteMeasureIntegrableOn.memSuperlevelFiniteOn` for null-measurable subsets
   of $\mathbb{R}$ with respect to Lebesgue measure, and the characterization
   `MeasureTheory.memFiniteMeasureIntegrableOn_iff_exists_integrableOn_add_memLp_top` identifying
   $L^1_G(S)$ with $L^1(S) + L^\infty(S)$ on Borel-measurable sets, together with concrete
   separation benchmarks (`memFiniteMeasureIntegrableOn_const`, `not_memSuperlevelFiniteOn_id_univ`,
   `not_memFiniteMeasureIntegrableOn_id_univ`).

## Main declarations

- `MeasureTheory.MemFiniteMeasureIntegrableOn`, `MeasureTheory.memFiniteMeasureIntegrableOn_def`,
  `MeasureTheory.memFiniteMeasureIntegrableOn_iff`: membership in $L^1_G(S)$.
- `MeasureTheory.MemSuperlevelFiniteOn`, `MeasureTheory.memSuperlevelFiniteOn_def`,
  `MeasureTheory.memSuperlevelFiniteOn_iff`: membership in $L^1_H(S)$.
- `MeasureTheory.MemFiniteMeasureIntegrableOn.integrableOn_of_lt_top`: integrability on arbitrary
  (not necessarily measurable) subsets $K \subseteq S$ of finite measure when $S$ is measurable.
- `MeasureTheory.IntegrableOn.memFiniteMeasureIntegrableOn`,
  `MeasureTheory.MemLp.memFiniteMeasureIntegrableOn_top`,
  `MeasureTheory.MemFiniteMeasureIntegrableOn.locallyIntegrableOn`: inclusions
  $L^1(S) \subseteq L^1_G(S)$, $L^\infty(S) \subseteq L^1_G(S)$, and
  $L^1_G(S) \subseteq L^1_{\mathrm{loc}}(S)$.
- `MeasureTheory.MemFiniteMeasureIntegrableOn.memSuperlevelFiniteOn`: the inclusion
  $L^1_G(S) \subseteq L^1_H(S)$ on null-measurable subsets of $\mathbb{R}$.
- `MeasureTheory.memFiniteMeasureIntegrableOn_iff_exists_integrableOn_add_memLp_top`: the
  characterization $L^1_G(S) = L^1(S) + L^\infty(S)$ on measurable subsets of $\mathbb{R}$.
- `MeasureTheory.memFiniteMeasureIntegrableOn_const`,
  `MeasureTheory.not_memSuperlevelFiniteOn_id_univ`,
  `MeasureTheory.not_memFiniteMeasureIntegrableOn_id_univ`: non-vacuity and separation benchmarks.

## References

* Gourav Banerjee, *Necessary And Sufficient Characterization Of Absolutely Continuous Functions
  Defined Over Unbounded Intervals*, arXiv:2510.20843 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Definitions, Projections, Congruence, Closure, and Standard Inclusions -/

section DefinitionsAndBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- A function `f : ℝ → E` is *finite-measure integrable on `S`* with respect to `μ` (corresponding
to $f \in L^1_G(S)$ when `μ = volume`) if `f` is `μ`-almost everywhere strongly measurable on `S`
and integrable on every measurable subset `K ⊆ S` satisfying `μ K < ∞`. -/
def MemFiniteMeasureIntegrableOn (f : ℝ → E) (S : Set ℝ)
    (μ : Measure ℝ := by volume_tac) : Prop :=
  AEStronglyMeasurable f (μ.restrict S) ∧
    ∀ ⦃K : Set ℝ⦄, MeasurableSet K → K ⊆ S → μ K < ∞ → IntegrableOn f K μ

/-- Definitional unfolding of `MeasureTheory.MemFiniteMeasureIntegrableOn`. -/
theorem memFiniteMeasureIntegrableOn_def (f : ℝ → E) (S : Set ℝ)
    (μ : Measure ℝ := by volume_tac) :
    MemFiniteMeasureIntegrableOn f S μ =
      (AEStronglyMeasurable f (μ.restrict S) ∧
        ∀ ⦃K : Set ℝ⦄, MeasurableSet K → K ⊆ S → μ K < ∞ → IntegrableOn f K μ) :=
  rfl

/-- Equivalence characterization of `MeasureTheory.MemFiniteMeasureIntegrableOn`. -/
@[grind =]
theorem memFiniteMeasureIntegrableOn_iff {f : ℝ → E} {S : Set ℝ} {μ : Measure ℝ} :
    MemFiniteMeasureIntegrableOn f S μ ↔
      AEStronglyMeasurable f (μ.restrict S) ∧
        ∀ ⦃K : Set ℝ⦄, MeasurableSet K → K ⊆ S → μ K < ∞ → IntegrableOn f K μ :=
  Iff.rfl

/-- A function `f : ℝ → E` is *superlevel-finite on `S`* with respect to `μ` (corresponding to
$f \in L^1_H(S)$ when `μ = volume`) if `f` is `μ`-almost everywhere strongly measurable on `S` and
there exists a positive threshold `M > 0` whose superlevel set `{x ∈ S | M ≤ ‖f x‖}` has finite
`μ`-measure. -/
def MemSuperlevelFiniteOn (f : ℝ → E) (S : Set ℝ)
    (μ : Measure ℝ := by volume_tac) : Prop :=
  AEStronglyMeasurable f (μ.restrict S) ∧
    ∃ M > (0 : ℝ), μ {x ∈ S | M ≤ ‖f x‖} < ∞

/-- Definitional unfolding of `MeasureTheory.MemSuperlevelFiniteOn`. -/
theorem memSuperlevelFiniteOn_def (f : ℝ → E) (S : Set ℝ)
    (μ : Measure ℝ := by volume_tac) :
    MemSuperlevelFiniteOn f S μ =
      (AEStronglyMeasurable f (μ.restrict S) ∧
        ∃ M > (0 : ℝ), μ {x ∈ S | M ≤ ‖f x‖} < ∞) :=
  rfl

/-- Equivalence characterization of `MeasureTheory.MemSuperlevelFiniteOn`. -/
@[grind =]
theorem memSuperlevelFiniteOn_iff {f : ℝ → E} {S : Set ℝ} {μ : Measure ℝ} :
    MemSuperlevelFiniteOn f S μ ↔
      AEStronglyMeasurable f (μ.restrict S) ∧
        ∃ M > (0 : ℝ), μ {x ∈ S | M ≤ ‖f x‖} < ∞ :=
  Iff.rfl

/-- Strong a.e. measurability projection from `MemFiniteMeasureIntegrableOn`. -/
protected theorem MemFiniteMeasureIntegrableOn.aestronglyMeasurable
    {f : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hf : MemFiniteMeasureIntegrableOn f S μ) :
    AEStronglyMeasurable f (μ.restrict S) :=
  hf.1

/-- Finite-measure measurable subset integrability projection from
`MemFiniteMeasureIntegrableOn`. -/
protected theorem MemFiniteMeasureIntegrableOn.integrableOn
    {f : ℝ → E} {S K : Set ℝ} {μ : Measure ℝ}
    (hf : MemFiniteMeasureIntegrableOn f S μ)
    (hK_meas : MeasurableSet K) (hKS : K ⊆ S) (hK : μ K < ∞) :
    IntegrableOn f K μ :=
  hf.2 hK_meas hKS hK

/-- Strong a.e. measurability projection from `MemSuperlevelFiniteOn`. -/
protected theorem MemSuperlevelFiniteOn.aestronglyMeasurable
    {f : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hf : MemSuperlevelFiniteOn f S μ) :
    AEStronglyMeasurable f (μ.restrict S) :=
  hf.1

/-- Superlevel-finiteness projection from `MemSuperlevelFiniteOn`. -/
protected theorem MemSuperlevelFiniteOn.exists_superlevel_lt_top
    {f : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hf : MemSuperlevelFiniteOn f S μ) :
    ∃ M > (0 : ℝ), μ {x ∈ S | M ≤ ‖f x‖} < ∞ :=
  hf.2

/-- When `S` is measurable, `MemFiniteMeasureIntegrableOn f S μ` yields integrability on every
(not necessarily measurable) subset `K ⊆ S` of finite `μ`-measure. -/
theorem MemFiniteMeasureIntegrableOn.integrableOn_of_lt_top
    {f : ℝ → E} {S K : Set ℝ} {μ : Measure ℝ}
    (hf : MemFiniteMeasureIntegrableOn f S μ) (hS : MeasurableSet S)
    (hKS : K ⊆ S) (hK : μ K < ∞) :
    IntegrableOn f K μ := by
  have hmeas : MeasurableSet (toMeasurable μ K ∩ S) := (measurableSet_toMeasurable μ K).inter hS
  have hsub : toMeasurable μ K ∩ S ⊆ S := inter_subset_right
  have hfin : μ (toMeasurable μ K ∩ S) < ∞ :=
    (measure_mono inter_subset_left).trans_lt (by simpa [measure_toMeasurable] using hK)
  exact (hf.integrableOn hmeas hsub hfin).mono_set (subset_inter (subset_toMeasurable μ K) hKS)

/-- Subset monotonicity of `MemFiniteMeasureIntegrableOn`. -/
theorem MemFiniteMeasureIntegrableOn.mono_set
    {f : ℝ → E} {S T : Set ℝ} {μ : Measure ℝ}
    (hf : MemFiniteMeasureIntegrableOn f S μ) (hTS : T ⊆ S) :
    MemFiniteMeasureIntegrableOn f T μ :=
  ⟨hf.1.mono_measure (Measure.restrict_mono hTS le_rfl),
    fun _ hK hKT hKfin ↦ hf.2 hK (hKT.trans hTS) hKfin⟩

/-- Subset monotonicity of `MemSuperlevelFiniteOn`. -/
theorem MemSuperlevelFiniteOn.mono_set
    {f : ℝ → E} {S T : Set ℝ} {μ : Measure ℝ}
    (hf : MemSuperlevelFiniteOn f S μ) (hTS : T ⊆ S) :
    MemSuperlevelFiniteOn f T μ := by
  refine ⟨hf.1.mono_measure (Measure.restrict_mono hTS le_rfl), ?_⟩
  rcases hf.2 with ⟨M, hM, hfin⟩
  refine ⟨M, hM, (measure_mono ?_).trans_lt hfin⟩
  intro x hx
  exact ⟨hTS hx.1, hx.2⟩

/-- Almost-everywhere congruence of `MemFiniteMeasureIntegrableOn`. -/
theorem MemFiniteMeasureIntegrableOn.congr_ae
    {f g : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hf : MemFiniteMeasureIntegrableOn f S μ) (hfg : f =ᵐ[μ.restrict S] g) :
    MemFiniteMeasureIntegrableOn g S μ := by
  refine ⟨hf.1.congr hfg, fun K hK hKS hKfin ↦ ?_⟩
  have hfgK : f =ᵐ[μ.restrict K] g := ae_mono (Measure.restrict_mono hKS le_rfl) hfg
  exact (hf.2 hK hKS hKfin).congr_fun_ae hfgK

/-- Almost-everywhere congruence equivalence for `MemFiniteMeasureIntegrableOn`. -/
theorem memFiniteMeasureIntegrableOn_congr_ae
    {f g : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hfg : f =ᵐ[μ.restrict S] g) :
    MemFiniteMeasureIntegrableOn f S μ ↔ MemFiniteMeasureIntegrableOn g S μ :=
  ⟨fun hf ↦ hf.congr_ae hfg, fun hg ↦ hg.congr_ae hfg.symm⟩

/-- Almost-everywhere congruence of `MemSuperlevelFiniteOn` on a null-measurable set `S`. -/
theorem MemSuperlevelFiniteOn.congr_ae
    {f g : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hf : MemSuperlevelFiniteOn f S μ) (hS : NullMeasurableSet S μ)
    (hfg : f =ᵐ[μ.restrict S] g) :
    MemSuperlevelFiniteOn g S μ := by
  refine ⟨hf.1.congr hfg, ?_⟩
  rcases hf.2 with ⟨M, hM, hfin⟩
  have hnull : μ {x ∈ S | f x ≠ g x} = 0 := by
    have h1 : (μ.restrict S) {x | f x ≠ g x} = 0 := ae_iff.mp hfg
    rw [Measure.restrict_apply₀' hS, inter_comm] at h1
    exact h1
  refine ⟨M, hM, ?_⟩
  have hsub : {x ∈ S | M ≤ ‖g x‖} ⊆ {x ∈ S | M ≤ ‖f x‖} ∪ {x ∈ S | f x ≠ g x} := by
    intro x hx
    by_cases heq : f x = g x
    · exact Or.inl ⟨hx.1, heq ▸ hx.2⟩
    · exact Or.inr ⟨hx.1, heq⟩
  calc
    μ {x ∈ S | M ≤ ‖g x‖}
      ≤ μ ({x ∈ S | M ≤ ‖f x‖} ∪ {x ∈ S | f x ≠ g x}) := measure_mono hsub
    _ ≤ μ {x ∈ S | M ≤ ‖f x‖} + μ {x ∈ S | f x ≠ g x} := measure_union_le _ _
    _ = μ {x ∈ S | M ≤ ‖f x‖} := by simp [hnull]
    _ < ∞ := hfin

/-- Almost-everywhere congruence equivalence for `MemSuperlevelFiniteOn` on a null-measurable set
`S`. -/
theorem memSuperlevelFiniteOn_congr_ae
    {f g : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hS : NullMeasurableSet S μ) (hfg : f =ᵐ[μ.restrict S] g) :
    MemSuperlevelFiniteOn f S μ ↔ MemSuperlevelFiniteOn g S μ :=
  ⟨fun hf ↦ hf.congr_ae hS hfg, fun hg ↦ hg.congr_ae hS hfg.symm⟩

/-- Every function is vacuously finite-measure integrable on `∅`. -/
@[simp]
theorem memFiniteMeasureIntegrableOn_empty (f : ℝ → E) (μ : Measure ℝ := by volume_tac) :
    MemFiniteMeasureIntegrableOn f ∅ μ := by
  refine ⟨by simp, fun K _ hK _ ↦ ?_⟩
  rw [subset_empty_iff.mp hK]
  exact integrableOn_empty

/-- Every function is vacuously superlevel-finite on `∅`. -/
@[simp]
theorem memSuperlevelFiniteOn_empty (f : ℝ → E) (μ : Measure ℝ := by volume_tac) :
    MemSuperlevelFiniteOn f ∅ μ :=
  ⟨by simp, 1, one_pos, by simp⟩

/-- The zero function belongs to `MemFiniteMeasureIntegrableOn` on every set `S`. -/
@[simp]
theorem memFiniteMeasureIntegrableOn_zero (S : Set ℝ) (μ : Measure ℝ := by volume_tac) :
    MemFiniteMeasureIntegrableOn (0 : ℝ → E) S μ :=
  ⟨aestronglyMeasurable_zero, fun _ _ _ _ ↦ integrableOn_zero⟩

/-- The zero function belongs to `MemSuperlevelFiniteOn` on every set `S`. -/
@[simp]
theorem memSuperlevelFiniteOn_zero (S : Set ℝ) (μ : Measure ℝ := by volume_tac) :
    MemSuperlevelFiniteOn (0 : ℝ → E) S μ := by
  refine ⟨aestronglyMeasurable_zero, 1, one_pos, ?_⟩
  have hEmpty : {x ∈ S | (1 : ℝ) ≤ ‖(0 : ℝ → E) x‖} = ∅ := by
    ext x
    simp
  rw [hEmpty, measure_empty]
  exact ENNReal.zero_lt_top

/-- Pointwise addition closure for `MemFiniteMeasureIntegrableOn`. -/
theorem MemFiniteMeasureIntegrableOn.add
    {f g : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hf : MemFiniteMeasureIntegrableOn f S μ) (hg : MemFiniteMeasureIntegrableOn g S μ) :
    MemFiniteMeasureIntegrableOn (f + g) S μ :=
  ⟨hf.1.add hg.1, fun _ hK hKS hKfin ↦ (hf.2 hK hKS hKfin).add (hg.2 hK hKS hKfin)⟩

/-- Pointwise negation closure for `MemFiniteMeasureIntegrableOn`. -/
theorem MemFiniteMeasureIntegrableOn.neg
    {f : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hf : MemFiniteMeasureIntegrableOn f S μ) :
    MemFiniteMeasureIntegrableOn (-f) S μ :=
  ⟨hf.1.neg, fun _ hK hKS hKfin ↦ (hf.2 hK hKS hKfin).neg⟩

/-- Pointwise subtraction closure for `MemFiniteMeasureIntegrableOn`. -/
theorem MemFiniteMeasureIntegrableOn.sub
    {f g : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hf : MemFiniteMeasureIntegrableOn f S μ) (hg : MemFiniteMeasureIntegrableOn g S μ) :
    MemFiniteMeasureIntegrableOn (f - g) S μ :=
  ⟨hf.1.sub hg.1, fun _ hK hKS hKfin ↦ (hf.2 hK hKS hKfin).sub (hg.2 hK hKS hKfin)⟩

/-- Real scalar multiplication closure for `MemFiniteMeasureIntegrableOn`. -/
theorem MemFiniteMeasureIntegrableOn.const_smul
    [NormedSpace ℝ E] {f : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hf : MemFiniteMeasureIntegrableOn f S μ) (c : ℝ) :
    MemFiniteMeasureIntegrableOn (c • f) S μ :=
  ⟨hf.1.const_smul c, fun _ hK hKS hKfin ↦ (hf.2 hK hKS hKfin).smul c⟩

/-- Pointwise norm closure for `MemFiniteMeasureIntegrableOn`. -/
theorem MemFiniteMeasureIntegrableOn.norm
    {f : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hf : MemFiniteMeasureIntegrableOn f S μ) :
    MemFiniteMeasureIntegrableOn (fun x ↦ ‖f x‖) S μ :=
  ⟨hf.1.norm, fun _ hK hKS hKfin ↦ (hf.2 hK hKS hKfin).norm⟩

/-- Pointwise addition closure for `MemSuperlevelFiniteOn`. -/
theorem MemSuperlevelFiniteOn.add
    {f g : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hf : MemSuperlevelFiniteOn f S μ) (hg : MemSuperlevelFiniteOn g S μ) :
    MemSuperlevelFiniteOn (f + g) S μ := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rcases hf.2 with ⟨M₁, hM₁, hfin₁⟩
  rcases hg.2 with ⟨M₂, hM₂, hfin₂⟩
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, ?_⟩
  have hsub :
      {x ∈ S | M₁ + M₂ ≤ ‖(f + g) x‖} ⊆
        {x ∈ S | M₁ ≤ ‖f x‖} ∪ {x ∈ S | M₂ ≤ ‖g x‖} := by
    intro x ⟨hxS, hle⟩
    by_cases h1 : M₁ ≤ ‖f x‖
    · exact Or.inl ⟨hxS, h1⟩
    · refine Or.inr ⟨hxS, ?_⟩
      have h2 := hle.trans (norm_add_le (f x) (g x))
      linarith
  exact (measure_mono hsub).trans_lt
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hfin₁, hfin₂⟩))

/-- Pointwise negation closure for `MemSuperlevelFiniteOn`. -/
theorem MemSuperlevelFiniteOn.neg
    {f : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hf : MemSuperlevelFiniteOn f S μ) :
    MemSuperlevelFiniteOn (-f) S μ := by
  refine ⟨hf.1.neg, ?_⟩
  rcases hf.2 with ⟨M, hM, hfin⟩
  exact ⟨M, hM, by simpa [Pi.neg_apply, norm_neg] using hfin⟩

/-- Pointwise subtraction closure for `MemSuperlevelFiniteOn`. -/
theorem MemSuperlevelFiniteOn.sub
    {f g : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hf : MemSuperlevelFiniteOn f S μ) (hg : MemSuperlevelFiniteOn g S μ) :
    MemSuperlevelFiniteOn (f - g) S μ := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Real scalar multiplication closure for `MemSuperlevelFiniteOn`. -/
theorem MemSuperlevelFiniteOn.const_smul
    [NormedSpace ℝ E] {f : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hf : MemSuperlevelFiniteOn f S μ) (c : ℝ) :
    MemSuperlevelFiniteOn (c • f) S μ := by
  refine ⟨hf.1.const_smul c, ?_⟩
  rcases hf.2 with ⟨M, hM, hfin⟩
  by_cases hc : c = 0
  · subst hc
    refine ⟨1, one_pos, ?_⟩
    have hEmpty : {x ∈ S | (1 : ℝ) ≤ ‖((0 : ℝ) • f) x‖} = ∅ := by
      ext x
      simp
    rw [hEmpty, measure_empty]
    exact ENNReal.zero_lt_top
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine ⟨|c| * M, mul_pos hc_pos hM, ?_⟩
    have hsub : {x ∈ S | |c| * M ≤ ‖(c • f) x‖} ⊆ {x ∈ S | M ≤ ‖f x‖} := by
      intro x ⟨hxS, hle⟩
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs] at hle
      exact ⟨hxS, le_of_mul_le_mul_left hle hc_pos⟩
    exact (measure_mono hsub).trans_lt hfin

/-- Pointwise norm closure for `MemSuperlevelFiniteOn`. -/
theorem MemSuperlevelFiniteOn.norm
    {f : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hf : MemSuperlevelFiniteOn f S μ) :
    MemSuperlevelFiniteOn (fun x ↦ ‖f x‖) S μ := by
  refine ⟨hf.1.norm, ?_⟩
  rcases hf.2 with ⟨M, hM, hfin⟩
  exact ⟨M, hM, by simpa [norm_norm] using hfin⟩

/-- Every function in $L^1(S, \mu)$ belongs to $L^1_G(S, \mu)$. -/
theorem IntegrableOn.memFiniteMeasureIntegrableOn
    {f : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hf : IntegrableOn f S μ) :
    MemFiniteMeasureIntegrableOn f S μ :=
  ⟨hf.aestronglyMeasurable, fun _ _ hKS _ ↦ hf.mono_set hKS⟩

/-- An a.e. bounded, a.e. strongly measurable function on `S` belongs to $L^1_G(S, \mu)$. -/
theorem memFiniteMeasureIntegrableOn_of_bound
    {f : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hf_meas : AEStronglyMeasurable f (μ.restrict S)) (C : ℝ)
    (hf_bound : ∀ᵐ x ∂μ.restrict S, ‖f x‖ ≤ C) :
    MemFiniteMeasureIntegrableOn f S μ := by
  refine ⟨hf_meas, fun K _ hKS hKfin ↦ ?_⟩
  exact IntegrableOn.of_bound hKfin
    (hf_meas.mono_measure (Measure.restrict_mono hKS le_rfl)) C
    (ae_mono (Measure.restrict_mono hKS le_rfl) hf_bound)

/-- Every function in $L^\infty(S, \mu)$ belongs to $L^1_G(S, \mu)$. -/
theorem MemLp.memFiniteMeasureIntegrableOn_top
    {f : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hf : MemLp f ∞ (μ.restrict S)) :
    MemFiniteMeasureIntegrableOn f S μ := by
  refine memFiniteMeasureIntegrableOn_of_bound hf.aestronglyMeasurable
    (eLpNorm f ∞ (μ.restrict S)).toReal ?_
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ.restrict S)] with x hx
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hx

/-- Every constant function belongs to $L^1_G(S, \mu)$ for any set `S` and measure `μ`. -/
@[simp]
theorem memFiniteMeasureIntegrableOn_const (c : E) (S : Set ℝ)
    (μ : Measure ℝ := by volume_tac) :
    MemFiniteMeasureIntegrableOn (fun _ ↦ c) S μ :=
  memFiniteMeasureIntegrableOn_of_bound aestronglyMeasurable_const ‖c‖
    (Eventually.of_forall fun _ ↦ le_rfl)

/-- Every constant function belongs to $L^1_H(S, \mu)$ for any set `S` and measure `μ`. -/
@[simp]
theorem memSuperlevelFiniteOn_const (c : E) (S : Set ℝ)
    (μ : Measure ℝ := by volume_tac) :
    MemSuperlevelFiniteOn (fun _ ↦ c) S μ := by
  refine ⟨aestronglyMeasurable_const, ‖c‖ + 1, by positivity, ?_⟩
  have hEmpty : {x ∈ S | ‖c‖ + 1 ≤ ‖c‖} = ∅ := by
    ext x
    simp
  rw [hEmpty, measure_empty]
  exact ENNReal.zero_lt_top

/-- On a measurable set `S` of finite `μ`-measure, `MemFiniteMeasureIntegrableOn f S μ` is
equivalent to `IntegrableOn f S μ`. -/
theorem memFiniteMeasureIntegrableOn_iff_integrableOn
    {f : ℝ → E} {S : Set ℝ} {μ : Measure ℝ}
    (hS : MeasurableSet S) (hfin : μ S < ∞) :
    MemFiniteMeasureIntegrableOn f S μ ↔ IntegrableOn f S μ :=
  ⟨fun hf ↦ hf.integrableOn hS Subset.rfl hfin, IntegrableOn.memFiniteMeasureIntegrableOn⟩

/-- On a measurable set `S` and a locally finite measure `μ`, every function in $L^1_G(S, \mu)$ is
locally integrable on `S`. -/
theorem MemFiniteMeasureIntegrableOn.locallyIntegrableOn
    {f : ℝ → E} {S : Set ℝ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (hf : MemFiniteMeasureIntegrableOn f S μ) (hS : MeasurableSet S) :
    LocallyIntegrableOn f S μ := by
  intro x _
  rcases μ.exists_isOpen_measure_lt_top x with ⟨U, hxU, hU_open, hU_fin⟩
  refine ⟨S ∩ U, inter_mem_nhdsWithin S (hU_open.mem_nhds hxU), ?_⟩
  exact hf.integrableOn (hS.inter hU_open.measurableSet) inter_subset_left
    ((measure_mono inter_subset_right).trans_lt hU_fin)

end DefinitionsAndBasic

/-! ### 2. The Inclusion $L^1_G(S) \subseteq L^1_H(S)$ and $L^1(S) + L^\infty(S)$ Splitting -/

section InclusionAndDecomposition

variable {E : Type*} [NormedAddCommGroup E]

/-- Symmetric interval $F_{m, n} = [-m / (2 (n + 1)^2), m / (2 (n + 1)^2)]$. -/
private noncomputable def symmStepIcc (m n : ℕ) : Set ℝ :=
  Icc (-(m : ℝ) / (2 * ((n : ℝ) + 1) ^ 2)) ((m : ℝ) / (2 * ((n : ℝ) + 1) ^ 2))

private theorem measurableSet_symmStepIcc (m n : ℕ) : MeasurableSet (symmStepIcc m n) :=
  measurableSet_Icc

private theorem symmStepIcc_zero (n : ℕ) : symmStepIcc 0 n = {(0 : ℝ)} := by
  simp [symmStepIcc]

private theorem symmStepIcc_mono {m₁ m₂ n : ℕ} (h : m₁ ≤ m₂) :
    symmStepIcc m₁ n ⊆ symmStepIcc m₂ n := by
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) ^ 2 := by positivity
  have hm : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr h
  have hdiv : (m₁ : ℝ) / (2 * ((n : ℝ) + 1) ^ 2) ≤ (m₂ : ℝ) / (2 * ((n : ℝ) + 1) ^ 2) :=
    div_le_div_of_nonneg_right hm hden.le
  refine Icc_subset_Icc ?_ hdiv
  simpa [neg_div] using neg_le_neg hdiv

private theorem iUnion_symmStepIcc (n : ℕ) : (⋃ m : ℕ, symmStepIcc m n) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) ^ 2 := by positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (|x| * (2 * ((n : ℝ) + 1) ^ 2))
  refine ⟨m, ?_⟩
  have habs : |x| ≤ (m : ℝ) / (2 * ((n : ℝ) + 1) ^ 2) := (le_div_iff₀ hden).mpr hm
  rcases abs_le.mp habs with ⟨hl, hr⟩
  simpa [symmStepIcc, neg_div] using And.intro hl hr

private theorem volume_symmStepIcc (m n : ℕ) :
    volume (symmStepIcc m n) = ENNReal.ofReal ((m : ℝ) / ((n : ℝ) + 1) ^ 2) := by
  rw [symmStepIcc, Real.volume_Icc]
  congr 1
  have hne : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  field_simp [hne]
  ring

private theorem volume_symmStepIcc_lt_top (m n : ℕ) : volume (symmStepIcc m n) < ∞ := by
  rw [volume_symmStepIcc]
  exact ENNReal.ofReal_lt_top

private theorem volume_symmStepIcc_succ_diff (m n : ℕ) :
    volume (symmStepIcc (m + 1) n \ symmStepIcc m n) =
      ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
  rw [measure_sdiff (symmStepIcc_mono (Nat.le_succ m))
    (measurableSet_symmStepIcc m n).nullMeasurableSet (volume_symmStepIcc_lt_top m n).ne]
  rw [volume_symmStepIcc, volume_symmStepIcc]
  have h0 : 0 ≤ (m : ℝ) / ((n : ℝ) + 1) ^ 2 := by positivity
  rw [← ENNReal.ofReal_sub _ h0]
  congr 1
  push_cast
  ring

/-- Given any symmetric interval `Icc (-r) r` (`r ≥ 0`) and a set `A` of infinite Lebesgue
measure on `ℝ`, there exists a positive radius `r' > r` with `Icc (-r) r ⊆ Icc (-r') r'` such that
the annular intersection `(Icc (-r') r' \ Icc (-r) r) ∩ A` has measure in
`[1 / (n + 1)^2, 2 / (n + 1)^2]`. -/
private theorem exists_symmIcc_annulus_slice
    {A : Set ℝ} (hA_inf : volume A = ∞) (r : ℝ) (n : ℕ) :
    ∃ r' : ℝ, 0 ≤ r' ∧ Icc (-r) r ⊆ Icc (-r') r' ∧
      ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) ≤ volume ((Icc (-r') r' \ Icc (-r) r) ∩ A) ∧
      volume ((Icc (-r') r' \ Icc (-r) r) ∩ A) ≤ ENNReal.ofReal (2 / ((n : ℝ) + 1) ^ 2) := by
  classical
  set δ : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2)
  have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
  have hEx : ∃ m : ℕ, δ ≤ volume ((symmStepIcc m n \ Icc (-r) r) ∩ A) := by
    have hUnion : (⋃ m : ℕ, (symmStepIcc m n \ Icc (-r) r) ∩ A) = A \ Icc (-r) r := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, Set.mem_sdiff]
      constructor
      · rintro ⟨m, ⟨_, hxr⟩, hxA⟩
        exact ⟨hxA, hxr⟩
      · rintro ⟨hxA, hxr⟩
        have hxU : x ∈ ⋃ m : ℕ, symmStepIcc m n := by
          rw [iUnion_symmStepIcc]
          exact mem_univ x
        rcases mem_iUnion.mp hxU with ⟨m, hxm⟩
        exact ⟨m, ⟨hxm, hxr⟩, hxA⟩
    have hMono : Monotone (fun m : ℕ ↦ (symmStepIcc m n \ Icc (-r) r) ∩ A) := by
      intro m₁ m₂ hm
      exact inter_subset_inter_left A (sdiff_subset_sdiff_left (symmStepIcc_mono hm))
    have hIcc_fin : volume (Icc (-r) r) ≠ ∞ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hDiff_inf : volume (A \ Icc (-r) r) = ∞ := by
      by_contra hne
      have hSubA : A ⊆ (A \ Icc (-r) r) ∪ Icc (-r) r := by
        intro x hxA
        by_cases hxr : x ∈ Icc (-r) r
        · exact Or.inr hxr
        · exact Or.inl ⟨hxA, hxr⟩
      have hle : volume A ≤ volume (A \ Icc (-r) r) + volume (Icc (-r) r) :=
        (measure_mono hSubA).trans (measure_union_le _ _)
      have hlt : volume A < ∞ := hle.trans_lt
        (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne, lt_top_iff_ne_top.mpr hIcc_fin⟩)
      exact hlt.ne hA_inf
    have hSup : (⨆ m : ℕ, volume ((symmStepIcc m n \ Icc (-r) r) ∩ A)) = ∞ := by
      rw [← hMono.measure_iUnion, hUnion, hDiff_inf]
    have hlt_sup : δ < ⨆ m : ℕ, volume ((symmStepIcc m n \ Icc (-r) r) ∩ A) := by
      rw [hSup]
      exact ENNReal.ofReal_lt_top
    rcases lt_iSup_iff.mp hlt_sup with ⟨m, hm⟩
    exact ⟨m, hm.le⟩
  let m := Nat.find hEx
  have hm_ge : δ ≤ volume ((symmStepIcc m n \ Icc (-r) r) ∩ A) := Nat.find_spec hEx
  have hm_ne_zero : m ≠ 0 := by
    intro hm0
    have h0 : volume ((symmStepIcc 0 n \ Icc (-r) r) ∩ A) = 0 := by
      refine measure_mono_null (inter_subset_left.trans (sdiff_subset.trans ?_))
        (Real.volume_singleton (a := 0))
      rw [symmStepIcc_zero]
    rw [hm0, h0] at hm_ge
    exact hδ_pos.not_ge hm_ge
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne_zero
  have hk_lt_m : k < m := hk_eq ▸ Nat.lt_succ_self k
  rw [hk_eq] at hm_ge
  have hk_lt : volume ((symmStepIcc k n \ Icc (-r) r) ∩ A) < δ :=
    lt_of_not_ge (Nat.find_min hEx hk_lt_m)
  let r' : ℝ := ((k + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1) ^ 2)
  have hr'_nonneg : 0 ≤ r' := by positivity
  have hsymm_eq : symmStepIcc (k + 1) n = Icc (-r') r' := by
    dsimp only [symmStepIcc, r']
    congr 1
    ring
  have hr_lt_r' : r < r' := by
    by_contra hle
    push Not at hle
    have hsub : Icc (-r') r' ⊆ Icc (-r) r := Icc_subset_Icc (neg_le_neg hle) hle
    have hEmpty : (symmStepIcc (k + 1) n \ Icc (-r) r) ∩ A = ∅ := by
      rw [hsymm_eq, Set.sdiff_eq_empty.mpr hsub, empty_inter]
    rw [hEmpty, measure_empty] at hm_ge
    exact hδ_pos.not_ge hm_ge
  have hSubIcc : Icc (-r) r ⊆ Icc (-r') r' :=
    Icc_subset_Icc (neg_le_neg hr_lt_r'.le) hr_lt_r'.le
  have hUpper : volume ((symmStepIcc (k + 1) n \ Icc (-r) r) ∩ A) ≤
      ENNReal.ofReal (2 / ((n : ℝ) + 1) ^ 2) := by
    have hCover :
        (symmStepIcc (k + 1) n \ Icc (-r) r) ∩ A ⊆
          ((symmStepIcc k n \ Icc (-r) r) ∩ A) ∪ (symmStepIcc (k + 1) n \ symmStepIcc k n) := by
      intro x ⟨⟨hx1, hxr⟩, hxA⟩
      by_cases hxk : x ∈ symmStepIcc k n
      · exact Or.inl ⟨⟨hxk, hxr⟩, hxA⟩
      · exact Or.inr ⟨hx1, hxk⟩
    calc
      volume ((symmStepIcc (k + 1) n \ Icc (-r) r) ∩ A)
        ≤ volume (((symmStepIcc k n \ Icc (-r) r) ∩ A) ∪
            (symmStepIcc (k + 1) n \ symmStepIcc k n)) := measure_mono hCover
      _ ≤ volume ((symmStepIcc k n \ Icc (-r) r) ∩ A) +
            volume (symmStepIcc (k + 1) n \ symmStepIcc k n) := measure_union_le _ _
      _ ≤ δ + δ := by
        rw [volume_symmStepIcc_succ_diff]
        exact add_le_add hk_lt.le le_rfl
      _ = ENNReal.ofReal (2 / ((n : ℝ) + 1) ^ 2) := by
        have hpos : 0 ≤ 1 / ((n : ℝ) + 1) ^ 2 := by positivity
        rw [← ENNReal.ofReal_add hpos hpos]
        congr 1
        ring
  refine ⟨r', hr'_nonneg, hSubIcc, ?_, ?_⟩
  · simpa only [hsymm_eq] using hm_ge
  · simpa only [hsymm_eq] using hUpper

/-- Recursive radius sequence picking nested symmetric intervals for sets `(A n)` of infinite
measure. -/
private noncomputable def exhaustionRadius (A : ℕ → Set ℝ) (hA : ∀ n, volume (A n) = ∞) :
    ℕ → ℝ
  | 0 => 0
  | n + 1 => Classical.choose (exists_symmIcc_annulus_slice (hA n) (exhaustionRadius A hA n) n)

/-- **Inclusion $L^1_G(S) \subseteq L^1_H(S)$**: on any Lebesgue null-measurable subset
$S \subseteq \mathbb{R}$, every finite-measure integrable function $f \in L^1_G(S)$ belongs to the
superlevel-finite space $L^1_H(S)$. -/
theorem MemFiniteMeasureIntegrableOn.memSuperlevelFiniteOn
    {f : ℝ → E} {S : Set ℝ}
    (hS : NullMeasurableSet S volume) (hf : MemFiniteMeasureIntegrableOn f S volume) :
    MemSuperlevelFiniteOn f S volume := by
  by_contra hnot
  obtain ⟨S₀, hS₀_sub, hS₀_meas, hS₀_ae⟩ := hS.exists_measurable_subset_ae_eq
  have hdiff_null : volume (S \ S₀) = 0 := (ae_eq_set.mp hS₀_ae.symm).1
  let g : ℝ → E := hf.aestronglyMeasurable.mk f
  have hg_meas : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hfg_ae : f =ᵐ[volume.restrict S] g := hf.aestronglyMeasurable.ae_eq_mk
  have hfg_null : volume {x ∈ S | f x ≠ g x} = 0 := by
    have h1 : (volume.restrict S) {x | f x ≠ g x} = 0 := ae_iff.mp hfg_ae
    rw [Measure.restrict_apply₀' hS, inter_comm] at h1
    exact h1
  let A : ℕ → Set ℝ := fun n ↦ {x ∈ S₀ | (n : ℝ) + 1 ≤ ‖g x‖}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    hS₀_meas.inter (measurableSet_le measurable_const hg_meas.norm.measurable)
  have hA_inf : ∀ n, volume (A n) = ∞ := by
    intro n
    by_contra hne
    have hfinA : volume (A n) < ∞ := lt_top_iff_ne_top.mpr hne
    have hsub :
        {x ∈ S | (n : ℝ) + 1 ≤ ‖f x‖} ⊆
          A n ∪ (S \ S₀) ∪ {x ∈ S | f x ≠ g x} := by
      intro x ⟨hxS, hle⟩
      by_cases hxS₀ : x ∈ S₀
      · by_cases heq : f x = g x
        · exact Or.inl (Or.inl ⟨hxS₀, heq ▸ hle⟩)
        · exact Or.inr ⟨hxS, heq⟩
      · exact Or.inl (Or.inr ⟨hxS, hxS₀⟩)
    have hfin_f : volume {x ∈ S | (n : ℝ) + 1 ≤ ‖f x‖} < ∞ := by
      calc
        volume {x ∈ S | (n : ℝ) + 1 ≤ ‖f x‖}
          ≤ volume (A n ∪ (S \ S₀) ∪ {x ∈ S | f x ≠ g x}) := measure_mono hsub
        _ ≤ volume (A n ∪ (S \ S₀)) + volume {x ∈ S | f x ≠ g x} := measure_union_le _ _
        _ ≤ volume (A n) + volume (S \ S₀) + volume {x ∈ S | f x ≠ g x} :=
          add_le_add (measure_union_le _ _) le_rfl
        _ = volume (A n) := by simp [hdiff_null, hfg_null]
        _ < ∞ := hfinA
    exact hnot ⟨hf.aestronglyMeasurable, (n : ℝ) + 1, by positivity, hfin_f⟩
  let r := exhaustionRadius A hA_inf
  have hr_spec : ∀ n,
      Icc (-r n) (r n) ⊆ Icc (-r (n + 1)) (r (n + 1)) ∧
      ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) ≤
        volume ((Icc (-r (n + 1)) (r (n + 1)) \ Icc (-r n) (r n)) ∩ A n) ∧
      volume ((Icc (-r (n + 1)) (r (n + 1)) \ Icc (-r n) (r n)) ∩ A n) ≤
        ENNReal.ofReal (2 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    have hsp := Classical.choose_spec (exists_symmIcc_annulus_slice (hA_inf n) (r n) n)
    exact ⟨hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩
  have hF_mono : Monotone (fun n ↦ Icc (-r n) (r n)) :=
    monotone_nat_of_le_succ fun n ↦ (hr_spec n).1
  let G : ℕ → Set ℝ := fun n ↦ (Icc (-r (n + 1)) (r (n + 1)) \ Icc (-r n) (r n)) ∩ A n
  have hG_meas : ∀ n, MeasurableSet (G n) := fun n ↦
    (measurableSet_Icc.diff measurableSet_Icc).inter (hA_meas n)
  have hG_sub_S₀ : ∀ n, G n ⊆ S₀ := fun n ↦ inter_subset_right.trans fun _ hx ↦ hx.1
  have hG_disj : Pairwise (Disjoint on G) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    exact Disjoint.mono inter_subset_left inter_subset_left
      (Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 (hF_mono (Nat.succ_le_of_lt hlt) hx1.1))
  let U : Set ℝ := ⋃ n, G n
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hG_meas
  have hU_sub_S : U ⊆ S := (iUnion_subset hG_sub_S₀).trans hS₀_sub
  -- Summability of `2 / (n + 1)^2` gives `volume U < ∞`
  have hSummableSq : Summable (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h1 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have h2 : Summable (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff 1).mpr h1
    simpa [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_comm] using h2.mul_left 2
  have hU_fin : volume U < ∞ := by
    rw [measure_iUnion hG_disj hG_meas]
    calc
      (∑' n : ℕ, volume (G n))
        ≤ ∑' n : ℕ, ENNReal.ofReal (2 / ((n : ℝ) + 1) ^ 2) :=
          tsum_le_tsum fun n ↦ (hr_spec n).2.2
      _ = ENNReal.ofReal (∑' n : ℕ, 2 / ((n : ℝ) + 1) ^ 2) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hSummableSq).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  -- Since `f ∈ L^1_G(S)`, `g` is integrable on `U`
  have hInt_f : IntegrableOn f U volume := hf.integrableOn hU_meas hU_sub_S hU_fin
  have hfg_U : f =ᵐ[volume.restrict U] g :=
    ae_mono (Measure.restrict_mono hU_sub_S le_rfl) hfg_ae
  have hInt_g : IntegrableOn g U volume := hInt_f.congr_fun_ae hfg_U
  -- Lower bound on `∫⁻ x in U, ‖g x‖ₑ` via the harmonic series
  have hHarmonic_top : (∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1))) = ∞ := by
    rw [ENNReal.tsum_eq_iSup_nat, eq_top_iff]
    have hTend :
        Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, ENNReal.ofReal (1 / ((i : ℝ) + 1)))
          atTop (𝓝 ∞) :=
      (ENNReal.tendsto_ofReal_atTop.comp Real.tendsto_sum_range_one_div_nat_succ_atTop).congr
        fun N ↦ ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity
    exact le_of_tendsto' hTend fun N ↦
      le_iSup (fun k : ℕ ↦ ∑ i ∈ Finset.range k, ENNReal.ofReal (1 / ((i : ℝ) + 1))) N
  have hTerm_ge : ∀ n : ℕ,
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ∫⁻ x in G n, ‖g x‖ₑ := by
    intro n
    have hpt : ∀ x ∈ G n, ENNReal.ofReal ((n : ℝ) + 1) ≤ ‖g x‖ₑ := by
      intro x hx
      have hle : (n : ℝ) + 1 ≤ ‖g x‖ := hx.2.2
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hle
    calc
      ENNReal.ofReal (1 / ((n : ℝ) + 1))
        = ENNReal.ofReal (((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) ^ 2)) := by
          congr 1
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]
      _ = ENNReal.ofReal ((n : ℝ) + 1) * ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal ((n : ℝ) + 1) * volume (G n) := by
          gcongr
          exact (hr_spec n).2.1
      _ = ∫⁻ _ in G n, ENNReal.ofReal ((n : ℝ) + 1) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in G n, ‖g x‖ₑ := setLIntegral_mono' (hG_meas n) hpt
  have hLIntegral_top : (∫⁻ x in U, ‖g x‖ₑ) = ∞ := by
    rw [lintegral_iUnion hG_meas hG_disj]
    exact top_unique (hHarmonic_top ▸ tsum_le_tsum hTerm_ge)
  exact hInt_g.2.ne hLIntegral_top

/-- Measurable-set specialization of `MemFiniteMeasureIntegrableOn.memSuperlevelFiniteOn`. -/
theorem MemFiniteMeasureIntegrableOn.memSuperlevelFiniteOn_of_measurableSet
    {f : ℝ → E} {S : Set ℝ}
    (hS : MeasurableSet S) (hf : MemFiniteMeasureIntegrableOn f S volume) :
    MemSuperlevelFiniteOn f S volume :=
  hf.memSuperlevelFiniteOn hS.nullMeasurableSet

/-- Whole-line specialization of `MemFiniteMeasureIntegrableOn.memSuperlevelFiniteOn`:
$L^1_G(\mathbb{R}) \subseteq L^1_H(\mathbb{R})$. -/
theorem MemFiniteMeasureIntegrableOn.memSuperlevelFiniteOn_univ
    {f : ℝ → E} (hf : MemFiniteMeasureIntegrableOn f univ volume) :
    MemSuperlevelFiniteOn f univ volume :=
  hf.memSuperlevelFiniteOn_of_measurableSet MeasurableSet.univ

/-- **Characterization $L^1_G(S) = L^1(S) + L^\infty(S)$**: on a Borel-measurable subset
$S \subseteq \mathbb{R}$, a function $f \colon \mathbb{R} \to E$ belongs to $L^1_G(S)$ with respect
to Lebesgue measure if and only if $f$ decomposes almost everywhere on $S$ as $g + h$ with
$g \in L^1(S)$ and $h \in L^\infty(S)$. -/
theorem memFiniteMeasureIntegrableOn_iff_exists_integrableOn_add_memLp_top
    {f : ℝ → E} {S : Set ℝ} (hS : MeasurableSet S) :
    MemFiniteMeasureIntegrableOn f S volume ↔
      ∃ g h : ℝ → E,
        IntegrableOn g S volume ∧ MemLp h ∞ (volume.restrict S) ∧
          f =ᵐ[volume.restrict S] g + h := by
  constructor
  · intro hf
    have hfH : MemSuperlevelFiniteOn f S volume := hf.memSuperlevelFiniteOn_of_measurableSet hS
    let f₀ : ℝ → E := hf.aestronglyMeasurable.mk f
    have hf₀_meas : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
    have hff₀_ae : f =ᵐ[volume.restrict S] f₀ := hf.aestronglyMeasurable.ae_eq_mk
    have hf₀G : MemFiniteMeasureIntegrableOn f₀ S volume := hf.congr_ae hff₀_ae
    have hf₀H : MemSuperlevelFiniteOn f₀ S volume :=
      hfH.congr_ae hS.nullMeasurableSet hff₀_ae
    rcases hf₀H.exists_superlevel_lt_top with ⟨M, hM_pos, hM_fin⟩
    let A : Set ℝ := {x ∈ S | M ≤ ‖f₀ x‖}
    have hA_meas : MeasurableSet A :=
      hS.inter (measurableSet_le measurable_const hf₀_meas.norm.measurable)
    have hAS : A ⊆ S := fun _ hx ↦ hx.1
    let g : ℝ → E := A.indicator f₀
    let h : ℝ → E := (S \ A).indicator f₀
    refine ⟨g, h, ?_, ?_, ?_⟩
    · have hIntA : IntegrableOn f₀ A volume := hf₀G.integrableOn hA_meas hAS hM_fin
      have hIntUniv : Integrable g volume := (integrable_indicator_iff hA_meas).mpr hIntA
      exact hIntUniv.integrableOn
    · have hh_meas : StronglyMeasurable h := hf₀_meas.indicator (hS.diff hA_meas)
      refine memLp_top_of_bound hh_meas.aestronglyMeasurable M (Eventually.of_forall fun x ↦ ?_)
      dsimp only [h]
      by_cases hx : x ∈ S \ A
      · rw [indicator_of_mem hx]
        have hnotA : x ∉ A := hx.2
        have hlt : ‖f₀ x‖ < M := lt_of_not_ge fun hge ↦ hnotA ⟨hx.1, hge⟩
        exact hlt.le
      · rw [indicator_of_notMem hx, norm_zero]
        exact hM_pos.le
    · refine hff₀_ae.trans (ae_restrict_of_forall_mem hS fun x hxS ↦ ?_)
      by_cases hxA : x ∈ A
      · have hxnot : x ∉ S \ A := fun hx ↦ hx.2 hxA
        simp [g, h, indicator_of_mem hxA, indicator_of_notMem hxnot]
      · have hxdiff : x ∈ S \ A := ⟨hxS, hxA⟩
        simp [g, h, indicator_of_notMem hxA, indicator_of_mem hxdiff]
  · rintro ⟨g, h, hg, hh, hfg⟩
    exact (hg.memFiniteMeasureIntegrableOn.add hh.memFiniteMeasureIntegrableOn_top).congr_ae
      hfg.symm

end InclusionAndDecomposition

/-! ### 3. Concrete Non-Vacuity and Separation Benchmarks -/

section Benchmarks

/-- The constant function `1` on `ℝ` belongs to $L^1_G(\mathbb{R})$ while failing to be integrable
on `ℝ` (`1 ∈ L^1_G(ℝ) \ L^1(ℝ)`). -/
theorem memFiniteMeasureIntegrableOn_one_univ_and_not_integrable :
    MemFiniteMeasureIntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) univ volume ∧
      ¬ Integrable (fun _ : ℝ ↦ (1 : ℝ)) volume := by
  refine ⟨memFiniteMeasureIntegrableOn_const 1 univ volume, fun hInt ↦ ?_⟩
  have htop : (∫⁻ _ : ℝ, ‖(1 : ℝ)‖ₑ ∂volume) = ∞ := by
    simp [lintegral_const]
  exact hInt.2.ne htop

/-- The identity function `x ↦ x` on `ℝ` does not belong to the superlevel-finite space
$L^1_H(\mathbb{R})$. -/
theorem not_memSuperlevelFiniteOn_id_univ :
    ¬ MemSuperlevelFiniteOn (fun x : ℝ ↦ x) univ volume := by
  rintro ⟨_, M, hM_pos, hfin⟩
  have hsub : Ici M ⊆ {x ∈ (univ : Set ℝ) | M ≤ ‖x‖} := by
    intro x hx
    refine ⟨trivial, ?_⟩
    rw [Real.norm_eq_abs]
    exact hx.trans (le_abs_self x)
  have hinf : volume {x ∈ (univ : Set ℝ) | M ≤ ‖x‖} = ∞ :=
    top_unique (Real.volume_Ici (a := M) ▸ measure_mono hsub)
  exact hfin.ne hinf

/-- The identity function `x ↦ x` on `ℝ` is locally integrable on `ℝ` yet does not belong to
$L^1_G(\mathbb{R})$ (`id ∈ L^1_{\mathrm{loc}}(ℝ) \ L^1_G(ℝ)`). -/
theorem not_memFiniteMeasureIntegrableOn_id_univ :
    ¬ MemFiniteMeasureIntegrableOn (fun x : ℝ ↦ x) univ volume := fun hf ↦
  not_memSuperlevelFiniteOn_id_univ hf.memSuperlevelFiniteOn_univ

/-- The indicator `(Ioo (0 : ℝ) 1).indicator (fun t ↦ t⁻¹)` belongs to
$L^1_H(\mathbb{R}) \setminus L^1_G(\mathbb{R})$, demonstrating strictness of the inclusion
$L^1_G(\mathbb{R}) \subsetneq L^1_H(\mathbb{R})$. -/
theorem memSuperlevelFiniteOn_inv_indicator_Ioo_and_not_memFiniteMeasureIntegrableOn :
    MemSuperlevelFiniteOn ((Ioo (0 : ℝ) 1).indicator fun x : ℝ ↦ x⁻¹) univ volume ∧
      ¬ MemFiniteMeasureIntegrableOn ((Ioo (0 : ℝ) 1).indicator fun x : ℝ ↦ x⁻¹) univ volume := by
  let f : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator fun x ↦ x⁻¹
  have hf_meas : Measurable f := measurable_inv.indicator measurableSet_Ioo
  refine ⟨⟨hf_meas.aestronglyMeasurable, 1, one_pos, ?_⟩, fun hfG ↦ ?_⟩
  · have hsub : {x ∈ (univ : Set ℝ) | 1 ≤ ‖f x‖} ⊆ Ioo (0 : ℝ) 1 := by
      intro x ⟨_, hle⟩
      by_contra hx
      have h0 : f x = 0 := indicator_of_notMem hx _
      rw [h0, norm_zero] at hle
      linarith
    refine (measure_mono hsub).trans_lt ?_
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  · have hIoo_fin : volume (Ioo (0 : ℝ) 1) < ∞ := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    have hInt : IntegrableOn f (Ioo (0 : ℝ) 1) volume :=
      hfG.integrableOn measurableSet_Ioo (subset_univ _) hIoo_fin
    have hDisj :
        Pairwise (Disjoint on fun n : ℕ ↦ Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      have hij_le : ((i : ℝ) + 2) ≤ ((j : ℝ) + 1) := by
        have : i + 1 ≤ j := Nat.succ_le_of_lt hlt
        exact_mod_cast Nat.add_le_add_right this 1
      have hdiv : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) hij_le
      linarith [hx1.1, hx2.2]
    have hSub : (⋃ n : ℕ, Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) ⊆ Ioo (0 : ℝ) 1 := by
      refine iUnion_subset fun n x hx ↦ ⟨?_, ?_⟩
      · exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2)).trans hx.1
      · refine hx.2.trans_le ?_
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hMeasI : ∀ n : ℕ, MeasurableSet (Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) :=
      fun _ ↦ measurableSet_Ioo
    have hTerm : ∀ n : ℕ,
        ENNReal.ofReal (1 / ((n : ℝ) + 2)) ≤
          ∫⁻ x in Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)), ‖f x‖ₑ := by
      intro n
      have hpt : ∀ x ∈ Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)),
          ENNReal.ofReal ((n : ℝ) + 1) ≤ ‖f x‖ₑ := by
        intro x hx
        have hxIoo : x ∈ Ioo (0 : ℝ) 1 := hSub (mem_iUnion.mpr ⟨n, hx⟩)
        have hfx : f x = x⁻¹ := indicator_of_mem hxIoo _
        rw [← ofReal_norm, hfx, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxIoo.1)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle := one_div_le_one_div_of_le hxIoo.1 hx.2.le
        simpa [one_div] using hle
      calc
        ENNReal.ofReal (1 / ((n : ℝ) + 2))
          = ENNReal.ofReal (((n : ℝ) + 1) *
              (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) := by
            congr 1
            have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
            have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
            field_simp [h1, h2]
            ring
        _ = ENNReal.ofReal ((n : ℝ) + 1) *
              ENNReal.ofReal (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) :=
            ENNReal.ofReal_mul (by positivity)
        _ = ∫⁻ _ in Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)),
              ENNReal.ofReal ((n : ℝ) + 1) := by
            rw [setLIntegral_const, Real.volume_Ioo]
        _ ≤ ∫⁻ x in Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)), ‖f x‖ₑ :=
            setLIntegral_mono' (hMeasI n) hpt
    have hDiv : (∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 2))) = ∞ := by
      rw [ENNReal.tsum_eq_iSup_nat, eq_top_iff]
      have hShift :
          Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 2))) atTop atTop := by
        have h1 := Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat 1)
        have h2 : Tendsto (fun N : ℕ ↦ (∑ i ∈ Finset.range (N + 1), (1 / ((i : ℝ) + 1))) + (-1))
            atTop atTop := tendsto_atTop_add_const_right atTop (-1 : ℝ) h1
        refine h2.congr fun N ↦ ?_
        rw [Finset.sum_range_succ']
        have hsum_eq :
            (∑ i ∈ Finset.range N, (1 : ℝ) / (((i + 1 : ℕ) : ℝ) + 1)) =
              ∑ i ∈ Finset.range N, 1 / ((i : ℝ) + 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          push_cast
          ring
        rw [hsum_eq]
        norm_num
      have hTend :
          Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, ENNReal.ofReal (1 / ((i : ℝ) + 2)))
            atTop (𝓝 ∞) :=
        (ENNReal.tendsto_ofReal_atTop.comp hShift).congr fun N ↦
          ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity
      exact le_of_tendsto' hTend fun N ↦
        le_iSup (fun k : ℕ ↦ ∑ i ∈ Finset.range k, ENNReal.ofReal (1 / ((i : ℝ) + 2))) N
    have hTop : (∫⁻ x in Ioo (0 : ℝ) 1, ‖f x‖ₑ) = ∞ := by
      refine top_unique ?_
      calc
        ∞ = ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 2)) := hDiv.symm
        _ ≤ ∑' n : ℕ, ∫⁻ x in Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)), ‖f x‖ₑ :=
            tsum_le_tsum hTerm
        _ = ∫⁻ x in ⋃ n : ℕ, Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)), ‖f x‖ₑ :=
            (lintegral_iUnion hMeasI hDisj _).symm
        _ ≤ ∫⁻ x in Ioo (0 : ℝ) 1, ‖f x‖ₑ := lintegral_mono_set hSub
    exact hInt.2.ne hTop

end Benchmarks

end MeasureTheory
