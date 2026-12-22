module

public import PaperLib.Statistics.TimeSeries.MixingMoments
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Volkonskii–Rozanov $\beta$-Mixing Coefficients and Countable-Partition Formulas

This module develops the Volkonskii–Rozanov absolute regularity ($\beta$-mixing) coefficient
between sub-$\sigma$-algebras and along two-sided ($\mathbb{Z}$-indexed) and one-sided
($\mathbb{N}$-indexed) discrete-time stochastic processes, establishing its basic order/symmetry
API, quantitative comparison $\alpha \le \beta \le 1$, independence characterization, total
variation distance representation, Bradley's countable and finite atomic partition formulas,
pushforward invariance, and separation witnesses on `Bool`.

## Main declarations

- `ProbabilityTheory.betaMixing`: Volkonskii–Rozanov $\beta$-mixing coefficient between two
  sub-$\sigma$-algebras `mA` and `mB` on `Ω` with respect to `μ`.
- `ProbabilityTheory.betaMixing_comm`, `ProbabilityTheory.betaMixing_mono`,
  `ProbabilityTheory.alphaMixing_le_betaMixing`, `ProbabilityTheory.betaMixing_le_one`,
  `ProbabilityTheory.betaMixing_eq_zero_iff_indep`: symmetry, monotonicity, comparison with
  $\alpha$-mixing, universal upper bound, and independence characterization.
- `ProbabilityTheory.betaMixing_eq_half_tvDist`: total-variation representation
  $\beta(\mathcal{A}, \mathcal{B}; \mu) = \tfrac{1}{2}\,d_{\mathrm{TV}}(P_{\Delta},
  P_{\mathcal{A}} \otimes P_{\mathcal{B}})$.
- `ProbabilityTheory.betaMixing_comap_top_eq_tsum`,
  `ProbabilityTheory.betaMixing_comap_top_eq_sum`, `ProbabilityTheory.betaMixing_comap_eq_tsum`,
  `ProbabilityTheory.betaMixing_comap_eq_sum`: Bradley's countable and finite partition formulas.
- `ProbabilityTheory.betaMixing_comap_eq`: pushforward invariance along almost-everywhere
  measurable maps.
- `ProbabilityTheory.processBetaMixing`, `ProbabilityTheory.natProcessBetaMixing`: two-sided
  and one-sided lag-$k$ process $\beta$-mixing coefficients with full API and independence
  vanishing `ProbabilityTheory.natProcessBetaMixing_eq_zero_of_iIndepFun`.
- `ProbabilityTheory.betaMixing_top_bool`, `ProbabilityTheory.betaMixing_top_top_fairCoinBool`,
  `ProbabilityTheory.betaMixing_top_top_biasedQuarterBool`,
  `ProbabilityTheory.exists_nontrivial_betaMixing_witness`: exact evaluation and strict separation
  $\alpha < \beta = 1 / 2$ on `Bool`.

## References

* Azadeh Khaleghi, Gábor Lugosi, *Inferring the mixing properties of an ergodic process*,
  arXiv:2106.07054 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open PaperLib.ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Sub-σ-algebra $\beta$-mixing coefficient and basic API -/

section SigmaAlgebraBetaMixing

/-- Volkonskii–Rozanov absolute regularity ($\beta$-) mixing coefficient between two measurable
space structures `mA` and `mB` on `Ω` with respect to a measure `μ`:
$\beta(\mathcal{A}, \mathcal{B}; \mu) = \sup_{W \in \mathcal{A} \otimes \mathcal{B}}
|(\Delta_* \mu)(W) - (\mu|_{\mathcal{A}} \otimes \mu|_{\mathcal{B}})(W)|$. -/
noncomputable def betaMixing {Ω : Type*} (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) : ℝ :=
  sSup {r : ℝ | ∃ W : Set (Ω × Ω), MeasurableSet[mA.prod mB] W ∧
    r = |(@Measure.map Ω (Ω × Ω) _ (mA.prod mB) (fun ω ↦ (ω, ω)) μ).real W -
      (@Measure.prod Ω Ω mA mB (@Measure.map Ω Ω _ mA id μ)
        (@Measure.map Ω Ω _ mB id μ)).real W|}

/-- Definitional equality for `betaMixing`. -/
lemma betaMixing_def {Ω : Type*} (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) :
    betaMixing mA mB μ =
      sSup {r : ℝ | ∃ W : Set (Ω × Ω), MeasurableSet[mA.prod mB] W ∧
        r = |(@Measure.map Ω (Ω × Ω) _ (mA.prod mB) (fun ω ↦ (ω, ω)) μ).real W -
          (@Measure.prod Ω Ω mA mB (@Measure.map Ω Ω _ mA id μ)
            (@Measure.map Ω Ω _ mB id μ)).real W|} :=
  rfl

end SigmaAlgebraBetaMixing

section SigmaAlgebraBetaMixingBasic

variable {Ω : Type*}

/-- The defining set of `betaMixing mA mB μ` is nonempty, witnessed by `W = ∅`. -/
lemma nonempty_betaMixing_set (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) :
    {r : ℝ | ∃ W : Set (Ω × Ω), MeasurableSet[mA.prod mB] W ∧
      r = |(@Measure.map Ω (Ω × Ω) _ (mA.prod mB) (fun ω ↦ (ω, ω)) μ).real W -
        (@Measure.prod Ω Ω mA mB (@Measure.map Ω Ω _ mA id μ)
          (@Measure.map Ω Ω _ mB id μ)).real W|}.Nonempty :=
  ⟨0, ∅, @MeasurableSet.empty (Ω × Ω) (mA.prod mB), by simp⟩

private lemma map_real_univ_le {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (f : Ω → β) (μ : Measure Ω) [IsFiniteMeasure μ] :
    (Measure.map f μ).real Set.univ ≤ μ.real Set.univ + 1 := by
  classical
  by_cases hf : AEMeasurable f μ
  · rw [Measure.real, Measure.map_apply_of_aemeasurable hf .univ, Set.preimage_univ]
    exact le_add_of_nonneg_right zero_le_one
  · obtain rfl | hμ := eq_or_ne μ 0
    · simp
    · rw [Measure.real, Measure.map_of_not_aemeasurable_of_ne_zero hf hμ, measure_univ,
        ENNReal.toReal_one]
      linarith [measureReal_nonneg (μ := μ) (s := Set.univ)]

private lemma measureReal_le_univ_of_isFinite {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsFiniteMeasure ρ] (W : Set α) :
    ρ.real W ≤ ρ.real Set.univ :=
  measureReal_mono (Set.subset_univ W)

private lemma prod_measureReal_le_univ_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ₁ : Measure α) (ρ₂ : Measure β) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (W : Set (α × β)) :
    (ρ₁.prod ρ₂).real W ≤ ρ₁.real Set.univ * ρ₂.real Set.univ := by
  refine (measureReal_mono (Set.subset_univ W)).trans ?_
  rw [← Set.univ_prod_univ, measureReal_prod_prod]

private lemma abs_diag_sub_prod_le_univ
    (mA mB : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (W : Set (Ω × Ω)) :
    |(@Measure.map Ω (Ω × Ω) mΩ (mA.prod mB) (fun ω ↦ (ω, ω)) μ).real W -
      (@Measure.prod Ω Ω mA mB (@Measure.map Ω Ω mΩ mA id μ)
        (@Measure.map Ω Ω mΩ mB id μ)).real W| ≤
      (μ.real Set.univ + 1) + (μ.real Set.univ + 1) * (μ.real Set.univ + 1) := by
  set ν₁ := @Measure.map Ω (Ω × Ω) mΩ (mA.prod mB) (fun ω ↦ (ω, ω)) μ
  set ν₂ := @Measure.prod Ω Ω mA mB (@Measure.map Ω Ω mΩ mA id μ) (@Measure.map Ω Ω mΩ mB id μ)
  have h1 : ν₁.real W ≤ μ.real Set.univ + 1 :=
    (@measureReal_le_univ_of_isFinite (Ω × Ω) (mA.prod mB) ν₁ _ W).trans
      (@map_real_univ_le Ω (Ω × Ω) mΩ (mA.prod mB) (fun ω ↦ (ω, ω)) μ _)
  have h2 : ν₂.real W ≤ (μ.real Set.univ + 1) * (μ.real Set.univ + 1) := by
    refine (@prod_measureReal_le_univ_mul Ω Ω mA mB _ _ _ _ W).trans ?_
    exact mul_le_mul (@map_real_univ_le Ω Ω mΩ mA id μ _)
      (@map_real_univ_le Ω Ω mΩ mB id μ _) measureReal_nonneg (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
  exact add_le_add h1 h2

/-- Under a finite measure `μ`, the defining set of `betaMixing mA mB μ` is bounded above. -/
lemma bddAbove_betaMixing_set (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] :
    BddAbove {r : ℝ | ∃ W : Set (Ω × Ω), MeasurableSet[mA.prod mB] W ∧
      r = |(@Measure.map Ω (Ω × Ω) _ (mA.prod mB) (fun ω ↦ (ω, ω)) μ).real W -
        (@Measure.prod Ω Ω mA mB (@Measure.map Ω Ω _ mA id μ)
          (@Measure.map Ω Ω _ mB id μ)).real W|} :=
  ⟨(μ.real Set.univ + 1) + (μ.real Set.univ + 1) * (μ.real Set.univ + 1),
    fun _ ⟨W, _, hr⟩ ↦ hr ▸ abs_diag_sub_prod_le_univ mA mB μ W⟩

/-- Pointwise upper bound on product-event discrepancies by `betaMixing mA mB μ`. -/
lemma le_betaMixing {mA mB : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {W : Set (Ω × Ω)} (hW : MeasurableSet[mA.prod mB] W) :
    |(@Measure.map Ω (Ω × Ω) _ (mA.prod mB) (fun ω ↦ (ω, ω)) μ).real W -
      (@Measure.prod Ω Ω mA mB (@Measure.map Ω Ω _ mA id μ)
        (@Measure.map Ω Ω _ mB id μ)).real W| ≤ betaMixing mA mB μ :=
  le_csSup (bddAbove_betaMixing_set mA mB μ) ⟨W, hW, rfl⟩

/-- Least-upper-bound characterization of `betaMixing mA mB μ ≤ c` for a finite measure `μ`. -/
lemma betaMixing_le_iff {mA mB : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {c : ℝ} :
    betaMixing mA mB μ ≤ c ↔
      ∀ W : Set (Ω × Ω), MeasurableSet[mA.prod mB] W →
        |(@Measure.map Ω (Ω × Ω) _ (mA.prod mB) (fun ω ↦ (ω, ω)) μ).real W -
          (@Measure.prod Ω Ω mA mB (@Measure.map Ω Ω _ mA id μ)
            (@Measure.map Ω Ω _ mB id μ)).real W| ≤ c := by
  rw [betaMixing_def, csSup_le_iff (bddAbove_betaMixing_set mA mB μ)
    (nonempty_betaMixing_set mA mB μ)]
  exact ⟨fun h W hW ↦ h _ ⟨W, hW, rfl⟩, fun h _ ⟨W, hW, hr⟩ ↦ hr ▸ h W hW⟩

/-- `betaMixing mA mB 0` with respect to the zero measure vanishes. -/
@[simp, grind =]
lemma betaMixing_zero_measure (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] :
    betaMixing mA mB (0 : Measure Ω) = 0 := by
  refine le_antisymm (betaMixing_le_iff.mpr fun W _ ↦ ?_) ?_
  · simp
  · exact Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _

end SigmaAlgebraBetaMixingBasic

/-! ### Total variation characterization, ordering, bounds, and independence -/

section TotalVariationAndOrdering

variable {Ω : Type*}

private lemma sSup_abs_measureReal_sub_eq_half_tvDist {α : Type*} [MeasurableSpace α]
    (ν₁ ν₂ : Measure α) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    sSup {r : ℝ | ∃ W : Set α, MeasurableSet W ∧ r = |ν₁.real W - ν₂.real W|} =
      (1 / 2) * tvDist ν₁ ν₂ := by
  have hS_ne : {r : ℝ | ∃ W : Set α, MeasurableSet W ∧ r = |ν₁.real W - ν₂.real W|}.Nonempty :=
    ⟨0, ∅, MeasurableSet.empty, by simp⟩
  have hS_bdd :
      BddAbove {r : ℝ | ∃ W : Set α, MeasurableSet W ∧ r = |ν₁.real W - ν₂.real W|} := by
    refine ⟨1, fun _ ⟨W, _, hr⟩ ↦ hr ▸ ?_⟩
    have h11 : ν₁.real W ≤ 1 := (measureReal_mono (Set.subset_univ W)).trans probReal_univ.le
    have h21 : ν₂.real W ≤ 1 := (measureReal_mono (Set.subset_univ W)).trans probReal_univ.le
    rw [abs_le]
    constructor <;> linarith [measureReal_nonneg (μ := ν₁) (s := W),
      measureReal_nonneg (μ := ν₂) (s := W)]
  have huniv : ν₁ Set.univ = ν₂ Set.univ := by simp
  apply le_antisymm
  · rw [csSup_le_iff hS_bdd hS_ne]
    rintro _ ⟨W, hW, rfl⟩
    have htv := (etvDist_le_two_mul_iff huniv (c := ENNReal.ofReal ((1 / 2) * tvDist ν₁ ν₂))).mp
      (by rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
        show (2 : ℝ) * ((1 / 2) * tvDist ν₁ ν₂) = tvDist ν₁ ν₂ by ring, ofReal_tvDist])
    have htv_nn : 0 ≤ (1 / 2) * tvDist ν₁ ν₂ := mul_nonneg (by norm_num) tvDist_nonneg
    have htoReal : ∀ {s : Set α}, ν₁ s ≤ ν₂ s + ENNReal.ofReal ((1 / 2) * tvDist ν₁ ν₂) →
        ν₁.real s - ν₂.real s ≤ (1 / 2) * tvDist ν₁ ν₂ := fun {s} hs ↦ by
      have hm := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hs
      rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal htv_nn] at hm
      change ν₁.real s ≤ ν₂.real s + 1 / 2 * tvDist ν₁ ν₂ at hm; linarith
    refine abs_sub_le_iff.mpr ⟨htoReal (htv W hW), ?_⟩
    have hsub := htoReal (htv Wᶜ hW.compl)
    rwa [probReal_compl_eq_one_sub hW, probReal_compl_eq_one_sub hW,
      show (1 - ν₁.real W) - (1 - ν₂.real W) = ν₂.real W - ν₁.real W by ring] at hsub
  · set M := sSup {r : ℝ | ∃ W : Set α, MeasurableSet W ∧ r = |ν₁.real W - ν₂.real W|}
    have hM_nn : 0 ≤ M := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
    have hetv : etvDist ν₁ ν₂ ≤ 2 * ENNReal.ofReal M := by
      refine (etvDist_le_two_mul_iff huniv).mpr fun W hW ↦ ?_
      have hof := ENNReal.ofReal_le_ofReal (show ν₁.real W ≤ ν₂.real W + M by
        linarith [(abs_le.mp (le_csSup hS_bdd ⟨W, hW, rfl⟩)).2])
      rwa [ofReal_measureReal, ENNReal.ofReal_add measureReal_nonneg hM_nn,
        ofReal_measureReal] at hof
    have htv := ENNReal.toReal_mono (by finiteness) hetv
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hM_nn] at htv
    change tvDist ν₁ ν₂ ≤ 2 * M at htv; linarith

private lemma tvDist_le_two {α : Type*} [MeasurableSpace α]
    (ν₁ ν₂ : Measure α) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    tvDist ν₁ ν₂ ≤ 2 := by
  have h := ENNReal.toReal_mono (by finiteness) (etvDist_le_add (μ := ν₁) (ν := ν₂))
  rw [measure_univ, measure_univ, ← two_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_one, mul_one] at h; exact h

/-- Total-variation characterization of `betaMixing`: on any probability space,
$\beta(\mathcal{A}, \mathcal{B}; \mu) = \frac{1}{2}\,
d_{\mathrm{TV}}(\Delta_*\mu,\, \mu|_{\mathcal{A}} \otimes \mu|_{\mathcal{B}})$. -/
theorem betaMixing_eq_half_tvDist (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    betaMixing mA mB μ = (1 / 2) *
      @MeasureTheory.tvDist (Ω × Ω) (mA.prod mB)
        (@Measure.map Ω (Ω × Ω) _ (mA.prod mB) (fun ω ↦ (ω, ω)) μ)
        (@Measure.prod Ω Ω mA mB (@Measure.map Ω Ω _ mA id μ) (@Measure.map Ω Ω _ mB id μ)) :=
  @sSup_abs_measureReal_sub_eq_half_tvDist (Ω × Ω) (mA.prod mB)
    (@Measure.map Ω (Ω × Ω) _ (mA.prod mB) (fun ω ↦ (ω, ω)) μ)
    (@Measure.prod Ω Ω mA mB (@Measure.map Ω Ω _ mA id μ) (@Measure.map Ω Ω _ mB id μ)) _ _

/-- Nonnegativity of `betaMixing mA mB μ`. -/
theorem betaMixing_nonneg (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) :
    0 ≤ betaMixing mA mB μ :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Universal upper bound `betaMixing mA mB μ ≤ 1` on a probability space. -/
theorem betaMixing_le_one (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : betaMixing mA mB μ ≤ 1 := by
  rw [betaMixing_eq_half_tvDist]
  set ν₁ := @Measure.map Ω (Ω × Ω) _ (mA.prod mB) (fun ω ↦ (ω, ω)) μ
  set ν₂ := @Measure.prod Ω Ω mA mB (@Measure.map Ω Ω _ mA id μ) (@Measure.map Ω Ω _ mB id μ)
  have hle := @tvDist_le_two (Ω × Ω) (mA.prod mB) ν₁ ν₂ _ _
  linarith

private lemma betaMixing_le_univ_add (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    betaMixing mA mB μ ≤ (μ.real Set.univ + 1) + (μ.real Set.univ + 1) * (μ.real Set.univ + 1) :=
  betaMixing_le_iff.mpr fun W _ ↦ abs_diag_sub_prod_le_univ mA mB μ W

private lemma map_apply_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (μ.map f) s = μ (f ⁻¹' s) := Measure.map_apply hf hs

private lemma measureReal_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (μ.map f).real s = μ.real (f ⁻¹' s) := by
  simp only [Measure.real, Measure.map_apply hf hs]

private lemma map_map_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {g : β → γ} {f : α → β} (hg : Measurable g)
    (hf : Measurable f) : (μ.map f).map g = μ.map (g ∘ f) :=
  Measure.map_map hg hf

private lemma map_map_eq_of_aemeasurable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {g : β → γ} {f : α → β}
    (hg : AEMeasurable g (μ.map f)) (hf : AEMeasurable f μ) :
    (μ.map f).map g = μ.map (g ∘ f) :=
  AEMeasurable.map_map_of_aemeasurable hg hf

private lemma aemeasurable_of_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {μ : Measure α} (hf : Measurable f) : AEMeasurable f μ := hf.aemeasurable

private lemma aemeasurable_prodMk {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α → β} {g : α → γ} {μ : Measure α}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    AEMeasurable (fun x ↦ (f x, g x)) μ := hf.prodMk hg

private lemma prod_swap_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ₁ : Measure α) (ρ₂ : Measure β) [SFinite ρ₁] [SFinite ρ₂] :
    (ρ₁.prod ρ₂).map Prod.swap = ρ₂.prod ρ₁ := Measure.prod_swap

private lemma prod_apply_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ₁ : Measure α) (ρ₂ : Measure β) [SFinite ρ₂] (A : Set α) (B : Set β) :
    (ρ₁.prod ρ₂) (A ×ˢ B) = ρ₁ A * ρ₂ B := Measure.prod_prod A B

private lemma prod_real_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ₁ : Measure α) (ρ₂ : Measure β) [SFinite ρ₂] (A : Set α) (B : Set β) :
    (ρ₁.prod ρ₂).real (A ×ˢ B) = ρ₁.real A * ρ₂.real B := measureReal_prod_prod A B

private lemma measurableSet_prod_of {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet (A ×ˢ B) := hA.prod hB

private lemma measurable_swap_of {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    Measurable (Prod.swap : α × β → β × α) := measurable_swap

section SubSigmaOrdering

variable {mA mB mA₁ mA₂ mB₁ mB₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

private lemma diag_measurable {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) :
    @Measurable Ω (Ω × Ω) mΩ (m₁.prod m₂) (fun ω ↦ (ω, ω)) :=
  (measurable_id'' hm₁).prodMk (measurable_id'' hm₂)

private lemma betaMixing_comm_le [IsFiniteMeasure μ] (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) :
    betaMixing mA mB μ ≤ betaMixing mB mA μ := by
  rw [betaMixing_le_iff]
  intro W hW
  set ν₁ := @Measure.map Ω (Ω × Ω) mΩ (mA.prod mB) (fun ω ↦ (ω, ω)) μ
  set ν₂ := @Measure.prod Ω Ω mA mB (@Measure.map Ω Ω mΩ mA id μ) (@Measure.map Ω Ω mΩ mB id μ)
  set ν₁' := @Measure.map Ω (Ω × Ω) mΩ (mB.prod mA) (fun ω ↦ (ω, ω)) μ
  set ν₂' := @Measure.prod Ω Ω mB mA (@Measure.map Ω Ω mΩ mB id μ) (@Measure.map Ω Ω mΩ mA id μ)
  have hswap₁ : @Measure.map (Ω × Ω) (Ω × Ω) (mA.prod mB) (mB.prod mA) Prod.swap ν₁ = ν₁' := by
    rw [@map_map_eq Ω (Ω × Ω) (Ω × Ω) mΩ (mA.prod mB) (mB.prod mA) μ Prod.swap
      (fun ω ↦ (ω, ω)) (@measurable_swap_of Ω Ω mA mB) (diag_measurable hmA hmB)]
    rfl
  have hswap₂ : @Measure.map (Ω × Ω) (Ω × Ω) (mA.prod mB) (mB.prod mA) Prod.swap ν₂ = ν₂' :=
    @prod_swap_eq Ω Ω mA mB (@Measure.map Ω Ω mΩ mA id μ) (@Measure.map Ω Ω mΩ mB id μ) _ _
  have hW' : MeasurableSet[mB.prod mA] (Prod.swap ⁻¹' W) := (@measurable_swap_of Ω Ω mB mA) hW
  have hinv : Prod.swap ⁻¹' (Prod.swap ⁻¹' W) = W := by ext ⟨a, b⟩; simp
  have heq₁ : ν₁'.real (Prod.swap ⁻¹' W) = ν₁.real W := by
    rw [← hswap₁, @measureReal_map_eq (Ω × Ω) (Ω × Ω) (mA.prod mB) (mB.prod mA) ν₁ Prod.swap
      (@measurable_swap_of Ω Ω mA mB) (Prod.swap ⁻¹' W) hW', hinv]
  have heq₂ : ν₂'.real (Prod.swap ⁻¹' W) = ν₂.real W := by
    rw [← hswap₂, @measureReal_map_eq (Ω × Ω) (Ω × Ω) (mA.prod mB) (mB.prod mA) ν₂ Prod.swap
      (@measurable_swap_of Ω Ω mA mB) (Prod.swap ⁻¹' W) hW', hinv]
  rw [← heq₁, ← heq₂]
  exact le_betaMixing (μ := μ) hW'

/-- Symmetry of `betaMixing` in its two sub-$\sigma$-algebra arguments. -/
theorem betaMixing_comm [IsFiniteMeasure μ] (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) :
    betaMixing mA mB μ = betaMixing mB mA μ :=
  le_antisymm (betaMixing_comm_le hmA hmB) (betaMixing_comm_le hmB hmA)

/-- Monotonicity of `betaMixing` with respect to coarsening/refining sub-$\sigma$-algebras. -/
theorem betaMixing_mono [IsFiniteMeasure μ] (hmA₂ : mA₂ ≤ mΩ) (hmB₂ : mB₂ ≤ mΩ)
    (hA : mA₁ ≤ mA₂) (hB : mB₁ ≤ mB₂) :
    betaMixing mA₁ mB₁ μ ≤ betaMixing mA₂ mB₂ μ := by
  rw [betaMixing_le_iff]
  intro W hW
  have hmA₁ : mA₁ ≤ mΩ := hA.trans hmA₂
  have hmB₁ : mB₁ ≤ mΩ := hB.trans hmB₂
  have hprod_le : mA₁.prod mB₁ ≤ mA₂.prod mB₂ := MeasurableSpace.prod_mono hA hB
  have hW₂ : MeasurableSet[mA₂.prod mB₂] W := hprod_le W hW
  set ν₁₁ := @Measure.map Ω (Ω × Ω) mΩ (mA₁.prod mB₁) (fun ω ↦ (ω, ω)) μ
  set ν₁₂ := @Measure.map Ω (Ω × Ω) mΩ (mA₂.prod mB₂) (fun ω ↦ (ω, ω)) μ
  set ν₂₁ := @Measure.prod Ω Ω mA₁ mB₁ (@Measure.map Ω Ω mΩ mA₁ id μ) (@Measure.map Ω Ω mΩ mB₁ id μ)
  set ν₂₂ := @Measure.prod Ω Ω mA₂ mB₂ (@Measure.map Ω Ω mΩ mA₂ id μ) (@Measure.map Ω Ω mΩ mB₂ id μ)
  have hdiag : ν₁₁.real W = ν₁₂.real W := by
    dsimp only [ν₁₁, ν₁₂]
    rw [@measureReal_map_eq Ω (Ω × Ω) mΩ (mA₁.prod mB₁) μ (fun ω ↦ (ω, ω))
        (diag_measurable hmA₁ hmB₁) W hW,
      @measureReal_map_eq Ω (Ω × Ω) mΩ (mA₂.prod mB₂) μ (fun ω ↦ (ω, ω))
        (diag_measurable hmA₂ hmB₂) W hW₂]
  have htrim : ν₂₂.trim hprod_le = ν₂₁ := by
    refine @Measure.ext_prod Ω Ω mA₁ mB₁ (ν₂₂.trim hprod_le) ν₂₁ _ fun {A B} hA₁ hB₁ ↦ ?_
    rw [trim_measurableSet_eq hprod_le (@measurableSet_prod_of Ω Ω mA₁ mB₁ A B hA₁ hB₁)]
    simp only [ν₂₂, ν₂₁]
    rw [@prod_apply_eq Ω Ω mA₂ mB₂ _ _ _ A B, @prod_apply_eq Ω Ω mA₁ mB₁ _ _ _ A B,
      @map_apply_eq Ω Ω mΩ mA₂ μ id (measurable_id'' hmA₂) A (hA A hA₁),
      @map_apply_eq Ω Ω mΩ mB₂ μ id (measurable_id'' hmB₂) B (hB B hB₁),
      @map_apply_eq Ω Ω mΩ mA₁ μ id (measurable_id'' hmA₁) A hA₁,
      @map_apply_eq Ω Ω mΩ mB₁ μ id (measurable_id'' hmB₁) B hB₁]
  have hprod_eq : ν₂₁.real W = ν₂₂.real W := by
    rw [← htrim, Measure.real, Measure.real, trim_measurableSet_eq hprod_le hW]
  rw [hdiag, hprod_eq]
  exact le_betaMixing hW₂

/-- Quantitative comparison `alphaMixing mA mB μ ≤ betaMixing mA mB μ` for finite measures when
`mA ≤ mΩ` and `mB ≤ mΩ`. -/
theorem alphaMixing_le_betaMixing [IsFiniteMeasure μ] (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) :
    alphaMixing mA mB μ ≤ betaMixing mA mB μ := by
  rw [alphaMixing_le_iff]
  intro A B hA hB
  have hW : MeasurableSet[mA.prod mB] (A ×ˢ B) := @measurableSet_prod_of Ω Ω mA mB A B hA hB
  have hpre : (fun ω : Ω ↦ (ω, ω)) ⁻¹' (A ×ˢ B) = A ∩ B := by ext ω; simp
  have hdiag :
      (@Measure.map Ω (Ω × Ω) mΩ (mA.prod mB) (fun ω ↦ (ω, ω)) μ).real (A ×ˢ B) =
        μ.real (A ∩ B) := by
    rw [@measureReal_map_eq Ω (Ω × Ω) mΩ (mA.prod mB) μ (fun ω ↦ (ω, ω))
      (diag_measurable hmA hmB) (A ×ˢ B) hW, hpre]
  have hprod :
      (@Measure.prod Ω Ω mA mB (@Measure.map Ω Ω mΩ mA id μ) (@Measure.map Ω Ω mΩ mB id μ)).real
          (A ×ˢ B) =
        μ.real A * μ.real B := by
    rw [@prod_real_eq Ω Ω mA mB _ _ _ A B,
      @measureReal_map_eq Ω Ω mΩ mA μ id (measurable_id'' hmA) A hA,
      @measureReal_map_eq Ω Ω mΩ mB μ id (measurable_id'' hmB) B hB]
    rfl
  have hle := le_betaMixing (μ := μ) hW
  rwa [hdiag, hprod] at hle

/-- Absolute regularity coefficient vanishes if and only if `mA` and `mB` are independent under
probability measure `μ`, when `mA ≤ mΩ` and `mB ≤ mΩ`. -/
theorem betaMixing_eq_zero_iff_indep [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) :
    betaMixing mA mB μ = 0 ↔ Indep mA mB μ := by
  constructor
  · intro h0
    have hα : alphaMixing mA mB μ ≤ 0 := (alphaMixing_le_betaMixing hmA hmB).trans_eq h0
    exact alphaMixing_eq_zero_iff_indep.mp (le_antisymm hα (alphaMixing_nonneg mA mB μ))
  · intro hind
    have hind' := (Indep_iff mA mB μ).mp hind
    set ν₁ := @Measure.map Ω (Ω × Ω) mΩ (mA.prod mB) (fun ω ↦ (ω, ω)) μ
    set ν₂ := @Measure.prod Ω Ω mA mB (@Measure.map Ω Ω mΩ mA id μ) (@Measure.map Ω Ω mΩ mB id μ)
    have hmeq : ν₁ = ν₂ := by
      refine @Measure.ext_prod Ω Ω mA mB ν₁ ν₂ _ fun {A B} hA hB ↦ ?_
      have hAB : MeasurableSet[mA.prod mB] (A ×ˢ B) := @measurableSet_prod_of Ω Ω mA mB A B hA hB
      rw [@map_apply_eq Ω (Ω × Ω) mΩ (mA.prod mB) μ (fun ω ↦ (ω, ω))
          (diag_measurable hmA hmB) (A ×ˢ B) hAB,
        @prod_apply_eq Ω Ω mA mB _ _ _ A B,
        @map_apply_eq Ω Ω mΩ mA μ id (measurable_id'' hmA) A hA,
        @map_apply_eq Ω Ω mΩ mB μ id (measurable_id'' hmB) B hB]
      simpa [Set.preimage] using hind' A B hA hB
    refine le_antisymm (betaMixing_le_iff.mpr fun W _ ↦ ?_) (betaMixing_nonneg mA mB μ)
    change |ν₁.real W - ν₂.real W| ≤ 0
    rw [hmeq, sub_self, abs_zero]

end SubSigmaOrdering

/-- `betaMixing ⊥ mB μ` vanishes on a probability space when `mB ≤ mΩ`. -/
@[simp, grind =]
lemma betaMixing_bot_left (mB : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hmB : mB ≤ mΩ) :
    betaMixing ⊥ mB μ = 0 :=
  (betaMixing_eq_zero_iff_indep bot_le hmB).mpr (indep_bot_left mB)

/-- `betaMixing mA ⊥ μ` vanishes on a probability space when `mA ≤ mΩ`. -/
@[simp, grind =]
lemma betaMixing_bot_right (mA : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hmA : mA ≤ mΩ) :
    betaMixing mA ⊥ μ = 0 :=
  (betaMixing_eq_zero_iff_indep hmA bot_le).mpr (indep_bot_right mA)

end TotalVariationAndOrdering

/-! ### Pushforward invariance and atomic partition formulas -/

section PushforwardAndAtomic

private lemma aemeasurable_zero_measure_of {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) : AEMeasurable f (0 : Measure α) :=
  aemeasurable_zero_measure

private lemma aemeasurable_id_comap_of_aemeasurable {Ω E : Type*} {mA : MeasurableSpace E}
    [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E] {μ : Measure Ω} {f : Ω → E}
    (hf : AEMeasurable f μ) (hmA : mA ≤ mE) :
    @AEMeasurable Ω Ω (mA.comap f) mΩ id μ := by
  classical
  set M : Set Ω := toMeasurable μ {ω | f ω ≠ hf.mk f ω}
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM_zero : μ M = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hf.ae_eq_mk
  by_cases hMc : Mᶜ.Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hMc
    let g : Ω → Ω := fun ω ↦ if ω ∈ M then ω₀ else ω
    have hg_meas : @Measurable Ω Ω mΩ (mA.comap f) g := by
      refine @Measurable.of_comap_le Ω Ω mΩ _ g ?_
      rw [MeasurableSpace.comap_comp]
      have hcomp : f ∘ g = fun ω ↦ if ω ∈ M then hf.mk f ω₀ else hf.mk f ω := by
        ext ω
        by_cases hω : ω ∈ M
        · have hne : ¬ (f ω₀ ≠ hf.mk f ω₀) := fun h ↦ hω₀ (subset_toMeasurable _ _ h)
          simp [g, hω, not_not.mp hne]
        · have hne : ¬ (f ω ≠ hf.mk f ω) := fun h ↦ hω (subset_toMeasurable _ _ h)
          simp [g, hω, not_not.mp hne]
      rw [hcomp]
      exact ((measurable_id'' hmA).comp
        (Measurable.ite hM_meas measurable_const hf.measurable_mk)).comap_le
    have hg_ae : id =ᵐ[μ] g := by
      refine ae_iff.mpr (measure_mono_null (fun ω hω ↦ ?_) hM_zero)
      by_contra hM
      exact hω (by simp [g, hM])
    exact ⟨g, hg_meas, hg_ae⟩
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hMc
    have hμ0 : μ = 0 := by rw [← Measure.measure_univ_eq_zero, ← hMc]; exact hM_zero
    subst hμ0
    exact @aemeasurable_zero_measure_of Ω Ω mΩ (mA.comap f) id

/-- Pushforward invariance of `betaMixing` along an almost-everywhere measurable map `f : Ω → E`
with respect to sub-$\sigma$-algebras `mA, mB ≤ mE`. -/
theorem betaMixing_comap_eq {Ω E : Type*} {mA mB : MeasurableSpace E}
    [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → E} (hf : AEMeasurable f μ)
    (hmA : mA ≤ mE) (hmB : mB ≤ mE) :
    betaMixing (MeasurableSpace.comap f mA) (MeasurableSpace.comap f mB) μ =
      betaMixing mA mB (μ.map f) := by
  have hprod_comap :
      (mA.comap f).prod (mB.comap f) = (mA.prod mB).comap (Prod.map f f) := by
    simp only [MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
    rfl
  have hφ : @Measurable (Ω × Ω) (E × E) ((mA.comap f).prod (mB.comap f)) (mA.prod mB)
      (Prod.map f f) := by rw [hprod_comap]; exact comap_measurable (Prod.map f f)
  have hidA : @AEMeasurable Ω Ω (mA.comap f) mΩ id μ :=
    aemeasurable_id_comap_of_aemeasurable hf hmA
  have hidB : @AEMeasurable Ω Ω (mB.comap f) mΩ id μ :=
    aemeasurable_id_comap_of_aemeasurable hf hmB
  have hdiag_ae : @AEMeasurable Ω (Ω × Ω) ((mA.comap f).prod (mB.comap f)) mΩ
      (fun ω ↦ (ω, ω)) μ :=
    @aemeasurable_prodMk Ω Ω Ω mΩ (mA.comap f) (mB.comap f) id id μ hidA hidB
  set ν₁ := @Measure.map Ω (Ω × Ω) mΩ ((mA.comap f).prod (mB.comap f)) (fun ω ↦ (ω, ω)) μ
  set ν₂ := @Measure.prod Ω Ω (mA.comap f) (mB.comap f)
    (@Measure.map Ω Ω mΩ (mA.comap f) id μ) (@Measure.map Ω Ω mΩ (mB.comap f) id μ)
  set ρ₁ := @Measure.map E (E × E) mE (mA.prod mB) (fun y ↦ (y, y)) (μ.map f)
  set ρ₂ := @Measure.prod E E mA mB
    (@Measure.map E E mE mA id (μ.map f)) (@Measure.map E E mE mB id (μ.map f))
  have hmap₁ : @Measure.map (Ω × Ω) (E × E) ((mA.comap f).prod (mB.comap f)) (mA.prod mB)
      (Prod.map f f) ν₁ = ρ₁ := by
    rw [@map_map_eq_of_aemeasurable Ω (Ω × Ω) (E × E) mΩ ((mA.comap f).prod (mB.comap f))
        (mA.prod mB) μ (Prod.map f f) (fun ω ↦ (ω, ω))
        (@aemeasurable_of_measurable (Ω × Ω) (E × E) ((mA.comap f).prod (mB.comap f))
          (mA.prod mB) (Prod.map f f) ν₁ hφ) hdiag_ae]
    change @Measure.map Ω (E × E) mΩ (mA.prod mB) (fun ω ↦ (f ω, f ω)) μ = _
    have hy : @Measurable E (E × E) mE (mA.prod mB) (fun y ↦ (y, y)) :=
      (measurable_id'' hmA).prodMk (measurable_id'' hmB)
    exact (@map_map_eq_of_aemeasurable Ω E (E × E) mΩ mE (mA.prod mB) μ (fun y ↦ (y, y)) f
      (@aemeasurable_of_measurable E (E × E) mE (mA.prod mB) (fun y ↦ (y, y)) (μ.map f) hy)
      hf).symm
  have hmarg : ∀ {m : MeasurableSpace E} (hm : m ≤ mE)
      (hid : @AEMeasurable Ω Ω (m.comap f) mΩ id μ),
      @Measure.map Ω E (m.comap f) m f (@Measure.map Ω Ω mΩ (m.comap f) id μ) =
        @Measure.map E E mE m id (@Measure.map Ω E mΩ mE f μ) := fun {m} hm hid ↦ by
    rw [@map_map_eq_of_aemeasurable Ω Ω E mΩ (m.comap f) m μ f id
        (@aemeasurable_of_measurable Ω E (m.comap f) m f _ (@comap_measurable Ω E m f)) hid,
      @map_map_eq_of_aemeasurable Ω E E mΩ mE m μ id f
        (@aemeasurable_of_measurable E E mE m id (@Measure.map Ω E mΩ mE f μ)
          (measurable_id'' hm)) hf]
    rfl
  have hmap₂ : @Measure.map (Ω × Ω) (E × E) ((mA.comap f).prod (mB.comap f)) (mA.prod mB)
      (Prod.map f f) ν₂ = ρ₂ := by
    refine @Measure.ext_prod E E mA mB _ ρ₂ _ fun {A B} hA hB ↦ ?_
    have hAB : MeasurableSet[mA.prod mB] (A ×ˢ B) := @measurableSet_prod_of E E mA mB A B hA hB
    have hpre : Prod.map f f ⁻¹' (A ×ˢ B) = (f ⁻¹' A) ×ˢ (f ⁻¹' B) := by ext ⟨x, y⟩; simp
    rw [@map_apply_eq (Ω × Ω) (E × E) ((mA.comap f).prod (mB.comap f)) (mA.prod mB) ν₂
        (Prod.map f f) hφ (A ×ˢ B) hAB,
      hpre, @prod_apply_eq Ω Ω (mA.comap f) (mB.comap f) _ _ _ _ _,
      @prod_apply_eq E E mA mB _ _ _ A B, ← hmarg hmA hidA, ← hmarg hmB hidB,
      @map_apply_eq Ω E (mA.comap f) mA _ f (comap_measurable f) A hA,
      @map_apply_eq Ω E (mB.comap f) mB _ f (comap_measurable f) B hB]
  have hreal : ∀ W' : Set (E × E), MeasurableSet[mA.prod mB] W' →
      |ν₁.real (Prod.map f f ⁻¹' W') - ν₂.real (Prod.map f f ⁻¹' W')| =
        |ρ₁.real W' - ρ₂.real W'| := fun W' hW' ↦ by
    rw [← hmap₁, ← hmap₂,
      @measureReal_map_eq (Ω × Ω) (E × E) ((mA.comap f).prod (mB.comap f)) (mA.prod mB) ν₁
        (Prod.map f f) hφ W' hW',
      @measureReal_map_eq (Ω × Ω) (E × E) ((mA.comap f).prod (mB.comap f)) (mA.prod mB) ν₂
        (Prod.map f f) hφ W' hW']
  have hset :
      {r : ℝ | ∃ W : Set (Ω × Ω), MeasurableSet[(mA.comap f).prod (mB.comap f)] W ∧
        r = |ν₁.real W - ν₂.real W|} =
      {r : ℝ | ∃ W' : Set (E × E), MeasurableSet[mA.prod mB] W' ∧
        r = |ρ₁.real W' - ρ₂.real W'|} := by
    ext r
    refine ⟨?_, fun ⟨W', hW', hr⟩ ↦ hr ▸ ⟨Prod.map f f ⁻¹' W', hφ hW', (hreal W' hW').symm⟩⟩
    rintro ⟨W, hW, rfl⟩
    rw [hprod_comap] at hW
    obtain ⟨W', hW', rfl⟩ := hW
    exact ⟨W', hW', hreal W' hW'⟩
  rw [betaMixing_def, betaMixing_def]
  exact congrArg sSup hset

private lemma measurableSet_biUnion_of_countable {α β : Type*} [MeasurableSpace α]
    {f : β → Set α} {p : β → Prop} (hp : {b | p b}.Countable)
    (h : ∀ b, p b → MeasurableSet (f b)) :
    MeasurableSet (⋃ (b : β) (_ : p b), f b) := MeasurableSet.biUnion hp h

private lemma prod_top_eq_top_of_countable {ι κ : Type*} [Countable ι] [Countable κ] :
    @MeasurableSpace.prod ι κ ⊤ ⊤ = (⊤ : MeasurableSpace (ι × κ)) := by
  refine le_antisymm le_top fun S _ ↦ ?_
  have hS : S = ⋃ p ∈ S, ({p.1} ×ˢ {p.2} : Set (ι × κ)) := by ext ⟨i, j⟩; simp
  rw [hS]
  exact @measurableSet_biUnion_of_countable (ι × κ) (ι × κ) (@MeasurableSpace.prod ι κ ⊤ ⊤)
    (fun p ↦ ({p.1} ×ˢ {p.2} : Set (ι × κ))) (· ∈ S) (Set.to_countable S) fun p _ ↦
      @measurableSet_prod_of ι κ ⊤ ⊤ {p.1} {p.2} trivial trivial

/-- Countable atomic partition formula for `betaMixing`: for countable types `ι, κ` equipped with
the discrete $\sigma$-algebra `⊤` and measurable maps `f : Ω → ι`, `g : Ω → κ`,
$\beta(\sigma(f), \sigma(g); \mu) = \frac{1}{2} \sum_{(i, j) \in \iota \times \kappa}
|\mu(f^{-1}(i) \cap g^{-1}(j)) - \mu(f^{-1}(i))\mu(g^{-1}(j))|$. -/
theorem betaMixing_comap_top_eq_tsum {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω]
    [Countable ι] [Countable κ] {f : Ω → ι} {g : Ω → κ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hf : @Measurable Ω ι mΩ ⊤ f) (hg : @Measurable Ω κ mΩ ⊤ g) :
    betaMixing (MeasurableSpace.comap f ⊤) (MeasurableSpace.comap g ⊤) μ =
      (1 / 2) * ∑' p : ι × κ,
        |μ.real (f ⁻¹' {p.1} ∩ g ⁻¹' {p.2}) - μ.real (f ⁻¹' {p.1}) * μ.real (g ⁻¹' {p.2})| := by
  have hprod_comap :
      (MeasurableSpace.comap f ⊤).prod (MeasurableSpace.comap g ⊤) =
        @MeasurableSpace.comap (Ω × Ω) (ι × κ) (Prod.map f g) ⊤ := by
    simp only [MeasurableSpace.prod, MeasurableSpace.comap_comp]
    rw [← prod_top_eq_top_of_countable (ι := ι) (κ := κ)]
    simp only [MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
    rfl
  have hφ : @Measurable (Ω × Ω) (ι × κ) ((MeasurableSpace.comap f ⊤).prod
      (MeasurableSpace.comap g ⊤)) ⊤ (Prod.map f g) := by
    rw [hprod_comap]; exact comap_measurable (Prod.map f g)
  set ν₁ := @Measure.map Ω (Ω × Ω) mΩ ((MeasurableSpace.comap f ⊤).prod
    (MeasurableSpace.comap g ⊤)) (fun ω ↦ (ω, ω)) μ
  set ν₂ := @Measure.prod Ω Ω (MeasurableSpace.comap f ⊤) (MeasurableSpace.comap g ⊤)
    (@Measure.map Ω Ω mΩ (MeasurableSpace.comap f ⊤) id μ)
    (@Measure.map Ω Ω mΩ (MeasurableSpace.comap g ⊤) id μ)
  set ρ₁ := @Measure.map (Ω × Ω) (ι × κ) ((MeasurableSpace.comap f ⊤).prod
    (MeasurableSpace.comap g ⊤)) ⊤ (Prod.map f g) ν₁
  set ρ₂ := @Measure.map (Ω × Ω) (ι × κ) ((MeasurableSpace.comap f ⊤).prod
    (MeasurableSpace.comap g ⊤)) ⊤ (Prod.map f g) ν₂
  have hmap_real : ∀ S : Set (ι × κ),
      |ν₁.real (Prod.map f g ⁻¹' S) - ν₂.real (Prod.map f g ⁻¹' S)| =
        |ρ₁.real S - ρ₂.real S| := fun S ↦ by
    rw [@measureReal_map_eq (Ω × Ω) (ι × κ) ((MeasurableSpace.comap f ⊤).prod
          (MeasurableSpace.comap g ⊤)) ⊤ ν₁ (Prod.map f g) hφ S trivial,
      @measureReal_map_eq (Ω × Ω) (ι × κ) ((MeasurableSpace.comap f ⊤).prod
          (MeasurableSpace.comap g ⊤)) ⊤ ν₂ (Prod.map f g) hφ S trivial]
  have hset :
      {r : ℝ | ∃ W : Set (Ω × Ω),
        MeasurableSet[(MeasurableSpace.comap f ⊤).prod (MeasurableSpace.comap g ⊤)] W ∧
        r = |ν₁.real W - ν₂.real W|} =
      {r : ℝ | ∃ S : Set (ι × κ), @MeasurableSet (ι × κ) ⊤ S ∧ r = |ρ₁.real S - ρ₂.real S|} := by
    ext r
    refine ⟨?_, fun ⟨S, hS, hr⟩ ↦ hr ▸ ⟨Prod.map f g ⁻¹' S, hφ hS, (hmap_real S).symm⟩⟩
    rintro ⟨W, hW, rfl⟩
    rw [hprod_comap] at hW
    obtain ⟨S, -, rfl⟩ := hW
    exact ⟨S, trivial, hmap_real S⟩
  rw [betaMixing_def, hset, @sSup_abs_measureReal_sub_eq_half_tvDist (ι × κ) ⊤ ρ₁ ρ₂ _ _]
  rw [@tvDist_eq_tsum_abs_singleton (ι × κ) ⊤ _
    (@MeasurableSingletonClass.mk (ι × κ) ⊤ fun _ ↦ trivial) ρ₁ ρ₂ _ _]
  congr 1
  refine tsum_congr fun p ↦ ?_
  have hpre : Prod.map f g ⁻¹' {p} = (f ⁻¹' {p.1}) ×ˢ (g ⁻¹' {p.2}) := by
    ext ⟨ω₁, ω₂⟩; simp [Prod.ext_iff]
  have hpre2 : (fun ω : Ω ↦ (ω, ω)) ⁻¹' ((f ⁻¹' {p.1}) ×ˢ (g ⁻¹' {p.2})) =
      f ⁻¹' {p.1} ∩ g ⁻¹' {p.2} := by ext ω; simp
  have hf_le : MeasurableSpace.comap f ⊤ ≤ mΩ := hf.comap_le
  have hg_le : MeasurableSpace.comap g ⊤ ≤ mΩ := hg.comap_le
  have h1 : ρ₁.real {p} = μ.real (f ⁻¹' {p.1} ∩ g ⁻¹' {p.2}) := by
    rw [@measureReal_map_eq (Ω × Ω) (ι × κ) ((MeasurableSpace.comap f ⊤).prod
          (MeasurableSpace.comap g ⊤)) ⊤ ν₁ (Prod.map f g) hφ {p} trivial,
      @measureReal_map_eq Ω (Ω × Ω) mΩ ((MeasurableSpace.comap f ⊤).prod
        (MeasurableSpace.comap g ⊤)) μ (fun ω ↦ (ω, ω))
        (diag_measurable hf_le hg_le) _ (hφ trivial), hpre, hpre2]
  have h2 : ρ₂.real {p} = μ.real (f ⁻¹' {p.1}) * μ.real (g ⁻¹' {p.2}) := by
    rw [@measureReal_map_eq (Ω × Ω) (ι × κ) ((MeasurableSpace.comap f ⊤).prod
          (MeasurableSpace.comap g ⊤)) ⊤ ν₂ (Prod.map f g) hφ {p} trivial,
      hpre, @prod_real_eq Ω Ω (MeasurableSpace.comap f ⊤) (MeasurableSpace.comap g ⊤) _ _ _ _ _,
      @measureReal_map_eq Ω Ω mΩ (MeasurableSpace.comap f ⊤) μ id (measurable_id'' hf_le)
        (f ⁻¹' {p.1}) ⟨{p.1}, trivial, rfl⟩,
      @measureReal_map_eq Ω Ω mΩ (MeasurableSpace.comap g ⊤) μ id (measurable_id'' hg_le)
        (g ⁻¹' {p.2}) ⟨{p.2}, trivial, rfl⟩]
    rfl
  rw [h1, h2]

/-- Finite-state atomic partition formula for `betaMixing`: for finite types `ι, κ`,
$\beta(\sigma(f), \sigma(g); \mu) = \frac{1}{2} \sum_{i \in \iota} \sum_{j \in \kappa}
|\mu(f^{-1}(i) \cap g^{-1}(j)) - \mu(f^{-1}(i))\mu(g^{-1}(j))|$. -/
theorem betaMixing_comap_top_eq_sum {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {f : Ω → ι} {g : Ω → κ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hf : @Measurable Ω ι mΩ ⊤ f) (hg : @Measurable Ω κ mΩ ⊤ g) :
    betaMixing (MeasurableSpace.comap f ⊤) (MeasurableSpace.comap g ⊤) μ =
      (1 / 2) * ∑ i : ι, ∑ j : κ,
        |μ.real (f ⁻¹' {i} ∩ g ⁻¹' {j}) - μ.real (f ⁻¹' {i}) * μ.real (g ⁻¹' {j})| := by
  rw [betaMixing_comap_top_eq_tsum hf hg, tsum_fintype, Fintype.sum_prod_type]

private lemma measurableSpace_eq_top_of_countable {ι : Type*} [mι : MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι] : mι = ⊤ :=
  le_antisymm le_top fun s _ ↦ (Set.to_countable s).measurableSet

/-- Countable atomic partition formula for arbitrary discrete measurable spaces
`[Countable ι] [MeasurableSingletonClass ι]` and `[Countable κ] [MeasurableSingletonClass κ]`. -/
theorem betaMixing_comap_eq_tsum {Ω ι κ : Type*} [MeasurableSpace Ω]
    [mι : MeasurableSpace ι] [mκ : MeasurableSpace κ] [Countable ι] [Countable κ]
    [MeasurableSingletonClass ι] [MeasurableSingletonClass κ]
    {f : Ω → ι} {g : Ω → κ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hf : Measurable f) (hg : Measurable g) :
    betaMixing (MeasurableSpace.comap f mι) (MeasurableSpace.comap g mκ) μ =
      (1 / 2) * ∑' p : ι × κ,
        |μ.real (f ⁻¹' {p.1} ∩ g ⁻¹' {p.2}) - μ.real (f ⁻¹' {p.1}) * μ.real (g ⁻¹' {p.2})| := by
  obtain rfl : mι = ⊤ := measurableSpace_eq_top_of_countable
  obtain rfl : mκ = ⊤ := measurableSpace_eq_top_of_countable
  exact betaMixing_comap_top_eq_tsum hf hg

/-- Finite atomic partition formula for arbitrary discrete measurable spaces
`[Fintype ι] [MeasurableSingletonClass ι]` and `[Fintype κ] [MeasurableSingletonClass κ]`. -/
theorem betaMixing_comap_eq_sum {Ω ι κ : Type*} [MeasurableSpace Ω]
    [mι : MeasurableSpace ι] [mκ : MeasurableSpace κ] [Fintype ι] [Fintype κ]
    [MeasurableSingletonClass ι] [MeasurableSingletonClass κ]
    {f : Ω → ι} {g : Ω → κ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hf : Measurable f) (hg : Measurable g) :
    betaMixing (MeasurableSpace.comap f mι) (MeasurableSpace.comap g mκ) μ =
      (1 / 2) * ∑ i : ι, ∑ j : κ,
        |μ.real (f ⁻¹' {i} ∩ g ⁻¹' {j}) - μ.real (f ⁻¹' {i}) * μ.real (g ⁻¹' {j})| := by
  obtain rfl : mι = ⊤ := measurableSpace_eq_top_of_countable
  obtain rfl : mκ = ⊤ := measurableSpace_eq_top_of_countable
  exact betaMixing_comap_top_eq_sum hf hg

end PushforwardAndAtomic

/-! ### Two-sided ($\mathbb{Z}$) and one-sided ($\mathbb{N}$) process $\beta$-mixing -/

section NatSigmaHelpers

variable {Ω E : Type*} [MeasurableSpace E]

private lemma natPastSigma_eq_biSup (X : ℕ → Ω → E) (t : ℕ) :
    natPastSigma X t = ⨆ s ∈ Set.Iic t, MeasurableSpace.comap (X s) inferInstance :=
  le_antisymm (sSup_le fun _ ⟨_, hs, hm⟩ ↦ hm ▸ le_biSup (f := fun s ↦
      MeasurableSpace.comap (X s) inferInstance) hs) (iSup₂_le fun _ hs ↦ le_sSup ⟨_, hs, rfl⟩)

private lemma natFutureSigma_eq_biSup (X : ℕ → Ω → E) (t : ℕ) :
    natFutureSigma X t = ⨆ s ∈ Set.Ici t, MeasurableSpace.comap (X s) inferInstance :=
  le_antisymm (sSup_le fun _ ⟨_, hs, hm⟩ ↦ hm ▸ le_biSup (f := fun s ↦
      MeasurableSpace.comap (X s) inferInstance) hs) (iSup₂_le fun _ hs ↦ le_sSup ⟨_, hs, rfl⟩)

end NatSigmaHelpers

section ProcessBetaMixing

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]

/-- Two-sided process lag-$k$ $\beta$-mixing coefficient
$\beta_X(k) = \sup_{t \in \mathbb{Z}} \beta(\mathcal{F}_{-\infty}^t,
\mathcal{F}_{t+k}^{\infty}; \mu)$. -/
noncomputable def processBetaMixing (X : ℤ → Ω → E) (μ : Measure Ω) (k : ℕ) : ℝ :=
  sSup (Set.range fun t : ℤ ↦ betaMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ)

/-- Definitional equality for `processBetaMixing`. -/
lemma processBetaMixing_def (X : ℤ → Ω → E) (μ : Measure Ω) (k : ℕ) :
    processBetaMixing X μ k = sSup (Set.range fun t : ℤ ↦
      betaMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ) := rfl

private lemma bddAbove_range_processBetaMixing (X : ℤ → Ω → E) (μ : Measure Ω)
    [IsFiniteMeasure μ] (k : ℕ) :
    BddAbove (Set.range fun t : ℤ ↦ betaMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ) :=
  ⟨(μ.real Set.univ + 1) + (μ.real Set.univ + 1) * (μ.real Set.univ + 1),
    fun _ ⟨t, hr⟩ ↦ hr ▸ betaMixing_le_univ_add (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ⟩

/-- Time-$t$ block $\beta$-mixing at lag `k` is bounded above by `processBetaMixing X μ k`. -/
lemma betaMixing_pastSigma_futureSigma_le (X : ℤ → Ω → E) (μ : Measure Ω)
    [IsFiniteMeasure μ] (t : ℤ) (k : ℕ) :
    betaMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ ≤ processBetaMixing X μ k :=
  le_csSup (bddAbove_range_processBetaMixing X μ k) ⟨t, rfl⟩

/-- Least-upper-bound characterization of `processBetaMixing X μ k ≤ c`. -/
lemma processBetaMixing_le_iff {X : ℤ → Ω → E} {μ : Measure Ω} [IsFiniteMeasure μ]
    {k : ℕ} {c : ℝ} :
    processBetaMixing X μ k ≤ c ↔
      ∀ t : ℤ, betaMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ ≤ c := by
  rw [processBetaMixing_def, csSup_le_iff
    (bddAbove_range_processBetaMixing X μ k) (Set.range_nonempty _)]
  exact Set.forall_mem_range

/-- Nonnegativity of `processBetaMixing X μ k`. -/
lemma processBetaMixing_nonneg (X : ℤ → Ω → E) (μ : Measure Ω) (k : ℕ) :
    0 ≤ processBetaMixing X μ k :=
  Real.sSup_nonneg fun _ ⟨t, ht⟩ ↦
    ht ▸ betaMixing_nonneg (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ

/-- `processBetaMixing X μ` is antitone in lag `k` for measurable two-sided processes. -/
theorem processBetaMixing_anti {X : ℤ → Ω → E} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : ∀ s : ℤ, Measurable (X s)) : Antitone (processBetaMixing X μ) := fun _ _ hk ↦
  processBetaMixing_le_iff.mpr fun t ↦
    (betaMixing_mono (pastSigma_le hX t) (futureSigma_le hX _) le_rfl
      (futureSigma_anti X (by omega))).trans (betaMixing_pastSigma_futureSigma_le X μ t _)

/-- Quantitative comparison `processAlphaMixing X μ k ≤ processBetaMixing X μ k`. -/
theorem processAlphaMixing_le_processBetaMixing {X : ℤ → Ω → E} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : ∀ s : ℤ, Measurable (X s)) (k : ℕ) :
    processAlphaMixing X μ k ≤ processBetaMixing X μ k :=
  processAlphaMixing_le_iff.mpr fun t ↦
    (alphaMixing_le_betaMixing (pastSigma_le hX t) (futureSigma_le hX _)).trans
      (betaMixing_pastSigma_futureSigma_le X μ t k)

/-- Universal bound `processBetaMixing X μ k ≤ 1` on a probability space. -/
theorem processBetaMixing_le_one (X : ℤ → Ω → E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : ℕ) : processBetaMixing X μ k ≤ 1 :=
  processBetaMixing_le_iff.mpr fun t ↦
    betaMixing_le_one (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ

/-- Lag-$k$ `processBetaMixing` of a constant process vanishes on a probability space. -/
@[simp]
lemma processBetaMixing_const (c : E) (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℕ) :
    processBetaMixing (fun _ _ ↦ c) μ k = 0 := by simp [processBetaMixing_def]

/-- Lag-$k$ `processBetaMixing` of the identity process equals `betaMixing mΩ mΩ μ`. -/
@[simp]
lemma processBetaMixing_id (μ : Measure Ω) (k : ℕ) :
    processBetaMixing (fun (_ : ℤ) (ω : Ω) ↦ ω) μ k = betaMixing mΩ mΩ μ := by
  simp [processBetaMixing_def]

/-- One-sided process lag-$k$ $\beta$-mixing coefficient
$\beta_X(k) = \sup_{t \in \mathbb{N}} \beta(\mathcal{F}_0^t, \mathcal{F}_{t+k}^{\infty}; \mu)$. -/
noncomputable def natProcessBetaMixing (X : ℕ → Ω → E) (μ : Measure Ω) (k : ℕ) : ℝ :=
  sSup (Set.range fun t : ℕ ↦ betaMixing (natPastSigma X t) (natFutureSigma X (t + k)) μ)

/-- Definitional equality for `natProcessBetaMixing`. -/
lemma natProcessBetaMixing_def (X : ℕ → Ω → E) (μ : Measure Ω) (k : ℕ) :
    natProcessBetaMixing X μ k = sSup (Set.range fun t : ℕ ↦
      betaMixing (natPastSigma X t) (natFutureSigma X (t + k)) μ) := rfl

private lemma bddAbove_range_natProcessBetaMixing (X : ℕ → Ω → E) (μ : Measure Ω)
    [IsFiniteMeasure μ] (k : ℕ) :
    BddAbove (Set.range fun t : ℕ ↦ betaMixing (natPastSigma X t) (natFutureSigma X (t + k)) μ) :=
  ⟨(μ.real Set.univ + 1) + (μ.real Set.univ + 1) * (μ.real Set.univ + 1),
    fun _ ⟨t, hr⟩ ↦ hr ▸ betaMixing_le_univ_add (natPastSigma X t) (natFutureSigma X (t + k)) μ⟩

/-- Time-$t$ block $\beta$-mixing at lag `k` is bounded above by `natProcessBetaMixing X μ k`. -/
lemma betaMixing_natPastSigma_natFutureSigma_le (X : ℕ → Ω → E) (μ : Measure Ω)
    [IsFiniteMeasure μ] (t k : ℕ) :
    betaMixing (natPastSigma X t) (natFutureSigma X (t + k)) μ ≤ natProcessBetaMixing X μ k :=
  le_csSup (bddAbove_range_natProcessBetaMixing X μ k) ⟨t, rfl⟩

/-- Least-upper-bound characterization of `natProcessBetaMixing X μ k ≤ c`. -/
lemma natProcessBetaMixing_le_iff {X : ℕ → Ω → E} {μ : Measure Ω} [IsFiniteMeasure μ]
    {k : ℕ} {c : ℝ} :
    natProcessBetaMixing X μ k ≤ c ↔
      ∀ t : ℕ, betaMixing (natPastSigma X t) (natFutureSigma X (t + k)) μ ≤ c := by
  rw [natProcessBetaMixing_def, csSup_le_iff
    (bddAbove_range_natProcessBetaMixing X μ k) (Set.range_nonempty _)]
  exact Set.forall_mem_range

/-- Nonnegativity of `natProcessBetaMixing X μ k`. -/
lemma natProcessBetaMixing_nonneg (X : ℕ → Ω → E) (μ : Measure Ω) (k : ℕ) :
    0 ≤ natProcessBetaMixing X μ k :=
  Real.sSup_nonneg fun _ ⟨t, ht⟩ ↦
    ht ▸ betaMixing_nonneg (natPastSigma X t) (natFutureSigma X (t + k)) μ

/-- `natProcessBetaMixing X μ` is antitone in lag `k` for measurable one-sided processes. -/
theorem natProcessBetaMixing_anti {X : ℕ → Ω → E} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : ∀ s : ℕ, Measurable (X s)) : Antitone (natProcessBetaMixing X μ) := fun _ _ hk ↦
  natProcessBetaMixing_le_iff.mpr fun t ↦
    (betaMixing_mono (natPastSigma_le hX t) (natFutureSigma_le hX _) le_rfl
      (natFutureSigma_anti X (Nat.add_le_add_left hk t))).trans
      (betaMixing_natPastSigma_natFutureSigma_le X μ t _)

/-- Quantitative comparison `natProcessAlphaMixing X μ k ≤ natProcessBetaMixing X μ k`. -/
theorem natProcessAlphaMixing_le_natProcessBetaMixing {X : ℕ → Ω → E} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : ∀ s : ℕ, Measurable (X s)) (k : ℕ) :
    natProcessAlphaMixing X μ k ≤ natProcessBetaMixing X μ k :=
  natProcessAlphaMixing_le_iff.mpr fun t ↦
    (alphaMixing_le_betaMixing (natPastSigma_le hX t) (natFutureSigma_le hX _)).trans
      (betaMixing_natPastSigma_natFutureSigma_le X μ t k)

/-- Universal bound `natProcessBetaMixing X μ k ≤ 1` on a probability space. -/
theorem natProcessBetaMixing_le_one (X : ℕ → Ω → E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : ℕ) : natProcessBetaMixing X μ k ≤ 1 :=
  natProcessBetaMixing_le_iff.mpr fun t ↦
    betaMixing_le_one (natPastSigma X t) (natFutureSigma X (t + k)) μ

/-- Lag-$k$ `natProcessBetaMixing` of a constant process vanishes on a probability space. -/
@[simp]
lemma natProcessBetaMixing_const (c : E) (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℕ) :
    natProcessBetaMixing (fun _ _ ↦ c) μ k = 0 := by simp [natProcessBetaMixing_def]

/-- Lag-$k$ `natProcessBetaMixing` of the identity process equals `betaMixing mΩ mΩ μ`. -/
@[simp]
lemma natProcessBetaMixing_id (μ : Measure Ω) (k : ℕ) :
    natProcessBetaMixing (fun (_ : ℕ) (ω : Ω) ↦ ω) μ k = betaMixing mΩ mΩ μ := by
  simp [natProcessBetaMixing_def]

/-- Positive-lag `natProcessBetaMixing` vanishes for mutually independent processes. -/
theorem natProcessBetaMixing_eq_zero_of_iIndepFun {X : ℕ → Ω → E} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : ∀ s : ℕ, Measurable (X s)) (hindep : iIndepFun X μ)
    {k : ℕ} (hk : 1 ≤ k) : natProcessBetaMixing X μ k = 0 := by
  refine le_antisymm (natProcessBetaMixing_le_iff.mpr fun t ↦ ?_)
    (natProcessBetaMixing_nonneg X μ k)
  have hdisj : Disjoint (Set.Iic t) (Set.Ici (t + k)) := Set.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
    simp only [Set.mem_Iic, Set.mem_Ici] at hs₁ hs₂; omega
  have hind : Indep (natPastSigma X t) (natFutureSigma X (t + k)) μ := by
    rw [natPastSigma_eq_biSup, natFutureSigma_eq_biSup]
    exact indep_iSup_of_disjoint (fun s ↦ (hX s).comap_le) hindep hdisj
  rw [(betaMixing_eq_zero_iff_indep (natPastSigma_le hX t) (natFutureSigma_le hX (t + k))).mpr hind]

end ProcessBetaMixing

/-! ### Sharpness and separation witnesses on `Bool` -/

section SeparationWitnesses

private lemma bool_probReal_false (μ : Measure Bool) [IsProbabilityMeasure μ] :
    μ.real {false} = 1 - μ.real {true} := by
  have hcompl : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  rw [← hcompl, probReal_compl_eq_one_sub (MeasurableSet.singleton true)]

private lemma measureReal_true_add_dirac_bool {a b : ℝ≥0∞} {p : ℝ}
    (hp : 0 ≤ p) (ha : a = ENNReal.ofReal p) :
    (a • Measure.dirac true + b • Measure.dirac false).real {true} = p := by
  have hmeas : (a • Measure.dirac true + b • Measure.dirac false) {true} = ENNReal.ofReal p := by
    simp [ha]
  rw [Measure.real, hmeas, ENNReal.toReal_ofReal hp]

/-- Exact evaluation of `betaMixing ⊤ ⊤ μ` for any probability measure `μ` on `Bool`:
$\beta(\top, \top; \mu) = 2 p (1 - p)$ with $p = \mu(\{\mathrm{true}\})$. -/
theorem betaMixing_top_bool (μ : Measure Bool) [IsProbabilityMeasure μ] :
    betaMixing (⊤ : MeasurableSpace Bool) ⊤ μ = 2 * μ.real {true} * (1 - μ.real {true}) := by
  have hcomap : (⊤ : MeasurableSpace Bool) = MeasurableSpace.comap id ⊤ :=
    MeasurableSpace.comap_id.symm
  rw [hcomap, betaMixing_comap_top_eq_sum measurable_id measurable_id]
  set p := μ.real {true}
  have hp1 : p ≤ 1 := (measureReal_mono (Set.subset_univ {true})).trans probReal_univ.le
  have hp1p : 0 ≤ p * (1 - p) := mul_nonneg measureReal_nonneg (sub_nonneg.mpr hp1)
  have hfalse : μ.real {false} = 1 - p := bool_probReal_false μ
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [Set.preimage_id, Set.inter_self,
    show ({true} ∩ {false} : Set Bool) = ∅ by ext b; cases b <;> simp,
    show ({false} ∩ {true} : Set Bool) = ∅ by ext b; cases b <;> simp,
    measureReal_empty, hfalse]
  rw [show p - p * p = p * (1 - p) by ring, show 0 - p * (1 - p) = -(p * (1 - p)) by ring,
    show 0 - (1 - p) * p = -(p * (1 - p)) by ring,
    show 1 - p - (1 - p) * (1 - p) = p * (1 - p) by ring, abs_neg, abs_of_nonneg hp1p]
  ring

private lemma betaMixing_dirac_bool {a b : ℝ≥0∞} {p : ℝ} (hp : 0 ≤ p)
    (ha : a = ENNReal.ofReal p)
    (hprob : IsProbabilityMeasure (a • Measure.dirac true + b • Measure.dirac false)) :
    betaMixing (⊤ : MeasurableSpace Bool) ⊤
      (a • Measure.dirac true + b • Measure.dirac false) = 2 * p * (1 - p) := by
  rw [betaMixing_top_bool, measureReal_true_add_dirac_bool hp ha]

/-- On `Bool` equipped with the fair-coin measure, `betaMixing ⊤ ⊤ μ_fair = 1 / 2`. -/
theorem betaMixing_top_top_fairCoinBool :
    betaMixing (⊤ : MeasurableSpace Bool) ⊤
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) = 1 / 2 := by
  rw [betaMixing_dirac_bool (p := 1 / 2) (by norm_num)
    (by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat])
    isProbabilityMeasure_fairCoinBool]
  norm_num

/-- On `Bool` equipped with the `(1/4, 3/4)` biased-coin measure,
`betaMixing ⊤ ⊤ μ_biased = 3 / 8`. -/
theorem betaMixing_top_top_biasedQuarterBool :
    betaMixing (⊤ : MeasurableSpace Bool) ⊤
      ((4⁻¹ : ℝ≥0∞) • Measure.dirac true + (3 / 4 : ℝ≥0∞) • Measure.dirac false) = 3 / 8 := by
  rw [betaMixing_dirac_bool (p := 1 / 4) (by norm_num)
    (by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat])
    isProbabilityMeasure_biasedQuarterBool]
  norm_num

/-- Witness on `[Nontrivial]` probability space `Bool` showing strict separation
`alphaMixing < betaMixing = 1 / 2`. -/
theorem exists_nontrivial_betaMixing_witness :
    ∃ Ω : Type, Nontrivial Ω ∧ ∃ (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ),
      @IsProbabilityMeasure Ω mΩ μ ∧
        @alphaMixing Ω ⊤ ⊤ mΩ μ < @betaMixing Ω ⊤ ⊤ mΩ μ ∧
        @betaMixing Ω ⊤ ⊤ mΩ μ = 1 / 2 := by
  refine ⟨Bool, inferInstance, inferInstance,
    (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false,
    isProbabilityMeasure_fairCoinBool, ?_, betaMixing_top_top_fairCoinBool⟩
  rw [alphaMixing_top_top_fairCoinBool, betaMixing_top_top_fairCoinBool]
  norm_num

end SeparationWitnesses

end ProbabilityTheory
