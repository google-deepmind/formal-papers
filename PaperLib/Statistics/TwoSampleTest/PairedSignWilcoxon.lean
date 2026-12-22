module

public import PaperLib.Statistics.Nonparametric.SignedRank
public import PaperLib.Statistics.Resampling.PermutationTest
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Binomial.Tail

import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FinCases

/-!
# Finite-Sample Paired Sign, Wilcoxon Signed-Rank, and Group Randomization Tests

Distribution-free finite-sample hypothesis tests under group-invariant null laws, coordinatewise
and global sign-flip invariance (bridging `ProbabilityTheory.IsSignFlipInvariant` and
`MeasureTheory.Measure.IsNegInvariant`), paired Sign tests (`ProbabilityTheory.signTestPlus`) with
arbitrary ties at zero, zero-dropping paired Wilcoxon signed-rank tests with exact mid-ranks
(bridged to `ProbabilityTheory.wilcoxonSignedRankPlus`), and the separation between global and
coordinatewise sign-flip invariance.

## Main declarations

- `ProbabilityTheory.groupRandomizationPValue`, `ProbabilityTheory.groupRandomizationPValue_def`,
  `ProbabilityTheory.groupRandomizationPValue_eq_randomizationPValue`,
  `ProbabilityTheory.card_filter_groupRandomizationPValue_le`,
  `ProbabilityTheory.measureReal_groupRandomizationPValue_le`: general finite-group orbit
  randomization $p$-value (factored onto `ProbabilityTheory.randomizationPValue`), deterministic
  orbit-average super-uniformity, and null calibration.
- `ProbabilityTheory.coordSignFlip`, `ProbabilityTheory.isSignFlipInvariant_iff_map_coordSignFlip`,
  `ProbabilityTheory.IsGlobalSignFlipInvariant`,
  `ProbabilityTheory.isGlobalSignFlipInvariant_iff_isNegInvariant`,
  `ProbabilityTheory.isGlobalSignFlipInvariant_of_isSignFlipInvariant`: coordinatewise and global
  sign-flip invariance bridges.
- `ProbabilityTheory.pairedNonzeroCount`, `ProbabilityTheory.signTestPlus_le_pairedNonzeroCount`,
  `ProbabilityTheory.binomialHalfTail`, `ProbabilityTheory.pairedSignOneSidedPValue`,
  `ProbabilityTheory.pairedSignTwoSidedPValue`,
  `ProbabilityTheory.measureReal_pairedSignOneSidedPValue_le`,
  `ProbabilityTheory.measureReal_pairedSignTwoSidedPValue_le`,
  `ProbabilityTheory.measureReal_pairedSignOneSidedPValue_le_of_iIndepFun`: exact paired Sign test.
- `ProbabilityTheory.absMidRank`, `ProbabilityTheory.absMidRank_eq_sampleRank`,
  `ProbabilityTheory.pairedWilcoxonStat`,
  `ProbabilityTheory.pairedWilcoxonStat_eq_wilcoxonSignedRankPlus`,
  `ProbabilityTheory.pairedWilcoxonOneSidedPValue`,
  `ProbabilityTheory.pairedWilcoxonTwoSidedPValue`,
  `ProbabilityTheory.absMidRank_eq_of_no_ties`,
  `ProbabilityTheory.measureReal_pairedWilcoxonOneSidedPValue_le`,
  `ProbabilityTheory.measureReal_pairedWilcoxonTwoSidedPValue_le`,
  `ProbabilityTheory.measureReal_pairedWilcoxonOneSidedPValue_le_of_iIndepFun`: exact paired
  Wilcoxon signed-rank test with zero-dropping mid-ranks.
- `ProbabilityTheory.globalSignFlipOneSidedPValue`,
  `ProbabilityTheory.measureReal_globalSignFlipOneSidedPValue_le`,
  `ProbabilityTheory.exists_isGlobalSignFlipInvariant_pairedWilcoxon_violation`: global sign-flip
  randomization test and a permutation-coupled counterexample separating global from coordinatewise
  sign-flip invariance.

## References

* Angel Reyero-Lobo, Bertrand Thirion, Pierre Neuvial, *Semi-knockoffs: a model-agnostic
  conditional independence testing method with finite-sample guarantees*, arXiv:2601.23124
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Finset ENNReal NNReal

namespace ProbabilityTheory

section GroupRandomization

/-- Finite-group randomization $p$-value
$p_G(T; x) = |\{g \in G : T(x) \le T(g \cdot x)\}| / |G|$, factored onto
`ProbabilityTheory.randomizationPValue`. -/
def groupRandomizationPValue (G : Type*) [Group G] [Fintype G] {𝒳 : Type*} [MulAction G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  randomizationPValue G T x

/-- Compatibility identity identifying `ProbabilityTheory.groupRandomizationPValue` with
`ProbabilityTheory.randomizationPValue`. -/
theorem groupRandomizationPValue_eq_randomizationPValue (G : Type*) [Group G] [Fintype G]
    {𝒳 : Type*} [MulAction G 𝒳] (T : 𝒳 → ℝ) (x : 𝒳) :
    groupRandomizationPValue G T x = randomizationPValue G T x := by
  rfl

/-- Definitional equation for `ProbabilityTheory.groupRandomizationPValue`. -/
lemma groupRandomizationPValue_def (G : Type*) [Group G] [Fintype G] {𝒳 : Type*}
    [MulAction G 𝒳] (T : 𝒳 → ℝ) (x : 𝒳) :
    groupRandomizationPValue G T x =
      ((Finset.univ.filter fun g : G ↦ T x ≤ T (g • x)).card : ℝ) /
        (Fintype.card G : ℝ) := by
  classical
  rw [groupRandomizationPValue, randomizationPValue_def, orbitGeCount_def]

/-- For a constant statistic, `ProbabilityTheory.groupRandomizationPValue` equals `1`. -/
@[simp]
theorem groupRandomizationPValue_const (G : Type*) [Group G] [Fintype G] {𝒳 : Type*}
    [MulAction G 𝒳] (c : ℝ) (x : 𝒳) : groupRandomizationPValue G (fun _ ↦ c) x = 1 :=
  randomizationPValue_const G c x

/-- Because $1_G \cdot x = x$, `ProbabilityTheory.groupRandomizationPValue` is at least
`|G|⁻¹`. -/
theorem inv_card_le_groupRandomizationPValue (G : Type*) [Group G] [Fintype G] {𝒳 : Type*}
    [MulAction G 𝒳] (T : 𝒳 → ℝ) (x : 𝒳) :
    (Fintype.card G : ℝ)⁻¹ ≤ groupRandomizationPValue G T x :=
  inv_card_le_randomizationPValue G T x

/-- Nonnegativity of `ProbabilityTheory.groupRandomizationPValue`. -/
theorem groupRandomizationPValue_nonneg (G : Type*) [Group G] [Fintype G] {𝒳 : Type*}
    [MulAction G 𝒳] (T : 𝒳 → ℝ) (x : 𝒳) : 0 ≤ groupRandomizationPValue G T x :=
  randomizationPValue_nonneg G T x

/-- Upper bound `groupRandomizationPValue G T x ≤ 1`. -/
theorem groupRandomizationPValue_le_one (G : Type*) [Group G] [Fintype G] {𝒳 : Type*}
    [MulAction G 𝒳] (T : 𝒳 → ℝ) (x : 𝒳) : groupRandomizationPValue G T x ≤ 1 :=
  randomizationPValue_le_one G T x

/-- Deterministic orbit-average validity: along any $G$-orbit, at most $\alpha |G|$ elements
satisfy $p_G(T; h \cdot x) \le \alpha$. -/
theorem card_filter_groupRandomizationPValue_le (G : Type*) [Group G] [Fintype G]
    {𝒳 : Type*} [MulAction G 𝒳] (T : 𝒳 → ℝ) (x : 𝒳) {α : ℝ} (hα : 0 ≤ α) :
    ((Finset.univ.filter fun h : G ↦
        groupRandomizationPValue G T (h • x) ≤ α).card : ℝ) ≤
      α * (Fintype.card G : ℝ) := by
  simp_rw [groupRandomizationPValue_eq_randomizationPValue]
  convert card_randomizationPValue_smul_le G T x hα

/-- Measurability of `ProbabilityTheory.groupRandomizationPValue G T` for measurable `T`. -/
@[fun_prop]
theorem measurable_groupRandomizationPValue (G : Type*) [Group G] [Fintype G] {𝒳 : Type*}
    [MeasurableSpace 𝒳] [MulAction G 𝒳] [MeasurableConstSMul G 𝒳]
    {T : 𝒳 → ℝ} (hT : Measurable T) : Measurable (groupRandomizationPValue G T) :=
  measurable_randomizationPValue G hT

/-- Null Type I error calibration for `ProbabilityTheory.groupRandomizationPValue`: if the law of
`X` under `μ` is $G$-invariant, then
`μ.real {ω | groupRandomizationPValue G T (X ω) ≤ α} ≤ α` for every `0 ≤ α`. -/
theorem measureReal_groupRandomizationPValue_le (G : Type*) [Group G] [Fintype G]
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MulAction G 𝒳]
    [MeasurableConstSMul G 𝒳] {X : Ω → 𝒳} {T : 𝒳 → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : Measurable X) (hT : Measurable T)
    (hinv : ∀ g : G, Measure.map (fun ω ↦ g • X ω) μ = Measure.map X μ)
    {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | groupRandomizationPValue G T (X ω) ≤ α} ≤ α := by
  have _ : IsProbabilityMeasure (Measure.map X μ) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hlaw : IsGroupInvariantLaw G (Measure.map X μ) := fun g ↦ by
    rw [Measure.map_map (measurable_const_smul g) hX]
    exact hinv g
  have hset : μ.real {ω | groupRandomizationPValue G T (X ω) ≤ α} =
      (Measure.map X μ).real {x | randomizationPValue G T x ≤ α} := by
    have hm : MeasurableSet {x : 𝒳 | randomizationPValue G T x ≤ α} :=
      measurableSet_le (measurable_randomizationPValue G hT) measurable_const
    rw [Measure.real, Measure.real, Measure.map_apply hX hm]
    rfl
  rw [hset]
  exact measureReal_randomizationPValue_le G hlaw hT hα

end GroupRandomization

section SignFlipInvariance

/-- Coordinatewise sign flip of `d : Fin n → ℝ` on the index subset `s : Finset (Fin n)`. -/
def coordSignFlip {n : ℕ} (s : Finset (Fin n)) (d : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ s then -d i else d i

/-- Definitional equation for `ProbabilityTheory.coordSignFlip`. -/
lemma coordSignFlip_def {n : ℕ} (s : Finset (Fin n)) (d : Fin n → ℝ) :
    coordSignFlip s d = fun i ↦ if i ∈ s then -d i else d i := by rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.coordSignFlip`. -/
@[grind =]
lemma coordSignFlip_apply {n : ℕ} (s : Finset (Fin n)) (d : Fin n → ℝ) (i : Fin n) :
    coordSignFlip s d i = if i ∈ s then -d i else d i := by rfl

/-- Flipping the empty subset of coordinates leaves a vector unchanged. -/
@[simp]
lemma coordSignFlip_empty {n : ℕ} (d : Fin n → ℝ) : coordSignFlip ∅ d = d := by
  ext i; simp [coordSignFlip_apply]

/-- Flipping all coordinates negates a vector. -/
@[simp]
lemma coordSignFlip_univ {n : ℕ} (d : Fin n → ℝ) : coordSignFlip Finset.univ d = -d := by
  ext i; simp [coordSignFlip_apply]

/-- Applying `coordSignFlip s` twice restores the original vector. -/
@[simp]
lemma coordSignFlip_self {n : ℕ} (s : Finset (Fin n)) (d : Fin n → ℝ) :
    coordSignFlip s (coordSignFlip s d) = d := by
  ext i; by_cases hi : i ∈ s <;> simp [coordSignFlip_apply, hi]

/-- Composition of coordinatewise sign flips corresponds to symmetric difference. -/
lemma coordSignFlip_symmDiff {n : ℕ} (s t : Finset (Fin n)) (d : Fin n → ℝ) :
    coordSignFlip (symmDiff s t) d = coordSignFlip s (coordSignFlip t d) := by
  ext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [coordSignFlip_apply, hs, ht, Finset.mem_symmDiff]

/-- Coordinatewise sign flips preserve coordinatewise absolute values. -/
@[simp]
lemma abs_coordSignFlip {n : ℕ} (s : Finset (Fin n)) (d : Fin n → ℝ) (i : Fin n) :
    |coordSignFlip s d i| = |d i| := by
  by_cases hi : i ∈ s <;> simp [coordSignFlip_apply, hi]

/-- Coordinatewise sign flips preserve zero coordinates. -/
@[simp]
lemma coordSignFlip_eq_zero_iff {n : ℕ} (s : Finset (Fin n)) (d : Fin n → ℝ) (i : Fin n) :
    coordSignFlip s d i = 0 ↔ d i = 0 := by
  by_cases hi : i ∈ s <;> simp [coordSignFlip_apply, hi]

/-- Measurability of `ProbabilityTheory.coordSignFlip s`. -/
@[fun_prop]
lemma measurable_coordSignFlip {n : ℕ} (s : Finset (Fin n)) :
    Measurable (coordSignFlip (n := n) s) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : i ∈ s <;> simp only [coordSignFlip_apply, hi, ↓reduceIte]
  · exact (measurable_pi_apply i).neg
  · exact measurable_pi_apply i

/-- Characterization of `ProbabilityTheory.IsSignFlipInvariant` via coordinatewise subset flips
`coordSignFlip s`. -/
theorem isSignFlipInvariant_iff_map_coordSignFlip {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (D : Ω → Fin n → ℝ) (μ : Measure Ω) :
    IsSignFlipInvariant D μ ↔
      ∀ s : Finset (Fin n), Measure.map (fun ω ↦ coordSignFlip s (D ω)) μ = Measure.map D μ := by
  constructor
  · intro h s
    have hε : ∀ i : Fin n, (if i ∈ s then (-1 : ℝ) else 1) = 1 ∨
        (if i ∈ s then (-1 : ℝ) else 1) = -1 := fun i ↦ by
      by_cases hi : i ∈ s <;> simp [hi]
    have hmap : (fun ω i ↦ (if i ∈ s then (-1 : ℝ) else 1) * D ω i) =
        fun ω ↦ coordSignFlip s (D ω) := by
      ext ω i; rw [coordSignFlip_apply]; by_cases hi : i ∈ s <;> simp [hi]
    simpa only [hmap] using h (fun i ↦ if i ∈ s then -1 else 1) hε
  · intro h ε hε
    let s : Finset (Fin n) := Finset.univ.filter fun i ↦ ε i = -1
    have hmap : (fun ω i ↦ ε i * D ω i) = fun ω ↦ coordSignFlip s (D ω) := by
      ext ω i; rw [coordSignFlip_apply]
      rcases hε i with h1 | hm1
      · have hi : i ∉ s := by simp [s, h1]; norm_num
        simp [hi, h1]
      · have hi : i ∈ s := by simp [s, hm1]
        simp [hi, hm1]
    rw [hmap]
    exact h s

/-- Global sign-flip invariance of `D : Ω → E` under `μ`: pushing `μ` forward along `ω ↦ -D ω`
leaves `Measure.map D μ` unchanged. -/
def IsGlobalSignFlipInvariant {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Neg E]
    (D : Ω → E) (μ : Measure Ω) : Prop :=
  Measure.map (fun ω ↦ -D ω) μ = Measure.map D μ

/-- Definitional equation for `ProbabilityTheory.IsGlobalSignFlipInvariant`. -/
lemma isGlobalSignFlipInvariant_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Neg E]
    (D : Ω → E) (μ : Measure Ω) :
    IsGlobalSignFlipInvariant D μ = (Measure.map (fun ω ↦ -D ω) μ = Measure.map D μ) := by rfl

/-- Characterization of `ProbabilityTheory.IsGlobalSignFlipInvariant`. -/
@[simp, grind =]
lemma isGlobalSignFlipInvariant_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Neg E]
    (D : Ω → E) (μ : Measure Ω) :
    IsGlobalSignFlipInvariant D μ ↔ Measure.map (fun ω ↦ -D ω) μ = Measure.map D μ := by rfl

/-- Equivalence between `ProbabilityTheory.IsGlobalSignFlipInvariant` and
`MeasureTheory.Measure.IsNegInvariant` for the pushforward measure `Measure.map D μ`. -/
theorem isGlobalSignFlipInvariant_iff_isNegInvariant {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [Neg E] [MeasurableNeg E] {D : Ω → E} (hD : Measurable D)
    (μ : Measure Ω) :
    IsGlobalSignFlipInvariant D μ ↔ (Measure.map D μ).IsNegInvariant := by
  have hmap : Measure.map (fun ω ↦ -D ω) μ = (Measure.map D μ).neg := by
    rw [Measure.neg_def, Measure.map_map measurable_neg hD]; rfl
  rw [isGlobalSignFlipInvariant_iff, hmap]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.neg_eq_self⟩

/-- Coordinatewise sign-flip invariance implies global sign-flip invariance. -/
theorem isGlobalSignFlipInvariant_of_isSignFlipInvariant {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {D : Ω → Fin n → ℝ} {μ : Measure Ω} (h : IsSignFlipInvariant D μ) :
    IsGlobalSignFlipInvariant D μ := by
  rw [isGlobalSignFlipInvariant_iff]
  simpa only [coordSignFlip_univ] using (isSignFlipInvariant_iff_map_coordSignFlip D μ).mp h
    Finset.univ

private lemma isSignFlipInvariant_neg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {D : Ω → Fin n → ℝ} {μ : Measure Ω} (hD : Measurable D)
    (h : IsSignFlipInvariant D μ) :
    IsSignFlipInvariant (fun ω ↦ -D ω) μ := by
  intro ε hε
  have hmeas : Measurable (fun ω i ↦ ε i * D ω i) :=
    measurable_pi_iff.2 fun i ↦ ((measurable_pi_apply i).comp hD).const_mul (ε i)
  have h1 : (fun ω i ↦ ε i * (-D ω) i) = (Neg.neg : (Fin n → ℝ) → (Fin n → ℝ)) ∘
      fun ω i ↦ ε i * D ω i := by
    ext ω i; simp only [Function.comp_apply, Pi.neg_apply]; ring
  have h2 : (fun ω ↦ -D ω) = (Neg.neg : (Fin n → ℝ) → (Fin n → ℝ)) ∘ D := by rfl
  rw [h1, h2, ← Measure.map_map measurable_neg hmeas, h ε hε, Measure.map_map measurable_neg hD]

private def signFlipEquiv (n : ℕ) : Finset (Fin n) ≃ (Fin n → ℤˣ) where
  toFun s i := if i ∈ s then -1 else 1
  invFun u := Finset.univ.filter fun i ↦ u i = -1
  left_inv s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hi <;> simp [hi]
  right_inv u := by
    ext i
    rcases Int.isUnit_eq_one_or (u i).isUnit with h | h
    · have hu : u i = 1 := Units.ext h
      simp [hu]
    · have hu : u i = -1 := Units.ext h
      simp [hu]

private lemma signFlipEquiv_smul {n : ℕ} (s : Finset (Fin n)) (d : Fin n → ℝ) :
    signFlipEquiv n s • d = coordSignFlip s d := by
  ext i
  change (if i ∈ s then (-1 : ℤˣ) else 1) • d i = if i ∈ s then -d i else d i
  by_cases hi : i ∈ s <;> simp [hi, Units.smul_def]

private lemma card_signFlipGroup (n : ℕ) : Fintype.card (Fin n → ℤˣ) = 2 ^ n := by
  rw [Fintype.card_congr (signFlipEquiv n).symm, Fintype.card_finset, Fintype.card_fin]

private lemma isSignFlipInvariant_smul {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {D : Ω → Fin n → ℝ} {μ : Measure Ω} (h : IsSignFlipInvariant D μ) (u : Fin n → ℤˣ) :
    Measure.map (fun ω ↦ u • D ω) μ = Measure.map D μ := by
  obtain ⟨s, rfl⟩ := (signFlipEquiv n).surjective u
  simpa only [signFlipEquiv_smul] using (isSignFlipInvariant_iff_map_coordSignFlip D μ).mp h s

private lemma measureReal_twoSidedPValue_le_of_oneSided {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (p : (Fin n → ℝ) → ℝ)
    (hp_valid : ∀ (D : Ω → Fin n → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ],
      Measurable D → IsSignFlipInvariant D μ → ∀ α : ℝ, 0 ≤ α →
        μ.real {ω | p (D ω) ≤ α} ≤ α)
    {D : Ω → Fin n → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hD : Measurable D)
    (hinv : IsSignFlipInvariant D μ) {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | min 1 (2 * min (p (D ω)) (p (-D ω))) ≤ α} ≤ α := by
  rcases le_or_gt 1 α with hα1 | hα1
  · exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ |>.trans hα1
  · have hsub : {ω | min 1 (2 * min (p (D ω)) (p (-D ω))) ≤ α} ⊆
        {ω | p (D ω) ≤ α / 2} ∪ {ω | p (-D ω) ≤ α / 2} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      rcases min_le_iff.1 hω with h1 | h2
      · exact False.elim (not_le_of_gt hα1 h1)
      · rcases min_le_iff.1 (le_div_iff₀' (by norm_num : (0 : ℝ) < 2) |>.2 h2) with hL | hR
        exacts [Or.inl hL, Or.inr hR]
    have hα2 : 0 ≤ α / 2 := div_nonneg hα (by norm_num)
    have h1 := hp_valid D μ hD hinv (α / 2) hα2
    have h2 := hp_valid (fun ω ↦ -D ω) μ hD.neg (isSignFlipInvariant_neg hD hinv) (α / 2) hα2
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

end SignFlipInvariance

private lemma measurable_card_filter_univ {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {P : α → ι → Prop} [∀ a i, Decidable (P a i)]
    (hP : ∀ i, MeasurableSet {a : α | P a i}) :
    Measurable fun a : α ↦ (Finset.univ.filter fun i : ι ↦ P a i).card := by
  have hsum : (fun a : α ↦ (Finset.univ.filter fun i : ι ↦ P a i).card) =
      fun a ↦ ∑ i : ι, if P a i then 1 else 0 := by
    ext a; simp [Finset.sum_boole]
  rw [hsum]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite (hP i) measurable_const measurable_const

section PairedSignTest

/-- Number of nonzero coordinates of `d : Fin n → ℝ`. -/
def pairedNonzeroCount {n : ℕ} (d : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ d i ≠ 0).card

/-- Definitional equation for `ProbabilityTheory.pairedNonzeroCount`. -/
lemma pairedNonzeroCount_def {n : ℕ} (d : Fin n → ℝ) :
    pairedNonzeroCount d = (Finset.univ.filter fun i ↦ d i ≠ 0).card := by rfl

/-- The nonzero coordinate count of the zero vector is `0`. -/
@[simp]
lemma pairedNonzeroCount_zero {n : ℕ} : pairedNonzeroCount (0 : Fin n → ℝ) = 0 := by
  rw [pairedNonzeroCount_def, Finset.filter_false_of_mem fun _ _ h ↦ h rfl, Finset.card_empty]

/-- Negation preserves `ProbabilityTheory.pairedNonzeroCount`. -/
@[simp]
lemma pairedNonzeroCount_neg {n : ℕ} (d : Fin n → ℝ) :
    pairedNonzeroCount (-d) = pairedNonzeroCount d := by
  simp only [pairedNonzeroCount_def, Pi.neg_apply, neg_ne_zero]

/-- Coordinatewise sign flips preserve `ProbabilityTheory.pairedNonzeroCount`. -/
@[simp]
lemma pairedNonzeroCount_coordSignFlip {n : ℕ} (s : Finset (Fin n)) (d : Fin n → ℝ) :
    pairedNonzeroCount (coordSignFlip s d) = pairedNonzeroCount d := by
  simp only [pairedNonzeroCount_def, ne_eq, coordSignFlip_eq_zero_iff]

/-- `signTestPlus d` is at most `pairedNonzeroCount d`. -/
lemma signTestPlus_le_pairedNonzeroCount {n : ℕ} (d : Fin n → ℝ) :
    signTestPlus d ≤ pairedNonzeroCount d := by
  rw [signTestPlus_def, pairedNonzeroCount_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.ne'

/-- Measurability of `ProbabilityTheory.pairedNonzeroCount`. -/
@[fun_prop]
lemma measurable_pairedNonzeroCount {n : ℕ} : Measurable (pairedNonzeroCount (n := n)) := by
  have hcomp : pairedNonzeroCount (n := n) =
      fun d ↦ (Finset.univ.filter fun i ↦ d i ≠ 0).card := by rfl
  rw [hcomp]
  exact measurable_card_filter_univ fun i ↦
    (measurableSet_singleton 0).compl.preimage (measurable_pi_apply i)

/-- Fair-coin upper binomial tail $2^{-m} \sum_{k=s}^{m} \binom{m}{k}$. -/
def binomialHalfTail (m s : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ m * ∑ k ∈ Finset.Icc s m, (Nat.choose m k : ℝ)

/-- Definitional equation for `ProbabilityTheory.binomialHalfTail`. -/
lemma binomialHalfTail_def (m s : ℕ) :
    binomialHalfTail m s = (2 : ℝ)⁻¹ ^ m * ∑ k ∈ Finset.Icc s m, (Nat.choose m k : ℝ) := by rfl

/-- At threshold `0`, `ProbabilityTheory.binomialHalfTail m 0 = 1`. -/
@[simp]
lemma binomialHalfTail_zero_right (m : ℕ) : binomialHalfTail m 0 = 1 := by
  have hIcc : Finset.Icc 0 m = Finset.range (m + 1) := by
    ext k; rw [Finset.mem_Icc, Finset.mem_range]; omega
  have hsum : (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ)) = (2 : ℝ) ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  rw [binomialHalfTail_def, hIcc, hsum, ← mul_pow]
  norm_num

/-- At threshold `m`, `ProbabilityTheory.binomialHalfTail m m = (2 : ℝ)⁻¹ ^ m`. -/
@[simp]
lemma binomialHalfTail_self (m : ℕ) : binomialHalfTail m m = (2 : ℝ)⁻¹ ^ m := by
  rw [binomialHalfTail_def, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
    mul_one]

/-- Nonnegativity of `ProbabilityTheory.binomialHalfTail`. -/
lemma binomialHalfTail_nonneg (m s : ℕ) : 0 ≤ binomialHalfTail m s := by
  rw [binomialHalfTail_def]; positivity

/-- Upper bound `binomialHalfTail m s ≤ 1`. -/
lemma binomialHalfTail_le_one (m s : ℕ) : binomialHalfTail m s ≤ 1 := by
  rw [← binomialHalfTail_zero_right m, binomialHalfTail_def, binomialHalfTail_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc (Nat.zero_le s) le_rfl) fun _ _ _ ↦ Nat.cast_nonneg _

/-- Antitonicity of `ProbabilityTheory.binomialHalfTail m` in the threshold `s`. -/
lemma binomialHalfTail_antitone (m : ℕ) : Antitone (binomialHalfTail m) := fun a b hab ↦ by
  rw [binomialHalfTail_def, binomialHalfTail_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hab le_rfl)
      fun _ _ _ ↦ Nat.cast_nonneg _) (by positivity)

/-- Closed-form regularized incomplete beta representation of `ProbabilityTheory.binomialHalfTail`.
-/
theorem binomialHalfTail_eq_regularizedIncompleteBeta (m s : ℕ) :
    binomialHalfTail m s = TauCeti.regularizedIncompleteBeta s ((m : ℝ) - s + 1) (1 / 2) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h := TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta
    (n := m) (m := s) p
  change ∑ k ∈ Finset.Icc s m, (m.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (m - k) =
    TauCeti.regularizedIncompleteBeta s ((m : ℝ) - s + 1) (1 / 2) at h
  rw [← h, binomialHalfTail_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := (Finset.mem_Icc.1 hk).2
  have hpow : (2 : ℝ)⁻¹ ^ m = (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (m - k) := by
    rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, one_div, ← pow_add, Nat.add_sub_of_le hkm]
  rw [hpow]
  ring

/-- One-sided exact paired Sign test $p$-value, conditioning on the nonzero differences. -/
def pairedSignOneSidedPValue {n : ℕ} (d : Fin n → ℝ) : ℝ :=
  binomialHalfTail (pairedNonzeroCount d) (signTestPlus d)

/-- Definitional equation for `ProbabilityTheory.pairedSignOneSidedPValue`. -/
lemma pairedSignOneSidedPValue_def {n : ℕ} (d : Fin n → ℝ) :
    pairedSignOneSidedPValue d =
      binomialHalfTail (pairedNonzeroCount d) (signTestPlus d) := by rfl

/-- On the zero vector, `ProbabilityTheory.pairedSignOneSidedPValue` equals `1`. -/
@[simp]
lemma pairedSignOneSidedPValue_zero {n : ℕ} :
    pairedSignOneSidedPValue (0 : Fin n → ℝ) = 1 := by
  simp [pairedSignOneSidedPValue_def]

/-- Nonnegativity of `ProbabilityTheory.pairedSignOneSidedPValue`. -/
lemma pairedSignOneSidedPValue_nonneg {n : ℕ} (d : Fin n → ℝ) :
    0 ≤ pairedSignOneSidedPValue d :=
  binomialHalfTail_nonneg _ _

/-- Upper bound `pairedSignOneSidedPValue d ≤ 1`. -/
lemma pairedSignOneSidedPValue_le_one {n : ℕ} (d : Fin n → ℝ) :
    pairedSignOneSidedPValue d ≤ 1 :=
  binomialHalfTail_le_one _ _

/-- Measurability of `ProbabilityTheory.pairedSignOneSidedPValue`. -/
@[fun_prop]
lemma measurable_pairedSignOneSidedPValue {n : ℕ} :
    Measurable (pairedSignOneSidedPValue (n := n)) := by
  have hcomp : pairedSignOneSidedPValue (n := n) =
      (fun p : ℕ × ℕ ↦ binomialHalfTail p.1 p.2) ∘
        fun d : Fin n → ℝ ↦ (pairedNonzeroCount d, signTestPlus d) := by rfl
  rw [hcomp]
  exact Measurable.of_discrete.comp
    (measurable_pairedNonzeroCount.prodMk measurable_signTestPlus)

private lemma filter_pos_coordSignFlip {n : ℕ} (s : Finset (Fin n)) (d : Fin n → ℝ) :
    (Finset.univ.filter fun i ↦ 0 < coordSignFlip s d i) =
      symmDiff (Finset.univ.filter fun i ↦ 0 < d i)
        (s ∩ Finset.univ.filter fun i ↦ d i ≠ 0) := by
  ext i
  rw [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_filter,
    Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, coordSignFlip_apply]
  rcases lt_trichotomy (d i) 0 with hlt | heq | hgt
  · have h1 : ¬ (0 < d i) := not_lt_of_gt hlt
    have h2 : 0 < -d i := neg_pos.2 hlt
    by_cases hi : i ∈ s <;> simp [hi, hlt.ne, h1, h2]
  · simp [heq]
  · have h1 : ¬ (0 < -d i) := not_lt_of_gt (neg_lt_zero.2 hgt)
    by_cases hi : i ∈ s <;> simp [hi, hgt, hgt.ne', h1]

private lemma card_filter_signTestPlus_coordSignFlip {n : ℕ} (d : Fin n → ℝ) :
    (Finset.univ.filter fun s : Finset (Fin n) ↦
        signTestPlus d ≤ signTestPlus (coordSignFlip s d)).card =
      2 ^ (n - pairedNonzeroCount d) *
        ∑ k ∈ Finset.Icc (signTestPlus d) (pairedNonzeroCount d),
          Nat.choose (pairedNonzeroCount d) k := by
  let N : Finset (Fin n) := Finset.univ.filter fun i ↦ d i ≠ 0
  let Z : Finset (Fin n) := Finset.univ.filter fun i ↦ d i = 0
  let P : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < d i
  have hdisj : Disjoint N Z := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h1 h2
  have hunion : N ∪ Z = Finset.univ := by
    ext i; simp only [N, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hcardNZ : N.card + Z.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hZcard : Z.card = n - pairedNonzeroCount d := by
    change Z.card = n - N.card; omega
  have hPN : P ⊆ N := fun i hi ↦ by
    simp only [P, N, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.ne'
  have hsign : ∀ s : Finset (Fin n),
      signTestPlus (coordSignFlip s d) = (symmDiff P (s ∩ N)).card :=
    fun s ↦ by rw [signTestPlus_def, filter_pos_coordSignFlip]
  simp_rw [hsign]
  let S₀ : Finset (Finset (Fin n)) := N.powerset.filter fun t ↦ P.card ≤ t.card
  have hbij :
      (Finset.univ.filter fun s : Finset (Fin n) ↦ P.card ≤ (symmDiff P (s ∩ N)).card).card =
        (S₀ ×ˢ Z.powerset).card := by
    refine Finset.card_bij (fun s _ ↦ (symmDiff P (s ∩ N), s ∩ Z)) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, hs⟩,
        Finset.mem_powerset.2 Finset.inter_subset_right⟩
      intro i hi
      rcases Finset.mem_symmDiff.1 hi with ⟨h1, _⟩ | ⟨h1, _⟩
      exacts [hPN h1, Finset.inter_subset_right h1]
    · intro s₁ _ s₂ _ heq
      have hfst : symmDiff P (s₁ ∩ N) = symmDiff P (s₂ ∩ N) := congrArg Prod.fst heq
      have hsnd : s₁ ∩ Z = s₂ ∩ Z := congrArg Prod.snd heq
      have hN : s₁ ∩ N = s₂ ∩ N := by
        simpa [symmDiff_symmDiff_cancel_left] using congrArg (symmDiff P) hfst
      calc
        s₁ = s₁ ∩ (N ∪ Z) := by rw [hunion, Finset.inter_univ]
        _ = (s₁ ∩ N) ∪ (s₁ ∩ Z) := Finset.inter_union_distrib_left s₁ N Z
        _ = (s₂ ∩ N) ∪ (s₂ ∩ Z) := by rw [hN, hsnd]
        _ = s₂ ∩ (N ∪ Z) := (Finset.inter_union_distrib_left s₂ N Z).symm
        _ = s₂ := by rw [hunion, Finset.inter_univ]
    · rintro ⟨t, u⟩ htu
      rcases Finset.mem_product.1 htu with ⟨ht, hu⟩
      rcases Finset.mem_filter.1 ht with ⟨htN, htcard⟩
      rw [Finset.mem_powerset] at htN hu
      have hinterN : (symmDiff P t ∪ u) ∩ N = symmDiff P t := by
        ext i
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_symmDiff]
        by_cases hiN : i ∈ N
        · have hiu : i ∉ u := fun h ↦ Finset.disjoint_left.1 hdisj hiN (hu h)
          simp [hiN, hiu]
        · have hiP : i ∉ P := fun h ↦ hiN (hPN h)
          have hit : i ∉ t := fun h ↦ hiN (htN h)
          simp [hiN, hiP, hit]
      have hinterZ : (symmDiff P t ∪ u) ∩ Z = u := by
        ext i
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_symmDiff]
        by_cases hiZ : i ∈ Z
        · have hiN : i ∉ N := fun h ↦ Finset.disjoint_left.1 hdisj h hiZ
          have hiP : i ∉ P := fun h ↦ hiN (hPN h)
          have hit : i ∉ t := fun h ↦ hiN (htN h)
          simp [hiZ, hiP, hit]
        · have hiu : i ∉ u := fun h ↦ hiZ (hu h)
          simp [hiZ, hiu]
      refine ⟨symmDiff P t ∪ u, ?_, Prod.ext ?_ hinterZ⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinterN,
          symmDiff_symmDiff_cancel_left]
        exact htcard
      · rw [hinterN, symmDiff_symmDiff_cancel_left]
  have hS₀ : S₀ = (Finset.Icc P.card N.card).biUnion (Finset.powersetCard · N) := by
    ext t
    simp only [S₀, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨htN, hcard⟩ ↦ ⟨t.card, ⟨hcard, Finset.card_le_card htN⟩, htN, rfl⟩,
      fun ⟨_, ⟨h1, _⟩, htN, rfl⟩ ↦ ⟨htN, h1⟩⟩
  have hS₀_card : S₀.card = ∑ k ∈ Finset.Icc P.card N.card, Nat.choose N.card k := by
    rw [hS₀, Finset.card_biUnion]
    · simp [Finset.card_powersetCard]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      rw [Finset.mem_powersetCard] at hs₁ hs₂
      exact hne (hs₁.2.symm.trans hs₂.2)
  change (Finset.univ.filter fun s : Finset (Fin n) ↦ P.card ≤ (symmDiff P (s ∩ N)).card).card = _
  rw [hbij, Finset.card_product, Finset.card_powerset, hZcard, hS₀_card, mul_comm]
  rfl

/-- Exact identification of `ProbabilityTheory.pairedSignOneSidedPValue` as a coordinatewise
sign-flip `ProbabilityTheory.groupRandomizationPValue`. -/
theorem pairedSignOneSidedPValue_eq_groupRandomizationPValue {n : ℕ} (d : Fin n → ℝ) :
    pairedSignOneSidedPValue d =
      groupRandomizationPValue (Fin n → ℤˣ) (fun x ↦ (signTestPlus x : ℝ)) d := by
  rw [pairedSignOneSidedPValue_def, groupRandomizationPValue_def, card_signFlipGroup]
  have hcard : (Finset.univ.filter fun u : Fin n → ℤˣ ↦
        (signTestPlus d : ℝ) ≤ (signTestPlus (u • d) : ℝ)).card =
      (Finset.univ.filter fun s : Finset (Fin n) ↦
        signTestPlus d ≤ signTestPlus (coordSignFlip s d)).card := by
    refine Finset.card_bij (fun u _ ↦ (signFlipEquiv n).symm u)
      (fun u hu ↦ ?_)
      (fun _ _ _ _ heq ↦ (signFlipEquiv n).symm.injective heq)
      (fun s hs ↦ ⟨signFlipEquiv n s, ?_, (signFlipEquiv n).left_inv s⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_le] at hu ⊢
      rwa [← signFlipEquiv_smul, (signFlipEquiv n).apply_symm_apply]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_le] at hs ⊢
      rwa [signFlipEquiv_smul]
  rw [hcard, card_filter_signTestPlus_coordSignFlip]
  have hm : pairedNonzeroCount d ≤ n := by
    rw [pairedNonzeroCount_def]
    exact (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin n)
  have hpow : (2 : ℝ) ^ n =
      (2 : ℝ) ^ pairedNonzeroCount d * (2 : ℝ) ^ (n - pairedNonzeroCount d) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  rw [binomialHalfTail_def]
  push_cast
  rw [hpow, eq_div_iff (by positivity)]
  have hcancel : (2 : ℝ)⁻¹ ^ pairedNonzeroCount d * (2 : ℝ) ^ pairedNonzeroCount d = 1 := by
    rw [← mul_pow]; norm_num
  calc
    (2 : ℝ)⁻¹ ^ pairedNonzeroCount d *
        (∑ k ∈ Finset.Icc (signTestPlus d) (pairedNonzeroCount d),
          ((pairedNonzeroCount d).choose k : ℝ)) *
        ((2 : ℝ) ^ pairedNonzeroCount d * (2 : ℝ) ^ (n - pairedNonzeroCount d))
      = ((2 : ℝ)⁻¹ ^ pairedNonzeroCount d * (2 : ℝ) ^ pairedNonzeroCount d) *
          ((2 : ℝ) ^ (n - pairedNonzeroCount d) *
            ∑ k ∈ Finset.Icc (signTestPlus d) (pairedNonzeroCount d),
              ((pairedNonzeroCount d).choose k : ℝ)) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- Null Type I error calibration for `ProbabilityTheory.pairedSignOneSidedPValue` under
coordinatewise sign-flip invariance. -/
theorem measureReal_pairedSignOneSidedPValue_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {D : Ω → Fin n → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hD : Measurable D)
    (hinv : IsSignFlipInvariant D μ) {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairedSignOneSidedPValue (D ω) ≤ α} ≤ α := by
  simp_rw [pairedSignOneSidedPValue_eq_groupRandomizationPValue]
  have hmeas : Measurable (fun x : Fin n → ℝ ↦ (signTestPlus x : ℝ)) :=
    Measurable.of_discrete.comp measurable_signTestPlus
  exact measureReal_groupRandomizationPValue_le (Fin n → ℤˣ)
    (T := fun x : Fin n → ℝ ↦ (signTestPlus x : ℝ)) hD hmeas
    (isSignFlipInvariant_smul hinv) hα

/-- Two-sided exact paired Sign test $p$-value
$\min(1,\, 2 \min(p_+(d),\, p_+(-d)))$. -/
def pairedSignTwoSidedPValue {n : ℕ} (d : Fin n → ℝ) : ℝ :=
  min 1 (2 * min (pairedSignOneSidedPValue d) (pairedSignOneSidedPValue (-d)))

/-- Definitional equation for `ProbabilityTheory.pairedSignTwoSidedPValue`. -/
lemma pairedSignTwoSidedPValue_def {n : ℕ} (d : Fin n → ℝ) :
    pairedSignTwoSidedPValue d =
      min 1 (2 * min (pairedSignOneSidedPValue d) (pairedSignOneSidedPValue (-d))) := by rfl

/-- Symmetry of `ProbabilityTheory.pairedSignTwoSidedPValue` under negation. -/
@[simp]
lemma pairedSignTwoSidedPValue_neg {n : ℕ} (d : Fin n → ℝ) :
    pairedSignTwoSidedPValue (-d) = pairedSignTwoSidedPValue d := by
  rw [pairedSignTwoSidedPValue_def, pairedSignTwoSidedPValue_def, neg_neg,
    min_comm (pairedSignOneSidedPValue (-d)) (pairedSignOneSidedPValue d)]

/-- On the zero vector, `ProbabilityTheory.pairedSignTwoSidedPValue` equals `1`. -/
@[simp]
lemma pairedSignTwoSidedPValue_zero {n : ℕ} :
    pairedSignTwoSidedPValue (0 : Fin n → ℝ) = 1 := by
  simp [pairedSignTwoSidedPValue_def]

/-- Nonnegativity of `ProbabilityTheory.pairedSignTwoSidedPValue`. -/
lemma pairedSignTwoSidedPValue_nonneg {n : ℕ} (d : Fin n → ℝ) :
    0 ≤ pairedSignTwoSidedPValue d := by
  rw [pairedSignTwoSidedPValue_def]
  exact le_min zero_le_one
    (mul_nonneg (by norm_num) (le_min (pairedSignOneSidedPValue_nonneg _)
      (pairedSignOneSidedPValue_nonneg _)))

/-- Upper bound `pairedSignTwoSidedPValue d ≤ 1`. -/
lemma pairedSignTwoSidedPValue_le_one {n : ℕ} (d : Fin n → ℝ) :
    pairedSignTwoSidedPValue d ≤ 1 :=
  min_le_left _ _

/-- Measurability of `ProbabilityTheory.pairedSignTwoSidedPValue`. -/
@[fun_prop]
lemma measurable_pairedSignTwoSidedPValue {n : ℕ} :
    Measurable (pairedSignTwoSidedPValue (n := n)) := by
  have hcomp : pairedSignTwoSidedPValue (n := n) =
      fun d ↦ min 1 (2 * min (pairedSignOneSidedPValue d) (pairedSignOneSidedPValue (-d))) := by rfl
  rw [hcomp]
  exact measurable_const.min (measurable_const.mul (measurable_pairedSignOneSidedPValue.min
    (measurable_pairedSignOneSidedPValue.comp measurable_neg)))

/-- Null Type I error calibration for `ProbabilityTheory.pairedSignTwoSidedPValue` under
coordinatewise sign-flip invariance. -/
theorem measureReal_pairedSignTwoSidedPValue_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {D : Ω → Fin n → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hD : Measurable D)
    (hinv : IsSignFlipInvariant D μ) {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairedSignTwoSidedPValue (D ω) ≤ α} ≤ α := by
  simp_rw [pairedSignTwoSidedPValue_def]
  exact measureReal_twoSidedPValue_le_of_oneSided pairedSignOneSidedPValue
    (fun D' μ' _ hD' hinv' α' hα' ↦ measureReal_pairedSignOneSidedPValue_le hD' hinv' hα')
    hD hinv hα

/-- Null Type I error calibration for `ProbabilityTheory.pairedSignOneSidedPValue` under mutually
independent symmetric coordinates. -/
theorem measureReal_pairedSignOneSidedPValue_le_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {D : Fin n → Ω → ℝ} {μ : Measure Ω} (hind : iIndepFun D μ)
    (hD : ∀ i, Measurable (D i))
    (hsym : ∀ i, Measure.map (fun ω ↦ -D i ω) μ = Measure.map (D i) μ)
    {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairedSignOneSidedPValue (fun i ↦ D i ω) ≤ α} ≤ α :=
  have _ : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  measureReal_pairedSignOneSidedPValue_le (Measurable.of_eval hD)
    (isSignFlipInvariant_of_iIndepFun hind hD hsym) hα

/-- Null Type I error calibration for `ProbabilityTheory.pairedSignTwoSidedPValue` under mutually
independent symmetric coordinates. -/
theorem measureReal_pairedSignTwoSidedPValue_le_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {D : Fin n → Ω → ℝ} {μ : Measure Ω} (hind : iIndepFun D μ)
    (hD : ∀ i, Measurable (D i))
    (hsym : ∀ i, Measure.map (fun ω ↦ -D i ω) μ = Measure.map (D i) μ)
    {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairedSignTwoSidedPValue (fun i ↦ D i ω) ≤ α} ≤ α :=
  have _ : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  measureReal_pairedSignTwoSidedPValue_le (Measurable.of_eval hD)
    (isSignFlipInvariant_of_iIndepFun hind hD hsym) hα

end PairedSignTest

section PairedWilcoxonTest

/-- Exact mid-rank of `|d i|` among the nonzero coordinates of `d : Fin n → ℝ`, returning `0` when
`d i = 0`. -/
def absMidRank {n : ℕ} (d : Fin n → ℝ) (i : Fin n) : ℝ :=
  if d i = 0 then 0
  else
    (((Finset.univ.filter fun j ↦ d j ≠ 0 ∧ |d j| < |d i|).card : ℝ) +
      ((Finset.univ.filter fun j ↦ d j ≠ 0 ∧ |d j| ≤ |d i|).card : ℝ) + 1) / 2

/-- Definitional equation for `ProbabilityTheory.absMidRank`. -/
lemma absMidRank_def {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    absMidRank d i = if d i = 0 then 0
      else (((Finset.univ.filter fun j ↦ d j ≠ 0 ∧ |d j| < |d i|).card : ℝ) +
        ((Finset.univ.filter fun j ↦ d j ≠ 0 ∧ |d j| ≤ |d i|).card : ℝ) + 1) / 2 := by rfl

/-- On the zero vector, `ProbabilityTheory.absMidRank` vanishes. -/
lemma absMidRank_zero_left {n : ℕ} (i : Fin n) : absMidRank (0 : Fin n → ℝ) i = 0 := by
  simp [absMidRank_def]

/-- On any coordinate with `d i = 0`, `ProbabilityTheory.absMidRank` vanishes. -/
@[simp]
lemma absMidRank_of_eq_zero {n : ℕ} {d : Fin n → ℝ} {i : Fin n} (h : d i = 0) :
    absMidRank d i = 0 := by
  simp [absMidRank_def, h]

/-- Negation preserves `ProbabilityTheory.absMidRank`. -/
@[simp]
lemma absMidRank_neg {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    absMidRank (-d) i = absMidRank d i := by
  simp only [absMidRank_def, Pi.neg_apply, neg_eq_zero, neg_ne_zero, abs_neg]

/-- Coordinatewise sign flips preserve `ProbabilityTheory.absMidRank`. -/
@[simp]
lemma absMidRank_coordSignFlip {n : ℕ} (s : Finset (Fin n)) (d : Fin n → ℝ) (i : Fin n) :
    absMidRank (coordSignFlip s d) i = absMidRank d i := by
  simp only [absMidRank_def, coordSignFlip_eq_zero_iff, ne_eq, abs_coordSignFlip]

/-- Nonnegativity of `ProbabilityTheory.absMidRank`. -/
lemma absMidRank_nonneg {n : ℕ} (d : Fin n → ℝ) (i : Fin n) : 0 ≤ absMidRank d i := by
  rw [absMidRank_def]; split_ifs <;> positivity

/-- On any nonzero coordinate, `ProbabilityTheory.absMidRank` is at least `1`. -/
lemma one_le_absMidRank_of_ne_zero {n : ℕ} {d : Fin n → ℝ} {i : Fin n} (hi : d i ≠ 0) :
    1 ≤ absMidRank d i := by
  rw [absMidRank_def, ite_eq_right_iff.2 fun h ↦ False.elim (hi h)]
  have h1 : 1 ≤ (Finset.univ.filter fun j ↦ d j ≠ 0 ∧ |d j| ≤ |d i|).card :=
    Finset.one_le_card.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi, le_rfl⟩⟩
  have h1r : (1 : ℝ) ≤ (Finset.univ.filter fun j ↦ d j ≠ 0 ∧ |d j| ≤ |d i|).card := by
    exact_mod_cast h1
  linarith [Nat.cast_nonneg (α := ℝ) (Finset.univ.filter fun j ↦ d j ≠ 0 ∧ |d j| < |d i|).card]

/-- When no nonzero coordinate ties with `|d i|`, `ProbabilityTheory.absMidRank d i` equals the
strict integer rank `|{j : d j ≠ 0 ∧ |d j| ≤ |d i|}|`. -/
theorem absMidRank_eq_of_no_ties {n : ℕ} {d : Fin n → ℝ} {i : Fin n} (hi : d i ≠ 0)
    (hties : ∀ j, d j ≠ 0 → |d j| = |d i| → j = i) :
    absMidRank d i =
      ((Finset.univ.filter fun j ↦ d j ≠ 0 ∧ |d j| ≤ |d i|).card : ℝ) := by
  rw [absMidRank_def, ite_eq_right_iff.2 fun h ↦ False.elim (hi h)]
  have hins : (Finset.univ.filter fun j ↦ d j ≠ 0 ∧ |d j| ≤ |d i|) =
      insert i (Finset.univ.filter fun j ↦ d j ≠ 0 ∧ |d j| < |d i|) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    refine ⟨fun ⟨hj, hle⟩ ↦ (hle.lt_or_eq).elim (fun hlt ↦ Or.inr ⟨hj, hlt⟩)
      (fun heq ↦ Or.inl (hties j hj heq)), ?_⟩
    rintro (rfl | ⟨hj, hlt⟩)
    exacts [⟨hi, le_rfl⟩, ⟨hj, hlt.le⟩]
  have hnot : i ∉ Finset.univ.filter fun j ↦ d j ≠ 0 ∧ |d j| < |d i| := by
    simp
  rw [hins, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
  ring

/-- When every coordinate of `d : Fin n → ℝ` is nonzero, the zero-dropping mid-rank
`ProbabilityTheory.absMidRank d i` agrees with `ProbabilityTheory.sampleRank (fun j ↦ |d j|) i`.
In general, `absMidRank` assigns `0` to zero coordinates and ranks only nonzero magnitudes. -/
theorem absMidRank_eq_sampleRank {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) (i : Fin n) :
    absMidRank d i = sampleRank (fun j ↦ |d j|) i := by
  rw [absMidRank_def, sampleRank_def, ite_eq_right_iff.2 fun h ↦ False.elim (hd i h)]
  have hlt : (Finset.univ.filter fun j : Fin n ↦ d j ≠ 0 ∧ |d j| < |d i|).card =
      #{j : Fin n | |d j| < |d i|} := by
    congr 1; ext j; simp [hd j]
  have hle : (Finset.univ.filter fun j : Fin n ↦ d j ≠ 0 ∧ |d j| ≤ |d i|).card =
      #{j : Fin n | |d j| < |d i|} + #{j : Fin n | |d j| = |d i|} := by
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ |d j| < |d i|)
        (Finset.univ.filter fun j : Fin n ↦ |d j| = |d i|) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      exact hj1.ne hj2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun ⟨_, h⟩ ↦ h.lt_or_eq, fun h ↦ ⟨hd j, h.elim le_of_lt le_of_eq⟩⟩
  rw [hlt, hle]; push_cast; ring

/-- Measurability of `d ↦ absMidRank d i`. -/
@[fun_prop]
lemma measurable_absMidRank {n : ℕ} (i : Fin n) :
    Measurable (fun d : Fin n → ℝ ↦ absMidRank d i) := by
  simp_rw [absMidRank_def]
  refine Measurable.ite ((measurableSet_singleton 0).preimage (measurable_pi_apply i))
    measurable_const ?_
  have habs : ∀ k : Fin n, Measurable fun d : Fin n → ℝ ↦ |d k| :=
    fun k ↦ continuous_abs.measurable.comp (measurable_pi_apply k)
  have hlt : Measurable fun d : Fin n → ℝ ↦
      (Finset.univ.filter fun j ↦ d j ≠ 0 ∧ |d j| < |d i|).card :=
    measurable_card_filter_univ fun j ↦
      ((measurableSet_singleton 0).compl.preimage (measurable_pi_apply j)).inter
        (measurableSet_lt (habs j) (habs i))
  have hle : Measurable fun d : Fin n → ℝ ↦
      (Finset.univ.filter fun j ↦ d j ≠ 0 ∧ |d j| ≤ |d i|).card :=
    measurable_card_filter_univ fun j ↦
      ((measurableSet_singleton 0).compl.preimage (measurable_pi_apply j)).inter
        (measurableSet_le (habs j) (habs i))
  exact (((measurable_from_top.comp hlt).add (measurable_from_top.comp hle)).add
    measurable_const).div_const 2

/-- Paired Wilcoxon signed-rank statistic $W^+(d) = \sum_{i : d_i > 0} \mathrm{rank}(|d_i|)$. -/
def pairedWilcoxonStat {n : ℕ} (d : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, if 0 < d i then absMidRank d i else 0

/-- Definitional equation for `ProbabilityTheory.pairedWilcoxonStat`. -/
lemma pairedWilcoxonStat_def {n : ℕ} (d : Fin n → ℝ) :
    pairedWilcoxonStat d = ∑ i : Fin n, if 0 < d i then absMidRank d i else 0 := by rfl

/-- On the zero vector, `ProbabilityTheory.pairedWilcoxonStat` vanishes. -/
@[simp]
lemma pairedWilcoxonStat_zero {n : ℕ} : pairedWilcoxonStat (0 : Fin n → ℝ) = 0 := by
  rw [pairedWilcoxonStat_def]
  simp

/-- Nonnegativity of `ProbabilityTheory.pairedWilcoxonStat`. -/
lemma pairedWilcoxonStat_nonneg {n : ℕ} (d : Fin n → ℝ) : 0 ≤ pairedWilcoxonStat d := by
  rw [pairedWilcoxonStat_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  exacts [absMidRank_nonneg d i, le_rfl]

/-- Conservation identity $W^+(d) + W^+(-d) = \sum_i \mathrm{rank}(|d_i|)$ for arbitrary ties and
zeros. -/
theorem pairedWilcoxonStat_add_neg {n : ℕ} (d : Fin n → ℝ) :
    pairedWilcoxonStat d + pairedWilcoxonStat (-d) = ∑ i : Fin n, absMidRank d i := by
  rw [pairedWilcoxonStat_def, pairedWilcoxonStat_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.neg_apply, absMidRank_neg]
  rcases lt_trichotomy (d i) 0 with hlt | heq | hgt
  · have hpos : 0 < -d i := neg_pos.2 hlt
    simp [not_lt_of_gt hlt, hpos]
  · simp [heq]
  · have hneg : ¬ (0 < -d i) := not_lt_of_gt (neg_lt_zero.2 hgt)
    simp [hgt, hneg]

/-- When every coordinate `d i` is nonzero, the zero-dropping Wilcoxon signed-rank statistic
`ProbabilityTheory.pairedWilcoxonStat d` agrees with `ProbabilityTheory.wilcoxonSignedRankPlus d`
(while `pairedWilcoxonStat` handles zeros by dropping them before ranking). -/
theorem pairedWilcoxonStat_eq_wilcoxonSignedRankPlus {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ i, d i ≠ 0) :
    pairedWilcoxonStat d = wilcoxonSignedRankPlus d := by
  rw [pairedWilcoxonStat_def, wilcoxonSignedRankPlus_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · exact absMidRank_eq_sampleRank hd i
  · rfl

/-- Measurability of `ProbabilityTheory.pairedWilcoxonStat`. -/
@[fun_prop]
lemma measurable_pairedWilcoxonStat {n : ℕ} :
    Measurable (pairedWilcoxonStat (n := n)) := by
  have hcomp : pairedWilcoxonStat (n := n) =
      fun d ↦ ∑ i : Fin n, if 0 < d i then absMidRank d i else 0 := by rfl
  rw [hcomp]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
    (measurable_absMidRank i) measurable_const

/-- One-sided exact paired Wilcoxon signed-rank $p$-value under coordinatewise sign flips. -/
def pairedWilcoxonOneSidedPValue {n : ℕ} (d : Fin n → ℝ) : ℝ :=
  ((Finset.univ.filter fun s : Finset (Fin n) ↦
    pairedWilcoxonStat d ≤ pairedWilcoxonStat (coordSignFlip s d)).card : ℝ) / (2 ^ n : ℝ)

/-- Definitional equation for `ProbabilityTheory.pairedWilcoxonOneSidedPValue`. -/
lemma pairedWilcoxonOneSidedPValue_def {n : ℕ} (d : Fin n → ℝ) :
    pairedWilcoxonOneSidedPValue d =
      ((Finset.univ.filter fun s : Finset (Fin n) ↦
        pairedWilcoxonStat d ≤ pairedWilcoxonStat (coordSignFlip s d)).card : ℝ) /
          (2 ^ n : ℝ) := by rfl

/-- On the zero vector, `ProbabilityTheory.pairedWilcoxonOneSidedPValue` equals `1`. -/
@[simp]
lemma pairedWilcoxonOneSidedPValue_zero {n : ℕ} :
    pairedWilcoxonOneSidedPValue (0 : Fin n → ℝ) = 1 := by
  rw [pairedWilcoxonOneSidedPValue_def]
  have hfilt : (Finset.univ.filter fun s : Finset (Fin n) ↦
      pairedWilcoxonStat (0 : Fin n → ℝ) ≤ pairedWilcoxonStat (coordSignFlip s 0)) =
      Finset.univ := by
    refine Finset.filter_true_of_mem fun s _ ↦ ?_
    have h0 : coordSignFlip s (0 : Fin n → ℝ) = 0 := by
      ext i; by_cases hi : i ∈ s <;> simp [coordSignFlip_apply, hi]
    rw [h0]
  rw [hfilt, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  push_cast
  exact div_self (by positivity)

/-- Nonnegativity of `ProbabilityTheory.pairedWilcoxonOneSidedPValue`. -/
lemma pairedWilcoxonOneSidedPValue_nonneg {n : ℕ} (d : Fin n → ℝ) :
    0 ≤ pairedWilcoxonOneSidedPValue d := by
  rw [pairedWilcoxonOneSidedPValue_def]; positivity

/-- Upper bound `pairedWilcoxonOneSidedPValue d ≤ 1`. -/
lemma pairedWilcoxonOneSidedPValue_le_one {n : ℕ} (d : Fin n → ℝ) :
    pairedWilcoxonOneSidedPValue d ≤ 1 := by
  rw [pairedWilcoxonOneSidedPValue_def, div_le_one (by positivity)]
  have hle : (Finset.univ.filter fun s : Finset (Fin n) ↦
      pairedWilcoxonStat d ≤ pairedWilcoxonStat (coordSignFlip s d)).card ≤ 2 ^ n := by
    calc
      _ ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_filter_le Finset.univ _
      _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  exact_mod_cast hle

/-- Exact identification of `ProbabilityTheory.pairedWilcoxonOneSidedPValue` as a coordinatewise
sign-flip `ProbabilityTheory.groupRandomizationPValue`. -/
theorem pairedWilcoxonOneSidedPValue_eq_groupRandomizationPValue {n : ℕ} (d : Fin n → ℝ) :
    pairedWilcoxonOneSidedPValue d =
      groupRandomizationPValue (Fin n → ℤˣ) pairedWilcoxonStat d := by
  rw [pairedWilcoxonOneSidedPValue_def, groupRandomizationPValue_def, card_signFlipGroup,
    Nat.cast_pow, Nat.cast_ofNat]
  congr 2
  symm
  refine Finset.card_bij (fun u _ ↦ (signFlipEquiv n).symm u)
    (fun u hu ↦ ?_)
    (fun _ _ _ _ heq ↦ (signFlipEquiv n).symm.injective heq)
    (fun s hs ↦ ⟨signFlipEquiv n s, ?_, (signFlipEquiv n).left_inv s⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rwa [← signFlipEquiv_smul, (signFlipEquiv n).apply_symm_apply]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rwa [signFlipEquiv_smul]

/-- Measurability of `ProbabilityTheory.pairedWilcoxonOneSidedPValue`. -/
@[fun_prop]
lemma measurable_pairedWilcoxonOneSidedPValue {n : ℕ} :
    Measurable (pairedWilcoxonOneSidedPValue (n := n)) := by
  have hcomp : pairedWilcoxonOneSidedPValue (n := n) =
      groupRandomizationPValue (Fin n → ℤˣ) pairedWilcoxonStat :=
    funext pairedWilcoxonOneSidedPValue_eq_groupRandomizationPValue
  rw [hcomp]
  exact measurable_groupRandomizationPValue (Fin n → ℤˣ) measurable_pairedWilcoxonStat

/-- Null Type I error calibration for `ProbabilityTheory.pairedWilcoxonOneSidedPValue` under
coordinatewise sign-flip invariance. -/
theorem measureReal_pairedWilcoxonOneSidedPValue_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {D : Ω → Fin n → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hD : Measurable D)
    (hinv : IsSignFlipInvariant D μ) {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairedWilcoxonOneSidedPValue (D ω) ≤ α} ≤ α := by
  simp_rw [pairedWilcoxonOneSidedPValue_eq_groupRandomizationPValue]
  exact measureReal_groupRandomizationPValue_le (Fin n → ℤˣ)
    (T := (pairedWilcoxonStat : (Fin n → ℝ) → ℝ)) hD
    (measurable_pairedWilcoxonStat (n := n)) (isSignFlipInvariant_smul hinv) hα

/-- Two-sided exact paired Wilcoxon signed-rank $p$-value
$\min(1,\, 2 \min(p_{W,+}(d),\, p_{W,+}(-d)))$. -/
def pairedWilcoxonTwoSidedPValue {n : ℕ} (d : Fin n → ℝ) : ℝ :=
  min 1 (2 * min (pairedWilcoxonOneSidedPValue d) (pairedWilcoxonOneSidedPValue (-d)))

/-- Definitional equation for `ProbabilityTheory.pairedWilcoxonTwoSidedPValue`. -/
lemma pairedWilcoxonTwoSidedPValue_def {n : ℕ} (d : Fin n → ℝ) :
    pairedWilcoxonTwoSidedPValue d =
      min 1 (2 * min (pairedWilcoxonOneSidedPValue d) (pairedWilcoxonOneSidedPValue (-d))) := by rfl

/-- Symmetry of `ProbabilityTheory.pairedWilcoxonTwoSidedPValue` under negation. -/
@[simp]
lemma pairedWilcoxonTwoSidedPValue_neg {n : ℕ} (d : Fin n → ℝ) :
    pairedWilcoxonTwoSidedPValue (-d) = pairedWilcoxonTwoSidedPValue d := by
  rw [pairedWilcoxonTwoSidedPValue_def, pairedWilcoxonTwoSidedPValue_def, neg_neg,
    min_comm (pairedWilcoxonOneSidedPValue (-d)) (pairedWilcoxonOneSidedPValue d)]

/-- On the zero vector, `ProbabilityTheory.pairedWilcoxonTwoSidedPValue` equals `1`. -/
@[simp]
lemma pairedWilcoxonTwoSidedPValue_zero {n : ℕ} :
    pairedWilcoxonTwoSidedPValue (0 : Fin n → ℝ) = 1 := by
  simp [pairedWilcoxonTwoSidedPValue_def]

/-- Nonnegativity of `ProbabilityTheory.pairedWilcoxonTwoSidedPValue`. -/
lemma pairedWilcoxonTwoSidedPValue_nonneg {n : ℕ} (d : Fin n → ℝ) :
    0 ≤ pairedWilcoxonTwoSidedPValue d := by
  rw [pairedWilcoxonTwoSidedPValue_def]
  exact le_min zero_le_one
    (mul_nonneg (by norm_num) (le_min (pairedWilcoxonOneSidedPValue_nonneg _)
      (pairedWilcoxonOneSidedPValue_nonneg _)))

/-- Upper bound `pairedWilcoxonTwoSidedPValue d ≤ 1`. -/
lemma pairedWilcoxonTwoSidedPValue_le_one {n : ℕ} (d : Fin n → ℝ) :
    pairedWilcoxonTwoSidedPValue d ≤ 1 :=
  min_le_left _ _

/-- Measurability of `ProbabilityTheory.pairedWilcoxonTwoSidedPValue`. -/
@[fun_prop]
lemma measurable_pairedWilcoxonTwoSidedPValue {n : ℕ} :
    Measurable (pairedWilcoxonTwoSidedPValue (n := n)) := by
  have hcomp : pairedWilcoxonTwoSidedPValue (n := n) =
      fun d ↦ min 1
        (2 * min (pairedWilcoxonOneSidedPValue d) (pairedWilcoxonOneSidedPValue (-d))) := by rfl
  rw [hcomp]
  exact measurable_const.min (measurable_const.mul
    (measurable_pairedWilcoxonOneSidedPValue.min
      (measurable_pairedWilcoxonOneSidedPValue.comp measurable_neg)))

/-- Null Type I error calibration for `ProbabilityTheory.pairedWilcoxonTwoSidedPValue` under
coordinatewise sign-flip invariance. -/
theorem measureReal_pairedWilcoxonTwoSidedPValue_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {D : Ω → Fin n → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hD : Measurable D)
    (hinv : IsSignFlipInvariant D μ) {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairedWilcoxonTwoSidedPValue (D ω) ≤ α} ≤ α := by
  simp_rw [pairedWilcoxonTwoSidedPValue_def]
  exact measureReal_twoSidedPValue_le_of_oneSided pairedWilcoxonOneSidedPValue
    (fun D' μ' _ hD' hinv' α' hα' ↦ measureReal_pairedWilcoxonOneSidedPValue_le hD' hinv' hα')
    hD hinv hα

/-- Null Type I error calibration for `ProbabilityTheory.pairedWilcoxonOneSidedPValue` under
mutually independent symmetric coordinates. -/
theorem measureReal_pairedWilcoxonOneSidedPValue_le_of_iIndepFun {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} {D : Fin n → Ω → ℝ} {μ : Measure Ω} (hind : iIndepFun D μ)
    (hD : ∀ i, Measurable (D i))
    (hsym : ∀ i, Measure.map (fun ω ↦ -D i ω) μ = Measure.map (D i) μ)
    {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairedWilcoxonOneSidedPValue (fun i ↦ D i ω) ≤ α} ≤ α :=
  have _ : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  measureReal_pairedWilcoxonOneSidedPValue_le (Measurable.of_eval hD)
    (isSignFlipInvariant_of_iIndepFun hind hD hsym) hα

/-- Null Type I error calibration for `ProbabilityTheory.pairedWilcoxonTwoSidedPValue` under
mutually independent symmetric coordinates. -/
theorem measureReal_pairedWilcoxonTwoSidedPValue_le_of_iIndepFun {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} {D : Fin n → Ω → ℝ} {μ : Measure Ω} (hind : iIndepFun D μ)
    (hD : ∀ i, Measurable (D i))
    (hsym : ∀ i, Measure.map (fun ω ↦ -D i ω) μ = Measure.map (D i) μ)
    {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairedWilcoxonTwoSidedPValue (fun i ↦ D i ω) ≤ α} ≤ α :=
  have _ : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  measureReal_pairedWilcoxonTwoSidedPValue_le (Measurable.of_eval hD)
    (isSignFlipInvariant_of_iIndepFun hind hD hsym) hα

end PairedWilcoxonTest

section GlobalSignFlipAndCounterexample

/-- Global sign-flip one-sided randomization $p$-value over the two-element group $\{\pm 1\}$:
`1` when `T d ≤ T (-d)` and `1 / 2` when `T (-d) < T d`. -/
def globalSignFlipOneSidedPValue {E : Type*} [Neg E] (T : E → ℝ) (d : E) : ℝ :=
  if T d ≤ T (-d) then 1 else 1 / 2

/-- Definitional equation for `ProbabilityTheory.globalSignFlipOneSidedPValue`. -/
lemma globalSignFlipOneSidedPValue_def {E : Type*} [Neg E] (T : E → ℝ) (d : E) :
    globalSignFlipOneSidedPValue T d = if T d ≤ T (-d) then 1 else 1 / 2 := by rfl

/-- Evaluation of `ProbabilityTheory.globalSignFlipOneSidedPValue`. -/
@[simp, grind =]
lemma globalSignFlipOneSidedPValue_apply {E : Type*} [Neg E] (T : E → ℝ) (d : E) :
    globalSignFlipOneSidedPValue T d = if T d ≤ T (-d) then 1 else 1 / 2 := by rfl

/-- Nonnegativity of `ProbabilityTheory.globalSignFlipOneSidedPValue`. -/
lemma globalSignFlipOneSidedPValue_nonneg {E : Type*} [Neg E] (T : E → ℝ) (d : E) :
    0 ≤ globalSignFlipOneSidedPValue T d := by
  rw [globalSignFlipOneSidedPValue_def]; split_ifs <;> norm_num

/-- Upper bound `globalSignFlipOneSidedPValue T d ≤ 1`. -/
lemma globalSignFlipOneSidedPValue_le_one {E : Type*} [Neg E] (T : E → ℝ) (d : E) :
    globalSignFlipOneSidedPValue T d ≤ 1 := by
  rw [globalSignFlipOneSidedPValue_def]; split_ifs <;> norm_num

/-- Measurability of `ProbabilityTheory.globalSignFlipOneSidedPValue T` for measurable `T`. -/
@[fun_prop]
lemma measurable_globalSignFlipOneSidedPValue {E : Type*} [MeasurableSpace E] [Neg E]
    [MeasurableNeg E] {T : E → ℝ} (hT : Measurable T) :
    Measurable (globalSignFlipOneSidedPValue T) := by
  have hcomp : globalSignFlipOneSidedPValue T = fun d ↦ if T d ≤ T (-d) then 1 else 1 / 2 := rfl
  rw [hcomp]
  exact Measurable.ite (measurableSet_le hT (hT.comp measurable_neg))
    measurable_const measurable_const

/-- Null Type I error calibration for `ProbabilityTheory.globalSignFlipOneSidedPValue` under
global sign-flip invariance. -/
theorem measureReal_globalSignFlipOneSidedPValue_le {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [InvolutiveNeg E] [MeasurableNeg E]
    {D : Ω → E} {T : E → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hD : Measurable D) (hT : Measurable T) (hinv : IsGlobalSignFlipInvariant D μ)
    {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | globalSignFlipOneSidedPValue T (D ω) ≤ α} ≤ α := by
  rcases lt_or_ge α (1 / 2) with hα_half | hα_half
  · have hempty : {ω | globalSignFlipOneSidedPValue T (D ω) ≤ α} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        globalSignFlipOneSidedPValue_apply]
      split_ifs <;> linarith
    rw [hempty, measureReal_empty]
    exact hα
  · rcases le_or_gt 1 α with hα1 | hα1
    · exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ |>.trans hα1
    · let A : Set Ω := {ω | T (-D ω) < T (D ω)}
      let B : Set Ω := {ω | T (D ω) < T (-D ω)}
      have hB_meas : MeasurableSet B :=
        measurableSet_lt (hT.comp hD) (hT.comp (measurable_neg.comp hD))
      have hdisj : Disjoint A B := Set.disjoint_left.2 fun ω h1 h2 ↦
        lt_asymm (by simpa [A] using h1) (by simpa [B] using h2)
      have hset : {ω | globalSignFlipOneSidedPValue T (D ω) ≤ α} = A := by
        ext ω
        simp only [Set.mem_ofPred_eq, A, globalSignFlipOneSidedPValue_apply]
        split_ifs with hle
        · exact ⟨fun h ↦ False.elim (not_le_of_gt hα1 h), fun h ↦ False.elim (not_lt_of_ge hle h)⟩
        · exact ⟨fun _ ↦ lt_of_not_ge hle, fun _ ↦ hα_half⟩
      have hBA : μ.real B = μ.real A := by
        have hpre : B = (Neg.neg ∘ D) ⁻¹' {x | T (-x) < T x} := by
          ext ω; simp [B]
        have hpreA : A = D ⁻¹' {x | T (-x) < T x} := rfl
        have hX_meas : MeasurableSet {x : E | T (-x) < T x} :=
          measurableSet_lt (hT.comp measurable_neg) hT
        rw [hpre, hpreA, Measure.real, Measure.real,
          ← Measure.map_apply (measurable_neg.comp hD) hX_meas,
          ← Measure.map_apply hD hX_meas]
        change (Measure.map (fun ω ↦ -D ω) μ {x | T (-x) < T x}).toReal =
          (Measure.map D μ {x | T (-x) < T x}).toReal
        rw [hinv]
      have hadd : μ.real A + μ.real B ≤ 1 := by
        rw [← measureReal_union hdisj hB_meas]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      rw [hset]
      linarith

private lemma map_equiv_count {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (e : α ≃ α) (he : Measurable e) :
    (Measure.count : Measure α).map e = Measure.count := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [Measure.map_apply he (MeasurableSet.singleton a)]
  have hpre : (e : α → α) ⁻¹' {a} = {e.symm a} := by
    ext x; simp [Equiv.eq_symm_apply]
  rw [hpre]
  simp

/-- Concrete permutation-coupled counterexample on a finite probability space (with 12 equally
likely outcomes coupling a global sign and a permutation of three coordinates): global sign-flip
invariance, coordinatewise exchangeability, and symmetric marginals hold, yet coordinatewise
sign-flip invariance fails and both the paired Wilcoxon signed-rank test and paired Sign test
reject at nominal level `1 / 8` with exact probability `1 / 2`. -/
theorem exists_isGlobalSignFlipInvariant_pairedWilcoxon_violation.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (_ : Fintype Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (D : Ω → Fin 3 → ℝ),
      Measurable D ∧ IsGlobalSignFlipInvariant D μ ∧
        (∀ τ : Equiv.Perm (Fin 3),
          Measure.map (fun ω i ↦ D ω (τ i)) μ = Measure.map D μ) ∧
        (∀ i : Fin 3,
          Measure.map (fun ω ↦ -D ω i) μ = Measure.map (fun ω ↦ D ω i) μ) ∧
        ¬ IsSignFlipInvariant D μ ∧
        μ.real {ω | pairedWilcoxonOneSidedPValue (D ω) ≤ 1 / 8} = 1 / 2 ∧
        μ.real {ω | pairedSignOneSidedPValue (D ω) ≤ 1 / 8} = 1 / 2 := by
  let Ω := ULift.{u} (Fin 2 × Fin 6)
  let ePerm : Fin 6 ≃ Equiv.Perm (Fin 3) := (Fintype.equivFin (Equiv.Perm (Fin 3))).symm
  let μ : Measure Ω := ((12 : ℝ≥0)⁻¹) • Measure.count
  have hprob : IsProbabilityMeasure μ := ⟨by
    have h1 : μ Set.univ = ((12 : ℝ≥0)⁻¹ : ℝ≥0∞) * (12 : ℝ≥0∞) := by
      simp [μ, ENNReal.smul_def, Ω]
    rw [h1]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let D : Fin 2 × Fin 6 → Fin 3 → ℝ := fun ⟨b, k⟩ i ↦
    if b = 0 then ((ePerm k i : ℕ) : ℝ) + 1 else -(((ePerm k i : ℕ) : ℝ) + 1)
  let D' : Ω → Fin 3 → ℝ := fun ω ↦ D ω.down
  have hD'_meas : Measurable D' := Measurable.of_discrete
  let swapBit : Ω ≃ Ω :=
    { toFun := fun ⟨⟨b, k⟩⟩ ↦ ⟨⟨1 - b, k⟩⟩
      invFun := fun ⟨⟨b, k⟩⟩ ↦ ⟨⟨1 - b, k⟩⟩
      left_inv := fun ⟨⟨b, k⟩⟩ ↦ by fin_cases b <;> rfl
      right_inv := fun ⟨⟨b, k⟩⟩ ↦ by fin_cases b <;> rfl }
  have hglobal : IsGlobalSignFlipInvariant D' μ := by
    rw [isGlobalSignFlipInvariant_iff]
    have hnegD : (fun ω ↦ -D' ω) = D' ∘ swapBit := by
      ext ⟨⟨b, k⟩⟩ i
      fin_cases b <;> simp [D', D, swapBit]
    have hmap_swap : μ.map swapBit = μ := by
      rw [Measure.map_smul, map_equiv_count swapBit Measurable.of_discrete]
      exact (Measurable.of_discrete : Measurable swapBit).aemeasurable
    rw [hnegD, ← Measure.map_map hD'_meas Measurable.of_discrete, hmap_swap]
  have hexch : ∀ τ : Equiv.Perm (Fin 3),
      Measure.map (fun ω i ↦ D' ω (τ i)) μ = Measure.map D' μ := fun τ ↦ by
    let permOmega : Ω ≃ Ω :=
      { toFun := fun ⟨⟨b, k⟩⟩ ↦ ⟨⟨b, ePerm.symm (ePerm k * τ)⟩⟩
        invFun := fun ⟨⟨b, k⟩⟩ ↦ ⟨⟨b, ePerm.symm (ePerm k * τ⁻¹)⟩⟩
        left_inv := fun ⟨⟨b, k⟩⟩ ↦ by simp [mul_assoc]
        right_inv := fun ⟨⟨b, k⟩⟩ ↦ by simp [mul_assoc] }
    have hcomp : (fun ω i ↦ D' ω (τ i)) = D' ∘ permOmega := by
      ext ⟨⟨b, k⟩⟩ i
      simp [D', D, permOmega, Equiv.Perm.mul_apply]
    have hmap_perm : μ.map permOmega = μ := by
      rw [Measure.map_smul, map_equiv_count permOmega Measurable.of_discrete]
      exact (Measurable.of_discrete : Measurable permOmega).aemeasurable
    rw [hcomp, ← Measure.map_map hD'_meas Measurable.of_discrete, hmap_perm]
  have hsym : ∀ i : Fin 3,
      Measure.map (fun ω ↦ -D' ω i) μ = Measure.map (fun ω ↦ D' ω i) μ := fun i ↦ by
    have h1 : (fun ω ↦ -D' ω i) = (fun x : Fin 3 → ℝ ↦ x i) ∘ (-D') := rfl
    have h2 : (fun ω ↦ D' ω i) = (fun x : Fin 3 → ℝ ↦ x i) ∘ D' := rfl
    rw [h1, h2, ← Measure.map_map (measurable_pi_apply i) hD'_meas.neg,
      ← Measure.map_map (measurable_pi_apply i) hD'_meas]
    exact congrArg (Measure.map fun x : Fin 3 → ℝ ↦ x i)
      ((isGlobalSignFlipInvariant_iff D' μ).mp hglobal)
  have hnot_coord : ¬ IsSignFlipInvariant D' μ := by
    intro hcoord
    have hs := (isSignFlipInvariant_iff_map_coordSignFlip D' μ).mp hcoord {0}
    let target : Fin 3 → ℝ := ![-1, 2, 3]
    have hsing : MeasurableSet ({target} : Set (Fin 3 → ℝ)) := MeasurableSet.singleton target
    have hcomp : (fun ω ↦ coordSignFlip {0} (D' ω)) = coordSignFlip {0} ∘ D' := rfl
    have heval := congrArg (fun ν : Measure (Fin 3 → ℝ) ↦ ν {target}) hs
    rw [hcomp, ← Measure.map_map (measurable_coordSignFlip {0}) hD'_meas,
      Measure.map_apply (measurable_coordSignFlip {0}) hsing,
      Measure.map_apply hD'_meas (hsing.preimage (measurable_coordSignFlip {0})),
      Measure.map_apply hD'_meas hsing] at heval
    have hrhs : D' ⁻¹' {target} = ∅ := by
      ext ⟨⟨⟨_ | _ | b', hb⟩, k⟩⟩
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro heq
        have h0 := congrFun heq 0
        have hpos : (0 : ℝ) < ((ePerm k 0 : ℕ) : ℝ) + 1 := by positivity
        change ((ePerm k 0 : ℕ) : ℝ) + 1 = (-1 : ℝ) at h0
        linarith
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro heq
        have h1 := congrFun heq 1
        have hpos : (0 : ℝ) < ((ePerm k 1 : ℕ) : ℝ) + 1 := by positivity
        change -(((ePerm k 1 : ℕ) : ℝ) + 1) = (2 : ℝ) at h1
        linarith
      · omega
    have hmem : ULift.up ((0 : Fin 2), ePerm.symm 1) ∈
        D' ⁻¹' (coordSignFlip {0} ⁻¹' {target}) := by
      ext ⟨_ | _ | _ | i', hi⟩
      · simp [coordSignFlip_apply, D', D, target]
      · simp [coordSignFlip_apply, D', D, target]; norm_num
      · simp [coordSignFlip_apply, D', D, target]; norm_num
      · omega
    have hlhs_pos : 0 < μ (D' ⁻¹' (coordSignFlip {0} ⁻¹' {target})) := by
      refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.2 hmem))
      rw [smul_apply, Measure.count_singleton' (MeasurableSet.singleton _)]
      norm_num
    rw [hrhs, measure_empty] at heval
    exact hlhs_pos.ne' heval
  have hwilcoxon_zero : ∀ k : Fin 6, pairedWilcoxonOneSidedPValue (D ⟨0, k⟩) ≤ 1 / 8 := fun k ↦ by
    rw [pairedWilcoxonOneSidedPValue_def]
    have hx_pos : ∀ i : Fin 3, 0 < D ⟨0, k⟩ i := fun i ↦ by
      simp only [D, ↓reduceIte]; positivity
    have hfilt_sub : (Finset.univ.filter fun s : Finset (Fin 3) ↦
        pairedWilcoxonStat (D ⟨0, k⟩) ≤ pairedWilcoxonStat (coordSignFlip s (D ⟨0, k⟩))) ⊆
        {∅} := by
      intro s hs
      rw [Finset.mem_singleton]
      by_contra hs_ne
      obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.1 hs_ne
      have hle : pairedWilcoxonStat (D ⟨0, k⟩) ≤
          pairedWilcoxonStat (coordSignFlip s (D ⟨0, k⟩)) := (Finset.mem_filter.1 hs).2
      have hsum_eq : pairedWilcoxonStat (D ⟨0, k⟩) = ∑ i : Fin 3, absMidRank (D ⟨0, k⟩) i := by
        rw [pairedWilcoxonStat_def]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [hx_pos i]
      have hsum_flip : pairedWilcoxonStat (coordSignFlip s (D ⟨0, k⟩)) =
          ∑ i : Fin 3, if i ∉ s then absMidRank (D ⟨0, k⟩) i else 0 := by
        rw [pairedWilcoxonStat_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [absMidRank_coordSignFlip]
        by_cases hi : i ∈ s
        · have hneg : ¬ (0 < coordSignFlip s (D ⟨0, k⟩) i) := by
            simp [coordSignFlip_apply, hi, not_lt_of_gt (hx_pos i)]
          simp [hi, hneg]
        · have hpos : 0 < coordSignFlip s (D ⟨0, k⟩) i := by
            simp [coordSignFlip_apply, hi, hx_pos i]
          simp [hi, hpos]
      have hlt_sum : (∑ i : Fin 3, if i ∉ s then absMidRank (D ⟨0, k⟩) i else 0) <
          ∑ i : Fin 3, absMidRank (D ⟨0, k⟩) i := by
        have hle_each : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
            (if i ∉ s then absMidRank (D ⟨0, k⟩) i else 0) ≤ absMidRank (D ⟨0, k⟩) i :=
          fun i _ ↦ by
            by_cases hi : i ∈ s <;> simp [hi, absMidRank_nonneg]
        have hlt_i₀ : (if i₀ ∉ s then absMidRank (D ⟨0, k⟩) i₀ else 0) <
            absMidRank (D ⟨0, k⟩) i₀ := by
          simp only [hi₀, not_true_eq_false, ↓reduceIte]
          exact lt_of_lt_of_le zero_lt_one (one_le_absMidRank_of_ne_zero (hx_pos i₀).ne')
        exact Finset.sum_lt_sum hle_each ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩
      linarith
    have hcard_le : ((Finset.univ.filter fun s : Finset (Fin 3) ↦
        pairedWilcoxonStat (D ⟨0, k⟩) ≤
          pairedWilcoxonStat (coordSignFlip s (D ⟨0, k⟩))).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card hfilt_sub).trans_eq (Finset.card_singleton ∅)
    have hdiv : ((Finset.univ.filter fun s : Finset (Fin 3) ↦
        pairedWilcoxonStat (D ⟨0, k⟩) ≤
          pairedWilcoxonStat (coordSignFlip s (D ⟨0, k⟩))).card : ℝ) / (2 ^ 3 : ℝ) ≤
        1 / (2 ^ 3 : ℝ) :=
      div_le_div_of_nonneg_right hcard_le (by positivity)
    linarith
  have hwilcoxon_one : ∀ k : Fin 6, pairedWilcoxonOneSidedPValue (D ⟨1, k⟩) = 1 := fun k ↦ by
    have hx_neg : ∀ i : Fin 3, D ⟨1, k⟩ i < 0 := fun i ↦ by
      simp only [D, one_ne_zero, ↓reduceIte]
      linarith [Nat.cast_nonneg (α := ℝ) (ePerm k i : ℕ)]
    have hstat0 : pairedWilcoxonStat (D ⟨1, k⟩) = 0 := by
      rw [pairedWilcoxonStat_def]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [not_lt_of_gt (hx_neg i)]
    have hfilt : (Finset.univ.filter fun s : Finset (Fin 3) ↦
        pairedWilcoxonStat (D ⟨1, k⟩) ≤ pairedWilcoxonStat (coordSignFlip s (D ⟨1, k⟩))) =
        Finset.univ :=
      Finset.filter_true_of_mem fun s _ ↦ hstat0 ▸ pairedWilcoxonStat_nonneg _
    rw [pairedWilcoxonOneSidedPValue_def, hfilt, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
    norm_num
  have hsign_zero : ∀ k : Fin 6, pairedSignOneSidedPValue (D ⟨0, k⟩) ≤ 1 / 8 := fun k ↦ by
    have hx_pos : ∀ i : Fin 3, 0 < D ⟨0, k⟩ i := fun i ↦ by
      simp only [D, ↓reduceIte]; positivity
    have hnz : pairedNonzeroCount (D ⟨0, k⟩) = 3 := by
      rw [pairedNonzeroCount_def, Finset.filter_true_of_mem fun i _ ↦ (hx_pos i).ne',
        Finset.card_univ, Fintype.card_fin]
    have hpos : signTestPlus (D ⟨0, k⟩) = 3 := by
      rw [signTestPlus_def, Finset.filter_true_of_mem fun i _ ↦ hx_pos i,
        Finset.card_univ, Fintype.card_fin]
    rw [pairedSignOneSidedPValue_def, hnz, hpos, binomialHalfTail_self]
    norm_num
  have hsign_one : ∀ k : Fin 6, pairedSignOneSidedPValue (D ⟨1, k⟩) = 1 := fun k ↦ by
    have hx_neg : ∀ i : Fin 3, D ⟨1, k⟩ i < 0 := fun i ↦ by
      simp only [D, one_ne_zero, ↓reduceIte]
      linarith [Nat.cast_nonneg (α := ℝ) (ePerm k i : ℕ)]
    have hpos : signTestPlus (D ⟨1, k⟩) = 0 := by
      rw [signTestPlus_def, Finset.filter_false_of_mem fun i _ ↦ not_lt_of_gt (hx_neg i),
        Finset.card_empty]
    rw [pairedSignOneSidedPValue_def, hpos, binomialHalfTail_zero_right]
  have hwilcoxon_set :
      {ω : Ω | pairedWilcoxonOneSidedPValue (D' ω) ≤ 1 / 8} = {ω : Ω | ω.down.1 = 0} := by
    ext ⟨⟨b, k⟩⟩
    fin_cases b
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hwilcoxon_zero k⟩
    · refine ⟨fun h ↦ False.elim ?_, fun h ↦ by simp at h⟩
      change pairedWilcoxonOneSidedPValue (D ⟨1, k⟩) ≤ 1 / 8 at h
      rw [hwilcoxon_one k] at h
      norm_num at h
  have hsign_set :
      {ω : Ω | pairedSignOneSidedPValue (D' ω) ≤ 1 / 8} = {ω : Ω | ω.down.1 = 0} := by
    ext ⟨⟨b, k⟩⟩
    fin_cases b
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hsign_zero k⟩
    · refine ⟨fun h ↦ False.elim ?_, fun h ↦ by simp at h⟩
      change pairedSignOneSidedPValue (D ⟨1, k⟩) ≤ 1 / 8 at h
      rw [hsign_one k] at h
      norm_num at h
  have hhalf : μ.real {ω : Ω | ω.down.1 = 0} = 1 / 2 := by
    let f : Fin 6 ↪ Ω :=
      ⟨fun k ↦ ULift.up ((0 : Fin 2), k), fun _ _ h ↦ (Prod.mk.inj (congrArg ULift.down h)).2⟩
    have hset_eq : {ω : Ω | ω.down.1 = 0} = ↑(Finset.univ.map f) := by
      ext ⟨⟨_ | _ | b', hb⟩, k⟩
      · simp only [Set.mem_ofPred_eq, Finset.coe_map, Finset.coe_univ, Set.image_univ,
          Set.mem_range, f]
        exact ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ rfl⟩
      · simp only [Set.mem_ofPred_eq, Finset.coe_map, Finset.coe_univ, Set.image_univ,
          Set.mem_range, f]
        refine ⟨fun h ↦ False.elim (by cases h), ?_⟩
        rintro ⟨_, h⟩
        exact False.elim (by cases h)
      · omega
    rw [hset_eq, Measure.real, smul_apply, Measure.count_apply_finset,
      Finset.card_map, Finset.card_univ, Fintype.card_fin]
    simp only [ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul]
    norm_num
  exact ⟨Ω, inferInstance, ULift.fintype (Fin 2 × Fin 6), μ, hprob, D', hD'_meas, hglobal,
    hexch, hsym, hnot_coord, by rw [hwilcoxon_set, hhalf], by rw [hsign_set, hhalf]⟩

end GlobalSignFlipAndCounterexample

end ProbabilityTheory
end
