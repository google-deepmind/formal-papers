module

public import PaperLib.Statistics.InferentialModel.Calibration
public import PaperLib.Statistics.Sequential.EProcess
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Probability.Cdf

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Possibility Contours, Possibility Measures, Score Calibration, and Bayes-Factor E-Variables

This module extends `PaperLib.Statistics.InferentialModel` with possibility-theoretic
inference, general CDF score calibration, supremum contours across model equivalence classes, and
prior-mixture Bayes factors bridged to e-variables:

1. **Possibility contours and possibility measures**:
   `ProbabilityTheory.IsPossibilityContour` ($\pi : \Theta \to [0, 1]$ with $\sup_\theta \pi(\theta)
   = 1$), induced maxitive outer-measure-like capacities `ProbabilityTheory.possibilityMeasure`
   ($\Pi(A) = \sup_{\theta \in A} \pi(\theta)$), finite/countable maxitivity, subadditivity, the
   complement non-additivity bound $1 \le \Pi(A) + \Pi(A^c)$, and relative likelihood normalization
   `ProbabilityTheory.relativeContour`.
2. **Arbitrary-measure CDF and score calibration**:
   `MeasureTheory.Measure.measureReal_cdf_le_le` proves
   $\mu^{\mathrm{r}}(\{t \mid F_\mu(t) \le \alpha\}) \le \alpha$ for **every** probability
   measure $\mu$ on $\mathbb{R}$ (allowing arbitrary atoms) and every $\alpha \ge 0$, yielding the
   pushforward score sublevel inequality `ProbabilityTheory.measureReal_sublevel_score_le`.
3. **Score-calibrated possibility contours and model-class suprema**:
   `ProbabilityTheory.scoreContour` ($\pi_x(\theta) = (P_\theta)^{\mathrm{r}}(\{x' \mid
   S(x', \theta) \le S(x, \theta)\})$) and `ProbabilityTheory.supScoreContour`
   ($\pi_x(\theta \mid \mathcal{M}) = \sup_{m \in \mathcal{M}} \pi_x^{(m)}(\theta)$), proving
   contour normality under MLE attainment, uniform hypothesis-test and simultaneous assertion-family
   calibration, confidence-region coverage (`ProbabilityTheory.IsConfidenceRegion`), and invariance
   under finite convex mixtures of sampling measures.
4. **Prior-mixture Bayes factors and e-variable calibration**:
   `ProbabilityTheory.bayesFactorENNReal`, `ProbabilityTheory.invBayesFactor`, and
   `ProbabilityTheory.truncBayesFactor` for general parametric densities $p_\theta$ against a
   $\sigma$-finite dominating measure $\mu$ and prior probability measure $Q$, proving
   proportionality invariance, exact integral evaluation
   $\int \eta_Q(X, \theta)^{-1}\,\mathrm{d}P_\theta = P_Q(\{x \mid 0 < p_\theta(x)\}) \le 1$,
   e-variable membership (`ProbabilityTheory.IsEVariable`), Markov tail calibration for all
   $\alpha \ge 0$, truncated contour normality under finite positive marginal density, and the
   variational infimum identity $\inf_Q \eta_Q(x, \theta) = p_\theta(x) / \sup_\vartheta
   p_\vartheta(x)$.

## Main declarations

- `ProbabilityTheory.IsPossibilityContour`, `ProbabilityTheory.possibilityMeasure`,
  `ProbabilityTheory.relativeContour`, `ProbabilityTheory.possibilityMeasure_iUnion_nat`,
  `ProbabilityTheory.one_le_possibilityMeasure_add_compl`.
- `MeasureTheory.Measure.measureReal_cdf_le_le`,
  `ProbabilityTheory.measureReal_sublevel_score_le`.
- `ProbabilityTheory.scoreContour`, `ProbabilityTheory.isPossibilityContour_scoreContour`,
  `ProbabilityTheory.measureReal_scoreContour_le`,
  `ProbabilityTheory.measureReal_possibilityMeasure_scoreContour_le`,
  `ProbabilityTheory.isConfidenceRegion_scoreContour`.
- `ProbabilityTheory.supScoreContour`, `ProbabilityTheory.isPossibilityContour_supScoreContour`,
  `ProbabilityTheory.supScoreContour_measureReal_le`,
  `ProbabilityTheory.supScoreContour_possibilityMeasure_le`,
  `ProbabilityTheory.isConfidenceRegion_supScoreContour`,
  `ProbabilityTheory.measureReal_finset_mixture_le_supScoreContour`.
- `ProbabilityTheory.bayesFactorENNReal`, `ProbabilityTheory.invBayesFactor`,
  `ProbabilityTheory.truncBayesFactor`, `ProbabilityTheory.integral_invBayesFactor_withDensity`,
  `ProbabilityTheory.isEVariable_invBayesFactor`,
  `ProbabilityTheory.measureReal_bayesFactorENNReal_le`,
  `ProbabilityTheory.isPossibilityContour_truncBayesFactor`,
  `ProbabilityTheory.iInf_bayesFactorENNReal_eq`.
- Positive, negative, and sharpness witnesses:
  `ProbabilityTheory.exists_isPossibilityContour`,
  `ProbabilityTheory.exists_not_isPossibilityContour`,
  `ProbabilityTheory.exists_measureReal_cdf_le_lt`,
  `ProbabilityTheory.exists_not_isPossibilityContour_scoreContour`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace MeasureTheory.Measure

/-- For every probability measure $\mu$ on $\mathbb{R}$ (with arbitrary discrete, continuous, or
mixed support) and every threshold $\alpha \ge 0$, the sublevel set $\{t \in \mathbb{R} \mid
\mathrm{cdf}\,\mu\,t \le \alpha\}$ has probability at most $\alpha$. -/
theorem measureReal_cdf_le_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 ≤ α) :
    μ.real {t : ℝ | cdf μ t ≤ α} ≤ α := by
  let S : Set ℝ := {t : ℝ | cdf μ t ≤ α}
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · simpa [S, hS_empty] using hα
  rcases le_or_gt 1 α with h1α | hα1
  · exact measureReal_le_one.trans h1α
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds hα1))
  have hS_bdd : BddAbove S := ⟨M, fun t ht ↦ le_of_not_gt fun htM ↦
    not_lt_of_ge ht (hM t htM.le)⟩
  let q : ℝ := sSup S
  rcases le_or_gt (cdf μ q) α with hq | hq
  · have hsub : S ⊆ Iic q := fun _ ht ↦ le_csSup hS_bdd ht
    calc μ.real S ≤ μ.real (Iic q) := measureReal_mono hsub
      _ = cdf μ q := (cdf_eq_real μ q).symm
      _ ≤ α := hq
  · have hq_not_mem : q ∉ S := fun hmem ↦ not_lt_of_ge hmem hq
    have hsub : S ⊆ Iio q := fun t ht ↦ lt_of_le_of_ne (le_csSup hS_bdd ht) fun hteq ↦
      hq_not_mem (hteq ▸ ht)
    have hIio : μ.real (Iio q) ≤ α := by
      rw [measureReal_Iio_le_iff_forall_cdf_le]
      intro y hyq
      obtain ⟨s, hs, hys⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hyq
      exact (monotone_cdf μ hys.le).trans hs
    exact (measureReal_mono hsub).trans hIio

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### Possibility contours, possibility measures, and relative normalization -/

section PossibilityContours

variable {Θ : Type*}

/-- A possibility contour on a parameter space $\Theta$ is a function $\pi : \Theta \to [0, 1]$
whose supremum over $\Theta$ equals $1$. -/
def IsPossibilityContour (π : Θ → ℝ) : Prop :=
  (∀ θ : Θ, 0 ≤ π θ ∧ π θ ≤ 1) ∧ sSup (Set.range π) = 1

/-- Definitional expansion of `ProbabilityTheory.IsPossibilityContour`. -/
lemma isPossibilityContour_def (π : Θ → ℝ) :
    IsPossibilityContour π = ((∀ θ : Θ, 0 ≤ π θ ∧ π θ ≤ 1) ∧ sSup (Set.range π) = 1) := rfl

/-- Characterization of `ProbabilityTheory.IsPossibilityContour`. -/
@[simp, grind =] lemma isPossibilityContour_iff {π : Θ → ℝ} :
    IsPossibilityContour π ↔ (∀ θ : Θ, 0 ≤ π θ ∧ π θ ≤ 1) ∧ sSup (Set.range π) = 1 :=
  Iff.rfl

/-- Every value of a possibility contour is nonnegative. -/
lemma IsPossibilityContour.nonneg {π : Θ → ℝ} (h : IsPossibilityContour π) (θ : Θ) :
    0 ≤ π θ :=
  (h.1 θ).1

/-- Every value of a possibility contour is at most $1$. -/
lemma IsPossibilityContour.le_one {π : Θ → ℝ} (h : IsPossibilityContour π) (θ : Θ) :
    π θ ≤ 1 :=
  (h.1 θ).2

/-- The supremum of a possibility contour over the entire parameter space equals $1$. -/
lemma IsPossibilityContour.sSup_eq_one {π : Θ → ℝ} (h : IsPossibilityContour π) :
    sSup (Set.range π) = 1 :=
  h.2

/-- The range of a possibility contour is bounded above by $1$. -/
lemma IsPossibilityContour.bddAbove {π : Θ → ℝ} (h : IsPossibilityContour π) :
    BddAbove (Set.range π) :=
  ⟨1, by rintro _ ⟨θ, rfl⟩; exact h.le_one θ⟩

/-- The parameter space of any possibility contour is nonempty. -/
theorem IsPossibilityContour.nonempty {π : Θ → ℝ} (h : IsPossibilityContour π) : Nonempty Θ := by
  by_contra hne
  have hempty : Set.range π = ∅ := by
    rw [Set.range_eq_empty_iff]
    exact not_nonempty_iff.mp hne
  have hs := h.sSup_eq_one
  rw [hempty, Real.sSup_empty] at hs
  exact zero_ne_one hs

/-- A function $\pi : \Theta \to [0, 1]$ attaining the value $1$ at some parameter value is a
possibility contour. -/
theorem isPossibilityContour_of_exists_eq_one {π : Θ → ℝ} (h01 : ∀ θ : Θ, 0 ≤ π θ ∧ π θ ≤ 1)
    (hex : ∃ θ : Θ, π θ = 1) : IsPossibilityContour π := by
  refine ⟨h01, le_antisymm ?_ ?_⟩
  · obtain ⟨θ, _⟩ := hex
    have : Nonempty Θ := ⟨θ⟩
    exact csSup_le (Set.range_nonempty π) (by rintro _ ⟨θ', rfl⟩; exact (h01 θ').2)
  · obtain ⟨θ, hθ⟩ := hex
    rw [← hθ]
    exact le_csSup ⟨1, by rintro _ ⟨θ', rfl⟩; exact (h01 θ').2⟩ (mem_range_self θ)

/-- The possibility measure induced by a contour $\pi : \Theta \to \mathbb{R}$ is
$\Pi(A) = \sup_{\theta \in A} \pi(\theta)$ (`0` when $A = \emptyset$). -/
noncomputable def possibilityMeasure (π : Θ → ℝ) (A : Set Θ) : ℝ :=
  sSup (π '' A)

/-- Definitional unfolding of `ProbabilityTheory.possibilityMeasure`. -/
lemma possibilityMeasure_def (π : Θ → ℝ) (A : Set Θ) :
    possibilityMeasure π A = sSup (π '' A) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.possibilityMeasure`. -/
lemma possibilityMeasure_apply (π : Θ → ℝ) (A : Set Θ) :
    possibilityMeasure π A = sSup (π '' A) := rfl

/-- The possibility measure of the empty set vanishes. -/
@[simp, grind =] theorem possibilityMeasure_empty (π : Θ → ℝ) :
    possibilityMeasure π ∅ = 0 := by
  simp [possibilityMeasure_def]

/-- The possibility measure of a singleton equals the contour evaluated at that point. -/
@[simp, grind =] theorem possibilityMeasure_singleton (π : Θ → ℝ) (θ : Θ) :
    possibilityMeasure π {θ} = π θ := by
  simp [possibilityMeasure_def]

/-- Under a possibility contour, the possibility measure of the full parameter space equals $1$. -/
@[grind =] theorem possibilityMeasure_univ {π : Θ → ℝ} (h : IsPossibilityContour π) :
    possibilityMeasure π univ = 1 := by
  rw [possibilityMeasure_def, image_univ, h.sSup_eq_one]

/-- Nonnegativity of `possibilityMeasure` whenever the contour takes nonnegative values. -/
lemma possibilityMeasure_nonneg {π : Θ → ℝ} (hnn : ∀ θ : Θ, 0 ≤ π θ) (A : Set Θ) :
    0 ≤ possibilityMeasure π A := by
  rw [possibilityMeasure_def]
  exact Real.sSup_nonneg (by rintro _ ⟨θ, _, rfl⟩; exact hnn θ)

/-- Upper bound `possibilityMeasure π A ≤ 1` whenever the contour is bounded above by $1$. -/
lemma possibilityMeasure_le_one {π : Θ → ℝ} (hle : ∀ θ : Θ, π θ ≤ 1) (A : Set Θ) :
    possibilityMeasure π A ≤ 1 := by
  rw [possibilityMeasure_def]
  exact Real.sSup_le (by rintro _ ⟨θ, _, rfl⟩; exact hle θ) zero_le_one

/-- Boundedness above of `π '' A` from boundedness above of `Set.range π`. -/
lemma bddAbove_image_of_bddAbove_range {π : Θ → ℝ} (hbdd : BddAbove (Set.range π)) (A : Set Θ) :
    BddAbove (π '' A) :=
  hbdd.mono (image_subset_range π A)

/-- Evaluation bound: if `θ ∈ A` and `π '' A` is bounded above, then
`π θ ≤ possibilityMeasure π A`. -/
lemma apply_le_possibilityMeasure {π : Θ → ℝ} {A : Set Θ} (hbdd : BddAbove (π '' A))
    {θ : Θ} (hθ : θ ∈ A) : π θ ≤ possibilityMeasure π A :=
  le_csSup hbdd (mem_image_of_mem π hθ)

/-- Monotonicity of `possibilityMeasure` for nonnegative contours bounded above on the target. -/
theorem possibilityMeasure_mono {π : Θ → ℝ} (hnn : ∀ θ : Θ, 0 ≤ π θ) {A B : Set Θ}
    (hAB : A ⊆ B) (hbdd : BddAbove (π '' B)) :
    possibilityMeasure π A ≤ possibilityMeasure π B := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [possibilityMeasure_nonneg hnn B]
  · rw [possibilityMeasure_def, possibilityMeasure_def]
    exact csSup_le_csSup hbdd (hAne.image π) (image_mono hAB)

/-- Binary maxitivity of `possibilityMeasure`: $\Pi(A \cup B) = \max(\Pi(A), \Pi(B))$ for any
nonnegative contour bounded above on $A \cup B$. -/
theorem possibilityMeasure_union {π : Θ → ℝ} (hnn : ∀ θ : Θ, 0 ≤ π θ) {A B : Set Θ}
    (hbdd : BddAbove (π '' (A ∪ B))) :
    possibilityMeasure π (A ∪ B) = max (possibilityMeasure π A) (possibilityMeasure π B) := by
  refine le_antisymm ?_ (max_le
    (possibilityMeasure_mono hnn subset_union_left hbdd)
    (possibilityMeasure_mono hnn subset_union_right hbdd))
  rcases (A ∪ B).eq_empty_or_nonempty with hAB | hAB
  · have hA : A = ∅ := eq_empty_of_subset subset_union_left hAB
    have hB : B = ∅ := eq_empty_of_subset subset_union_right hAB
    simp [hA, hB]
  · rw [possibilityMeasure_def]
    refine csSup_le (hAB.image π) ?_
    rintro _ ⟨θ, (hθA | hθB), rfl⟩
    · exact le_max_of_le_left
        (apply_le_possibilityMeasure (hbdd.mono (image_mono subset_union_left)) hθA)
    · exact le_max_of_le_right
        (apply_le_possibilityMeasure (hbdd.mono (image_mono subset_union_right)) hθB)

/-- General indexed maxitivity of `possibilityMeasure`:
$\Pi(\bigcup_{i} A_i) = \sup_i \Pi(A_i)$. -/
theorem possibilityMeasure_iUnion {ι : Type*} {π : Θ → ℝ} (hnn : ∀ θ : Θ, 0 ≤ π θ)
    (A : ι → Set Θ) (hbdd : BddAbove (π '' ⋃ i, A i)) :
    possibilityMeasure π (⋃ i, A i) = ⨆ i, possibilityMeasure π (A i) := by
  by_cases hι : IsEmpty ι
  · simp [iUnion_of_empty]
  rw [not_isEmpty_iff] at hι
  have : Nonempty ι := hι
  obtain ⟨i₀⟩ := hι
  have hbdd_iSup : BddAbove (Set.range fun i ↦ possibilityMeasure π (A i)) :=
    ⟨possibilityMeasure π (⋃ i, A i), by
      rintro _ ⟨i, rfl⟩
      exact possibilityMeasure_mono hnn (subset_iUnion A i) hbdd⟩
  refine le_antisymm ?_ (ciSup_le fun i ↦ possibilityMeasure_mono hnn (subset_iUnion A i) hbdd)
  rcases (⋃ i, A i).eq_empty_or_nonempty with hU | hU
  · rw [hU, possibilityMeasure_empty]
    exact (possibilityMeasure_nonneg hnn (A i₀)).trans (le_ciSup hbdd_iSup i₀)
  · rw [possibilityMeasure_def]
    refine csSup_le (hU.image π) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hθ
    have hle_i : π θ ≤ possibilityMeasure π (A i) :=
      apply_le_possibilityMeasure (hbdd.mono (image_mono (subset_iUnion A i))) hi
    exact hle_i.trans (le_ciSup hbdd_iSup i)

/-- Countable maxitivity of `possibilityMeasure`:
$\Pi(\bigcup_{k \in \mathbb{N}} A_k) = \sup_{k \in \mathbb{N}} \Pi(A_k)$. -/
theorem possibilityMeasure_iUnion_nat {π : Θ → ℝ} (hnn : ∀ θ : Θ, 0 ≤ π θ)
    (A : ℕ → Set Θ) (hbdd : BddAbove (π '' ⋃ k, A k)) :
    possibilityMeasure π (⋃ k, A k) = ⨆ k, possibilityMeasure π (A k) :=
  possibilityMeasure_iUnion hnn A hbdd

/-- Finite subadditivity of `possibilityMeasure`: $\Pi(A \cup B) \le \Pi(A) + \Pi(B)$. -/
theorem possibilityMeasure_union_le {π : Θ → ℝ} (hnn : ∀ θ : Θ, 0 ≤ π θ) {A B : Set Θ}
    (hbdd : BddAbove (π '' (A ∪ B))) :
    possibilityMeasure π (A ∪ B) ≤ possibilityMeasure π A + possibilityMeasure π B := by
  rw [possibilityMeasure_union hnn hbdd]
  exact max_le
    (le_add_of_nonneg_right (possibilityMeasure_nonneg hnn B))
    (le_add_of_nonneg_left (possibilityMeasure_nonneg hnn A))

/-- For any possibility contour, $\max(\Pi(A), \Pi(A^c)) = 1$ for every $A \subseteq \Theta$. -/
theorem max_possibilityMeasure_compl_eq_one {π : Θ → ℝ} (h : IsPossibilityContour π)
    (A : Set Θ) : max (possibilityMeasure π A) (possibilityMeasure π Aᶜ) = 1 := by
  have hbdd : BddAbove (π '' (A ∪ Aᶜ)) := by
    rw [union_compl_self, image_univ]
    exact h.bddAbove
  rw [← possibilityMeasure_union h.nonneg hbdd, union_compl_self, possibilityMeasure_univ h]

/-- Non-additivity complement bound for any possibility contour:
$1 \le \Pi(A) + \Pi(A^c)$ for every $A \subseteq \Theta$. -/
theorem one_le_possibilityMeasure_add_compl {π : Θ → ℝ} (h : IsPossibilityContour π)
    (A : Set Θ) : 1 ≤ possibilityMeasure π A + possibilityMeasure π Aᶜ := by
  have hbdd : BddAbove (π '' (A ∪ Aᶜ)) := by
    rw [union_compl_self, image_univ]
    exact h.bddAbove
  calc (1 : ℝ) = possibilityMeasure π univ := (possibilityMeasure_univ h).symm
    _ = possibilityMeasure π (A ∪ Aᶜ) := by rw [union_compl_self]
    _ ≤ possibilityMeasure π A + possibilityMeasure π Aᶜ :=
      possibilityMeasure_union_le h.nonneg hbdd

/-- The relative likelihood contour $\eta(\theta) = L(\theta) / \sup_\vartheta L(\vartheta)$
obtained by normalizing a nonnegative bounded function $L : \Theta \to \mathbb{R}$ by its
supremum. -/
noncomputable def relativeContour (L : Θ → ℝ) (θ : Θ) : ℝ :=
  L θ / sSup (Set.range L)

/-- Definitional unfolding of `ProbabilityTheory.relativeContour`. -/
lemma relativeContour_def (L : Θ → ℝ) (θ : Θ) :
    relativeContour L θ = L θ / sSup (Set.range L) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.relativeContour`. -/
lemma relativeContour_apply (L : Θ → ℝ) (θ : Θ) :
    relativeContour L θ = L θ / sSup (Set.range L) := rfl

/-- When $L : \Theta \to \mathbb{R}$ is nonnegative, bounded above, and has strictly positive
supremum, `relativeContour L` is a possibility contour. -/
theorem isPossibilityContour_relativeContour {L : Θ → ℝ} (hnn : ∀ θ : Θ, 0 ≤ L θ)
    (hbdd : BddAbove (Set.range L)) (hpos : 0 < sSup (Set.range L)) :
    IsPossibilityContour (relativeContour L) := by
  have hne : (Set.range L).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨_, θ₀, rfl⟩ := hne
  have : Nonempty Θ := ⟨θ₀⟩
  have h01 : ∀ θ : Θ, 0 ≤ relativeContour L θ ∧ relativeContour L θ ≤ 1 := fun θ ↦
    ⟨div_nonneg (hnn θ) hpos.le, (div_le_one hpos).mpr (le_csSup hbdd (mem_range_self θ))⟩
  have hbdd_rel : BddAbove (Set.range (relativeContour L)) :=
    ⟨1, by rintro _ ⟨θ, rfl⟩; exact (h01 θ).2⟩
  refine ⟨h01, le_antisymm
    (csSup_le (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact (h01 θ).2)) ?_⟩
  have hmul :
      sSup (Set.range L) ≤ sSup (Set.range (relativeContour L)) * sSup (Set.range L) := by
    refine csSup_le (Set.range_nonempty L) ?_
    rintro _ ⟨θ, rfl⟩
    calc L θ = relativeContour L θ * sSup (Set.range L) := by
            rw [relativeContour_apply, div_mul_cancel₀ _ hpos.ne']
      _ ≤ sSup (Set.range (relativeContour L)) * sSup (Set.range L) :=
            mul_le_mul_of_nonneg_right (le_csSup hbdd_rel (mem_range_self θ)) hpos.le
  exact le_of_mul_le_mul_right (by simpa using hmul) hpos

/-- Scaling $L$ by a positive constant leaves `relativeContour L` invariant. -/
theorem relativeContour_const_mul {L : Θ → ℝ} {c : ℝ} (hc : 0 < c) :
    relativeContour (fun θ ↦ c * L θ) = relativeContour L := by
  ext θ
  have : Nonempty Θ := ⟨θ⟩
  by_cases hbdd : BddAbove (Set.range L)
  · obtain ⟨u, hu⟩ := hbdd
    have hbdd_mul : BddAbove (Set.range fun ϑ ↦ c * L ϑ) :=
      ⟨c * u, by rintro _ ⟨ϑ, rfl⟩; exact mul_le_mul_of_nonneg_left (hu (mem_range_self ϑ)) hc.le⟩
    have hbdd_orig : BddAbove (Set.range L) := ⟨u, hu⟩
    have hs_mul : sSup (Set.range fun ϑ ↦ c * L ϑ) = c * sSup (Set.range L) := by
      refine le_antisymm ?_ ?_
      · exact csSup_le (Set.range_nonempty _) (by
          rintro _ ⟨ϑ, rfl⟩
          exact mul_le_mul_of_nonneg_left (le_csSup hbdd_orig (mem_range_self ϑ)) hc.le)
      · have hdiv : sSup (Set.range L) ≤ (sSup (Set.range fun ϑ ↦ c * L ϑ)) / c := by
          refine csSup_le (Set.range_nonempty L) (by
            rintro _ ⟨ϑ, rfl⟩
            rw [le_div_iff₀ hc, mul_comm]
            exact le_csSup hbdd_mul (mem_range_self ϑ))
        exact mul_comm _ c ▸ (le_div_iff₀ hc).mp hdiv
    simp only [relativeContour_apply, hs_mul]
    by_cases hs : sSup (Set.range L) = 0
    · simp [hs]
    · field_simp
  · have hnbdd : ¬ BddAbove (Set.range fun ϑ ↦ c * L ϑ) := by
      rintro ⟨M, hM⟩
      exact hbdd ⟨M / c, by
        rintro _ ⟨ϑ, rfl⟩
        rw [le_div_iff₀ hc, mul_comm]
        exact hM (mem_range_self ϑ)⟩
    simp only [relativeContour_apply, Real.sSup_of_not_bddAbove hbdd,
      Real.sSup_of_not_bddAbove hnbdd, div_zero]

/-- Any possibility contour is fixed by `relativeContour`. -/
theorem relativeContour_eq_self {π : Θ → ℝ} (h : IsPossibilityContour π) :
    relativeContour π = π := by
  ext θ
  simp [relativeContour_apply, h.sSup_eq_one]

end PossibilityContours

/-! ### Score calibration and uniform model-class supremum contours -/

section ScoreContours

variable {Sample Param ι : Type*}

/-- Pushforward CDF calibration bound: for any probability measure $P$, any a.e. measurable real
score $f : \mathrm{Sample} \to \mathbb{R}$, and every $\alpha \ge 0$,
$P^{\mathrm{r}}(\{x \mid P^{\mathrm{r}}(\{x' \mid f(x') \le f(x)\}) \le \alpha\}) \le \alpha$
without assuming continuity or atomlessness of the score distribution. -/
theorem measureReal_sublevel_score_le [MeasurableSpace Sample] (P : Measure Sample)
    [IsProbabilityMeasure P] {f : Sample → ℝ} (hf : AEMeasurable f P) {α : ℝ} (hα : 0 ≤ α) :
    P.real {x : Sample | P.real {x' : Sample | f x' ≤ f x} ≤ α} ≤ α := by
  have hcdf : ∀ x : Sample, P.real {x' : Sample | f x' ≤ f x} = cdf (P.map f) (f x) := fun x ↦ by
    simpa [Set.preimage, Set.mem_Iic] using (Measure.cdf_map P f hf (f x)).symm
  simp_rw [hcdf]
  have hm : MeasurableSet {t : ℝ | cdf (P.map f) t ≤ α} :=
    (monotone_cdf (P.map f)).measurable measurableSet_Iic
  have hmap :
      P.real (f ⁻¹' {t : ℝ | cdf (P.map f) t ≤ α}) =
        (P.map f).real {t : ℝ | cdf (P.map f) t ≤ α} :=
    (map_measureReal_apply_of_aemeasurable hf hm).symm
  change P.real (f ⁻¹' {t : ℝ | cdf (P.map f) t ≤ α}) ≤ α
  rw [hmap]
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance
  exact Measure.measureReal_cdf_le_le (P.map f) hα

/-- The score-calibrated possibility contour
$\pi_x(\theta) = P_\theta^{\mathrm{r}}(\{x' \mid S(x', \theta) \le S(x, \theta)\})$
induced by a sampling family $P$ and real score $S : \mathrm{Sample} \to \mathrm{Param} \to
\mathbb{R}$. -/
noncomputable def scoreContour [MeasurableSpace Sample] (P : Param → Measure Sample)
    (S : Sample → Param → ℝ) (x : Sample) (θ : Param) : ℝ :=
  (P θ).real {x' : Sample | S x' θ ≤ S x θ}

/-- Definitional unfolding of `ProbabilityTheory.scoreContour`. -/
lemma scoreContour_def [MeasurableSpace Sample] (P : Param → Measure Sample)
    (S : Sample → Param → ℝ) (x : Sample) (θ : Param) :
    scoreContour P S x θ = (P θ).real {x' : Sample | S x' θ ≤ S x θ} := rfl

/-- Pointwise evaluation of `ProbabilityTheory.scoreContour`. -/
lemma scoreContour_apply [MeasurableSpace Sample] (P : Param → Measure Sample)
    (S : Sample → Param → ℝ) (x : Sample) (θ : Param) :
    scoreContour P S x θ = (P θ).real {x' : Sample | S x' θ ≤ S x θ} := rfl

/-- Every value of `scoreContour` is nonnegative. -/
lemma scoreContour_nonneg [MeasurableSpace Sample] (P : Param → Measure Sample)
    (S : Sample → Param → ℝ) (x : Sample) (θ : Param) : 0 ≤ scoreContour P S x θ :=
  measureReal_nonneg

/-- Under a probability measure $P_\theta$, `scoreContour P S x θ` never exceeds $1$. -/
lemma scoreContour_le_one [MeasurableSpace Sample] (P : Param → Measure Sample)
    (S : Sample → Param → ℝ) (x : Sample) (θ : Param) [IsProbabilityMeasure (P θ)] :
    scoreContour P S x θ ≤ 1 :=
  measureReal_le_one

/-- When $S(\cdot, \hat{\theta}) \le S(x, \hat{\theta})$ almost surely under a probability
measure $P_{\hat{\theta}}$, `scoreContour P S x θ̂` equals $1$. -/
theorem scoreContour_eq_one_of_ae_le [MeasurableSpace Sample] (P : Param → Measure Sample)
    (S : Sample → Param → ℝ) (x : Sample) {θhat : Param} [IsProbabilityMeasure (P θhat)]
    (hmle : ∀ᵐ x' ∂(P θhat), S x' θhat ≤ S x θhat) :
    scoreContour P S x θhat = 1 := by
  have heq : {x' : Sample | S x' θhat ≤ S x θhat} =ᵐ[P θhat] univ :=
    Filter.eventuallyEqSet_univ.mpr hmle
  rw [scoreContour_apply, measureReal_congr heq, probReal_univ]

/-- If every $P_\theta$ is a probability measure and some $\hat{\theta}$ achieves $S(\cdot,
\hat{\theta}) \le S(x, \hat{\theta})$ $P_{\hat{\theta}}$-almost surely (in particular at an
MLE of a relative likelihood), then `scoreContour P S x` is a possibility contour. -/
theorem isPossibilityContour_scoreContour [MeasurableSpace Sample] (P : Param → Measure Sample)
    (S : Sample → Param → ℝ) (x : Sample) (hP : ∀ θ : Param, IsProbabilityMeasure (P θ))
    (hmle : ∃ θhat : Param, ∀ᵐ x' ∂(P θhat), S x' θhat ≤ S x θhat) :
    IsPossibilityContour (scoreContour P S x) := by
  obtain ⟨θhat, hθhat⟩ := hmle
  have := hP θhat
  exact isPossibilityContour_of_exists_eq_one
    (fun θ ↦ ⟨scoreContour_nonneg P S x θ, have := hP θ; scoreContour_le_one P S x θ⟩)
    ⟨θhat, scoreContour_eq_one_of_ae_le P S x hθhat⟩

/-- **Pointwise Score Calibration**: for any parameter $\theta$ with probability sampling measure
$P_\theta$, a.e. measurable score $x' \mapsto S(x', \theta)$, and threshold $\alpha \ge 0$,
$P_\theta^{\mathrm{r}}(\{x \mid \pi_x(\theta) \le \alpha\}) \le \alpha$. -/
theorem measureReal_scoreContour_le [MeasurableSpace Sample] (P : Param → Measure Sample)
    (S : Sample → Param → ℝ) (θ : Param) [IsProbabilityMeasure (P θ)]
    (hS : AEMeasurable (fun x' ↦ S x' θ) (P θ)) {α : ℝ} (hα : 0 ≤ α) :
    (P θ).real {x : Sample | scoreContour P S x θ ≤ α} ≤ α :=
  measureReal_sublevel_score_le (P θ) hS hα

/-- Uniform existential equivalence for score-induced possibility measures:
$\{x \mid \exists A,\, \theta \in A \land \Pi_x(A) \le \alpha\} = \{x \mid \pi_x(\theta) \le
\alpha\}$. -/
theorem setOf_exists_possibilityMeasure_scoreContour_le [MeasurableSpace Sample]
    (P : Param → Measure Sample) (S : Sample → Param → ℝ) (θ : Param) (α : ℝ)
    (hP : ∀ ϑ : Param, IsProbabilityMeasure (P ϑ)) :
    {x : Sample | ∃ A : Set Param, θ ∈ A ∧
        possibilityMeasure (scoreContour P S x) A ≤ α} =
      {x : Sample | scoreContour P S x θ ≤ α} := by
  ext x
  refine ⟨?_, fun h ↦ ⟨{θ}, mem_singleton θ, by simpa⟩⟩
  rintro ⟨A, hθA, hle⟩
  have hbdd : BddAbove (scoreContour P S x '' A) :=
    ⟨1, by rintro _ ⟨ϑ, _, rfl⟩; have := hP ϑ; exact scoreContour_le_one P S x ϑ⟩
  exact (apply_le_possibilityMeasure hbdd hθA).trans hle

/-- **Strong Uniform Possibility-Measure Calibration**: for every parameter $\theta$, probability
family $P$, a.e. measurable score $x' \mapsto S(x', \theta)$, and $\alpha \ge 0$,
$P_\theta^{\mathrm{r}}(\{x \mid \exists A,\, \theta \in A \land \Pi_x(A) \le \alpha\}) \le
\alpha$. -/
theorem measureReal_exists_possibilityMeasure_scoreContour_le [MeasurableSpace Sample]
    (P : Param → Measure Sample) (S : Sample → Param → ℝ) (θ : Param)
    (hP : ∀ ϑ : Param, IsProbabilityMeasure (P ϑ))
    (hS : AEMeasurable (fun x' ↦ S x' θ) (P θ)) {α : ℝ} (hα : 0 ≤ α) :
    (P θ).real {x : Sample | ∃ A : Set Param, θ ∈ A ∧
        possibilityMeasure (scoreContour P S x) A ≤ α} ≤ α := by
  rw [setOf_exists_possibilityMeasure_scoreContour_le P S θ α hP]
  have := hP θ
  exact measureReal_scoreContour_le P S θ hS hα

/-- **Hypothesis-Test Calibration for Possibility Measures**: for any assertion $A$, any true
parameter $\theta \in A$, and any $\alpha \ge 0$, the probability of falsely refuting $A$ at level
$\alpha$ ($\Pi_X(A) \le \alpha$) is at most $\alpha$. -/
theorem measureReal_possibilityMeasure_scoreContour_le [MeasurableSpace Sample]
    (P : Param → Measure Sample) (S : Sample → Param → ℝ) {A : Set Param} {θ : Param}
    (hθA : θ ∈ A) (hP : ∀ ϑ : Param, IsProbabilityMeasure (P ϑ))
    (hS : AEMeasurable (fun x' ↦ S x' θ) (P θ)) {α : ℝ} (hα : 0 ≤ α) :
    (P θ).real {x : Sample | possibilityMeasure (scoreContour P S x) A ≤ α} ≤ α := by
  refine (measureReal_mono ?_).trans
    (measureReal_exists_possibilityMeasure_scoreContour_le P S θ hP hS hα)
  exact fun _ hx ↦ ⟨A, hθA, hx⟩

private lemma measureReal_compl_ge_of_measureReal_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : Set Ω) {α : ℝ} (hE : P.real Eᶜ ≤ α) :
    1 - α ≤ P.real E := by
  have huniv : (1 : ℝ) ≤ P.real E + P.real Eᶜ := by
    calc (1 : ℝ) = P.real (E ∪ Eᶜ) := by rw [union_compl_self, probReal_univ]
      _ ≤ P.real E + P.real Eᶜ := measureReal_union_le E Eᶜ
  linarith

/-- **Confidence-Region Calibration**: on any subset $\Theta_0 \subseteq \mathrm{Param}$ where
$P_\theta$ is a probability measure and $x' \mapsto S(x', \theta)$ is a.e. measurable, the
contour superlevel set $C_\alpha(x) = \{\theta \in \Theta_0 \mid \alpha < \pi_x(\theta)\}$ is a
$(1 - \alpha)$-confidence region on $\Theta_0$ (`ProbabilityTheory.IsConfidenceRegion`). -/
theorem isConfidenceRegion_scoreContour [MeasurableSpace Sample] (P : Param → Measure Sample)
    (S : Sample → Param → ℝ) (Θ₀ : Set Param)
    (hP : ∀ θ ∈ Θ₀, IsProbabilityMeasure (P θ))
    (hS : ∀ θ ∈ Θ₀, AEMeasurable (fun x' ↦ S x' θ) (P θ)) {α : ℝ} (hα : 0 ≤ α) :
    IsConfidenceRegion P Θ₀ (fun x ↦ {θ ∈ Θ₀ | α < scoreContour P S x θ}) α := by
  rw [isConfidenceRegion_iff]
  refine ⟨fun _ θ hθ ↦ hθ.1, fun θ hθ ↦ ?_⟩
  have := hP θ hθ
  have hcompl_eq : {x : Sample | θ ∈ {θ' ∈ Θ₀ | α < scoreContour P S x θ'}}ᶜ =
      {x : Sample | scoreContour P S x θ ≤ α} := by
    ext x
    simp [hθ]
  refine measureReal_compl_ge_of_measureReal_le (P θ) _ ?_
  rw [hcompl_eq]
  exact measureReal_scoreContour_le P S θ (hS θ hθ) hα

/-- The model-class supremum score contour
$\pi_x(\theta \mid \mathcal{M}) = \sup_{m \in \mathcal{M}} P_\theta^{(m)}(\{x' \mid S(x', \theta)
\le S(x, \theta)\})$ over an indexed collection $\mathcal{M} \subseteq \iota$ of sampling
families. -/
noncomputable def supScoreContour [MeasurableSpace Sample] (P : ι → Param → Measure Sample)
    (S : Sample → Param → ℝ) (ℳ : Set ι) (x : Sample) (θ : Param) : ℝ :=
  sSup ((fun m : ι ↦ scoreContour (P m) S x θ) '' ℳ)

/-- Definitional unfolding of `ProbabilityTheory.supScoreContour`. -/
lemma supScoreContour_def [MeasurableSpace Sample] (P : ι → Param → Measure Sample)
    (S : Sample → Param → ℝ) (ℳ : Set ι) (x : Sample) (θ : Param) :
    supScoreContour P S ℳ x θ = sSup ((fun m : ι ↦ scoreContour (P m) S x θ) '' ℳ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.supScoreContour`. -/
lemma supScoreContour_apply [MeasurableSpace Sample] (P : ι → Param → Measure Sample)
    (S : Sample → Param → ℝ) (ℳ : Set ι) (x : Sample) (θ : Param) :
    supScoreContour P S ℳ x θ = sSup ((fun m : ι ↦ scoreContour (P m) S x θ) '' ℳ) := rfl

/-- Nonnegativity of `supScoreContour`. -/
lemma supScoreContour_nonneg [MeasurableSpace Sample] (P : ι → Param → Measure Sample)
    (S : Sample → Param → ℝ) (ℳ : Set ι) (x : Sample) (θ : Param) :
    0 ≤ supScoreContour P S ℳ x θ := by
  rw [supScoreContour_def]
  exact Real.sSup_nonneg (by rintro _ ⟨m, _, rfl⟩; exact scoreContour_nonneg (P m) S x θ)

/-- Upper bound `supScoreContour P S ℳ x θ ≤ 1` when every $m \in \mathcal{M}$ gives a probability
measure at $\theta$. -/
lemma supScoreContour_le_one [MeasurableSpace Sample] (P : ι → Param → Measure Sample)
    (S : Sample → Param → ℝ) (ℳ : Set ι) (x : Sample) (θ : Param)
    (hP : ∀ m ∈ ℳ, IsProbabilityMeasure (P m θ)) :
    supScoreContour P S ℳ x θ ≤ 1 := by
  rw [supScoreContour_def]
  exact Real.sSup_le
    (by rintro _ ⟨m, hm, rfl⟩; have := hP m hm; exact scoreContour_le_one (P m) S x θ)
    zero_le_one

/-- Each model-specific contour in $\mathcal{M}$ is dominated pointwise by `supScoreContour`. -/
theorem scoreContour_le_supScoreContour [MeasurableSpace Sample] (P : ι → Param → Measure Sample)
    (S : Sample → Param → ℝ) (ℳ : Set ι) {m : ι} (hm : m ∈ ℳ) (x : Sample) (θ : Param)
    (hP : ∀ m' ∈ ℳ, IsProbabilityMeasure (P m' θ)) :
    scoreContour (P m) S x θ ≤ supScoreContour P S ℳ x θ := by
  rw [supScoreContour_def]
  exact le_csSup
    ⟨1, by rintro _ ⟨m', hm', rfl⟩; have := hP m' hm'; exact scoreContour_le_one _ _ _ _⟩
    (mem_image_of_mem _ hm)

/-- Monotonicity of `supScoreContour` in the model class $\mathcal{M}$. -/
theorem supScoreContour_mono [MeasurableSpace Sample] (P : ι → Param → Measure Sample)
    (S : Sample → Param → ℝ) {ℳ₁ ℳ₂ : Set ι} (hℳ : ℳ₁ ⊆ ℳ₂) (hne : ℳ₁.Nonempty)
    (x : Sample) (θ : Param) (hP : ∀ m ∈ ℳ₂, IsProbabilityMeasure (P m θ)) :
    supScoreContour P S ℳ₁ x θ ≤ supScoreContour P S ℳ₂ x θ := by
  rw [supScoreContour_def, supScoreContour_def]
  exact csSup_le_csSup
    ⟨1, by rintro _ ⟨m, hm, rfl⟩; have := hP m hm; exact scoreContour_le_one (P m) S x θ⟩
    (hne.image _) (image_mono hℳ)

/-- When $\mathcal{M}$ is nonempty, all $P_m(\theta)$ are probability measures, and some
$(\hat{m}, \hat{\theta})$ with $\hat{m} \in \mathcal{M}$ achieves $S(\cdot, \hat{\theta}) \le
S(x, \hat{\theta})$ $P_{\hat{m}}(\hat{\theta})$-almost surely, `supScoreContour P S ℳ x` is a
possibility contour. -/
theorem isPossibilityContour_supScoreContour [MeasurableSpace Sample]
    (P : ι → Param → Measure Sample) (S : Sample → Param → ℝ) (ℳ : Set ι) (x : Sample)
    (hP : ∀ m ∈ ℳ, ∀ θ : Param, IsProbabilityMeasure (P m θ))
    (hmle : ∃ m ∈ ℳ, ∃ θhat : Param, ∀ᵐ x' ∂(P m θhat), S x' θhat ≤ S x θhat) :
    IsPossibilityContour (supScoreContour P S ℳ x) := by
  obtain ⟨m, hm, θhat, hθhat⟩ := hmle
  have := hP m hm θhat
  have hle1 : supScoreContour P S ℳ x θhat ≤ 1 :=
    supScoreContour_le_one P S ℳ x θhat fun m' hm' ↦ hP m' hm' θhat
  have hge1 : 1 ≤ supScoreContour P S ℳ x θhat := by
    calc (1 : ℝ) = scoreContour (P m) S x θhat :=
          (scoreContour_eq_one_of_ae_le (P m) S x hθhat).symm
      _ ≤ supScoreContour P S ℳ x θhat :=
          scoreContour_le_supScoreContour P S ℳ hm x θhat fun m' hm' ↦ hP m' hm' θhat
  exact isPossibilityContour_of_exists_eq_one
    (fun θ ↦ ⟨supScoreContour_nonneg P S ℳ x θ,
      supScoreContour_le_one P S ℳ x θ fun m' hm' ↦ hP m' hm' θ⟩)
    ⟨θhat, le_antisymm hle1 hge1⟩

/-- Uniform pointwise calibration of `supScoreContour` over every model $m \in \mathcal{M}$. -/
theorem supScoreContour_measureReal_le [MeasurableSpace Sample] (P : ι → Param → Measure Sample)
    (S : Sample → Param → ℝ) (ℳ : Set ι) {m : ι} (hm : m ∈ ℳ) (θ : Param)
    (hP : ∀ m' ∈ ℳ, IsProbabilityMeasure (P m' θ))
    (hS : AEMeasurable (fun x' ↦ S x' θ) (P m θ)) {α : ℝ} (hα : 0 ≤ α) :
    (P m θ).real {x : Sample | supScoreContour P S ℳ x θ ≤ α} ≤ α := by
  have := hP m hm
  refine (measureReal_mono ?_).trans (measureReal_scoreContour_le (P m) S θ hS hα)
  exact fun x hx ↦ (scoreContour_le_supScoreContour P S ℳ hm x θ hP).trans hx

/-- Uniform hypothesis-test calibration of the possibility measure induced by
`supScoreContour`. -/
theorem supScoreContour_possibilityMeasure_le [MeasurableSpace Sample]
    (P : ι → Param → Measure Sample) (S : Sample → Param → ℝ) (ℳ : Set ι)
    {m : ι} (hm : m ∈ ℳ) {A : Set Param} {θ : Param} (hθA : θ ∈ A)
    (hP : ∀ m' ∈ ℳ, ∀ ϑ : Param, IsProbabilityMeasure (P m' ϑ))
    (hS : AEMeasurable (fun x' ↦ S x' θ) (P m θ)) {α : ℝ} (hα : 0 ≤ α) :
    (P m θ).real {x : Sample | possibilityMeasure (supScoreContour P S ℳ x) A ≤ α} ≤ α := by
  have hsub : {x : Sample | possibilityMeasure (supScoreContour P S ℳ x) A ≤ α} ⊆
      {x : Sample | supScoreContour P S ℳ x θ ≤ α} := fun x hx ↦ by
    have hbdd : BddAbove (supScoreContour P S ℳ x '' A) :=
      ⟨1, by rintro _ ⟨ϑ, _, rfl⟩; exact supScoreContour_le_one P S ℳ x ϑ fun m' hm' ↦ hP m' hm' ϑ⟩
    exact (apply_le_possibilityMeasure hbdd hθA).trans hx
  have := hP m hm θ
  exact (measureReal_mono hsub).trans
    (supScoreContour_measureReal_le P S ℳ hm θ (fun m' hm' ↦ hP m' hm' θ) hS hα)

/-- Simultaneous confidence-region validity of `supScoreContour` across every model $m \in
\mathcal{M}$: for every $m \in \mathcal{M}$, $x \mapsto \{\theta \in \Theta_0 \mid \alpha <
\pi_x(\theta \mid \mathcal{M})\}$ is a $(1 - \alpha)$-confidence region under $P_m$ on
$\Theta_0$. -/
theorem isConfidenceRegion_supScoreContour [MeasurableSpace Sample]
    (P : ι → Param → Measure Sample) (S : Sample → Param → ℝ) (ℳ : Set ι) (Θ₀ : Set Param)
    {m : ι} (hm : m ∈ ℳ) (hP : ∀ m' ∈ ℳ, ∀ θ ∈ Θ₀, IsProbabilityMeasure (P m' θ))
    (hS : ∀ θ ∈ Θ₀, AEMeasurable (fun x' ↦ S x' θ) (P m θ)) {α : ℝ} (hα : 0 ≤ α) :
    IsConfidenceRegion (P m) Θ₀ (fun x ↦ {θ ∈ Θ₀ | α < supScoreContour P S ℳ x θ}) α := by
  rw [isConfidenceRegion_iff]
  refine ⟨fun _ θ hθ ↦ hθ.1, fun θ hθ ↦ ?_⟩
  have := hP m hm θ hθ
  have hcompl_eq : {x : Sample | θ ∈ {θ' ∈ Θ₀ | α < supScoreContour P S ℳ x θ'}}ᶜ =
      {x : Sample | supScoreContour P S ℳ x θ ≤ α} := by
    ext x
    simp [hθ]
  refine measureReal_compl_ge_of_measureReal_le (P m θ) _ ?_
  rw [hcompl_eq]
  exact supScoreContour_measureReal_le P S ℳ hm θ (fun m' hm' ↦ hP m' hm' θ hθ) (hS θ hθ) hα

/-- Convex-hull upper bound on `supScoreContour`: for any finite convex combination
$\sum_{j \in s} w_j P_{m_j}(\theta)$ of $\theta$-slice measures with $m_j \in \mathcal{M}$,
the score sublevel probability under the mixture is bounded above by
`supScoreContour P S ℳ x θ`. -/
theorem measureReal_finset_mixture_le_supScoreContour [MeasurableSpace Sample]
    (P : ι → Param → Measure Sample) (S : Sample → Param → ℝ) (ℳ : Set ι)
    {κ : Type*} (s : Finset κ) (w : κ → ℝ) (m : κ → ι)
    (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j = 1) (hm : ∀ j ∈ s, m j ∈ ℳ)
    (x : Sample) (θ : Param) (hP : ∀ m' ∈ ℳ, IsProbabilityMeasure (P m' θ)) :
    (∑ j ∈ s, ENNReal.ofReal (w j) • P (m j) θ).real {x' : Sample | S x' θ ≤ S x θ} ≤
      supScoreContour P S ℳ x θ := by
  classical
  let E : Set Sample := {x' : Sample | S x' θ ≤ S x θ}
  have heval : (∑ j ∈ s, ENNReal.ofReal (w j) • P (m j) θ).real E =
      ∑ j ∈ s, w j * scoreContour (P (m j)) S x θ := by
    rw [measureReal_def, FunLike.coe_sum, Finset.sum_apply,
      ENNReal.toReal_sum (fun j hj ↦ by
        have := hP (m j) (hm j hj)
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (P (m j) θ) E))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hw_nn j hj), scoreContour_apply, measureReal_def, E]
  rw [heval]
  calc ∑ j ∈ s, w j * scoreContour (P (m j)) S x θ
      ≤ ∑ j ∈ s, w j * supScoreContour P S ℳ x θ := by
        refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn j hj)
        exact scoreContour_le_supScoreContour P S ℳ (hm j hj) x θ hP
    _ = (∑ j ∈ s, w j) * supScoreContour P S ℳ x θ := (Finset.sum_mul s w _).symm
    _ = supScoreContour P S ℳ x θ := by rw [hw_sum, one_mul]

end ScoreContours

/-! ### Prior-mixture Bayes factors, e-variables, and variational infimum -/

section BayesFactors

variable {Sample Param : Type*}

/-- The prior-mixture Bayes factor (ratio of parametric likelihood to prior predictive density)
in `ℝ≥0∞`:
$\eta_Q(x, \theta) = p_\theta(x) / \int_\Theta p_\vartheta(x)\,\mathrm{d}Q(\vartheta)$.
Working in `ℝ≥0∞` prevents zero-denominator totalization artifacts when $p_\theta(x) > 0$ and
$\int p_\vartheta(x)\,\mathrm{d}Q(\vartheta) = 0$. -/
noncomputable def bayesFactorENNReal [MeasurableSpace Param] (p : Param → Sample → ℝ≥0∞)
    (Q : Measure Param) (x : Sample) (θ : Param) : ℝ≥0∞ :=
  p θ x / ∫⁻ ϑ, p ϑ x ∂Q

/-- Definitional unfolding of `ProbabilityTheory.bayesFactorENNReal`. -/
lemma bayesFactorENNReal_def [MeasurableSpace Param] (p : Param → Sample → ℝ≥0∞)
    (Q : Measure Param) (x : Sample) (θ : Param) :
    bayesFactorENNReal p Q x θ = p θ x / ∫⁻ ϑ, p ϑ x ∂Q := rfl

/-- Pointwise evaluation of `ProbabilityTheory.bayesFactorENNReal`. -/
lemma bayesFactorENNReal_apply [MeasurableSpace Param] (p : Param → Sample → ℝ≥0∞)
    (Q : Measure Param) (x : Sample) (θ : Param) :
    bayesFactorENNReal p Q x θ = p θ x / ∫⁻ ϑ, p ϑ x ∂Q := rfl

/-- The reciprocal prior-mixture Bayes factor in `ℝ`:
$\eta_Q(x, \theta)^{-1} = \bigl(\int_\Theta p_\vartheta(x)\,\mathrm{d}Q(\vartheta) /
p_\theta(x)\bigr)^{\mathrm{r}}$. -/
noncomputable def invBayesFactor [MeasurableSpace Param] (p : Param → Sample → ℝ≥0∞)
    (Q : Measure Param) (θ : Param) (x : Sample) : ℝ :=
  ((∫⁻ ϑ, p ϑ x ∂Q) / p θ x).toReal

/-- Definitional unfolding of `ProbabilityTheory.invBayesFactor`. -/
lemma invBayesFactor_def [MeasurableSpace Param] (p : Param → Sample → ℝ≥0∞)
    (Q : Measure Param) (θ : Param) (x : Sample) :
    invBayesFactor p Q θ x = ((∫⁻ ϑ, p ϑ x ∂Q) / p θ x).toReal := rfl

/-- Pointwise evaluation of `ProbabilityTheory.invBayesFactor`. -/
lemma invBayesFactor_apply [MeasurableSpace Param] (p : Param → Sample → ℝ≥0∞)
    (Q : Measure Param) (θ : Param) (x : Sample) :
    invBayesFactor p Q θ x = ((∫⁻ ϑ, p ϑ x ∂Q) / p θ x).toReal := rfl

/-- Every value of `invBayesFactor` is nonnegative. -/
lemma invBayesFactor_nonneg [MeasurableSpace Param] (p : Param → Sample → ℝ≥0∞)
    (Q : Measure Param) (θ : Param) (x : Sample) :
    0 ≤ invBayesFactor p Q θ x :=
  ENNReal.toReal_nonneg

/-- The truncated prior-mixture Bayes factor contour in `[0, 1]`:
$\tilde{\eta}_Q(x, \theta) = \min(\eta_Q(x, \theta), 1)^{\mathrm{r}}$. -/
noncomputable def truncBayesFactor [MeasurableSpace Param] (p : Param → Sample → ℝ≥0∞)
    (Q : Measure Param) (x : Sample) (θ : Param) : ℝ :=
  (min (bayesFactorENNReal p Q x θ) 1).toReal

/-- Definitional unfolding of `ProbabilityTheory.truncBayesFactor`. -/
lemma truncBayesFactor_def [MeasurableSpace Param] (p : Param → Sample → ℝ≥0∞)
    (Q : Measure Param) (x : Sample) (θ : Param) :
    truncBayesFactor p Q x θ = (min (bayesFactorENNReal p Q x θ) 1).toReal := rfl

/-- Pointwise evaluation of `ProbabilityTheory.truncBayesFactor`. -/
lemma truncBayesFactor_apply [MeasurableSpace Param] (p : Param → Sample → ℝ≥0∞)
    (Q : Measure Param) (x : Sample) (θ : Param) :
    truncBayesFactor p Q x θ = (min (bayesFactorENNReal p Q x θ) 1).toReal := rfl

/-- Every value of `truncBayesFactor` lies in `[0, 1]`. -/
lemma truncBayesFactor_mem_Icc [MeasurableSpace Param] (p : Param → Sample → ℝ≥0∞)
    (Q : Measure Param) (x : Sample) (θ : Param) :
    0 ≤ truncBayesFactor p Q x θ ∧ truncBayesFactor p Q x θ ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [truncBayesFactor_apply, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right _ _)

/-- **Likelihood Proportionality Invariance of Bayes Factors**: scaling $p_\vartheta(x)$ by any
strictly positive finite data-dependent factor $c(x) \in (0, \infty)$ leaves `bayesFactorENNReal`
(and hence `invBayesFactor` and `truncBayesFactor`) unchanged. -/
theorem bayesFactorENNReal_const_mul [MeasurableSpace Param] (p : Param → Sample → ℝ≥0∞)
    (Q : Measure Param) {c : Sample → ℝ≥0∞} (hc_pos : ∀ x, c x ≠ 0) (hc_top : ∀ x, c x ≠ ⊤)
    (x : Sample) (θ : Param) :
    bayesFactorENNReal (fun ϑ y ↦ c y * p ϑ y) Q x θ = bayesFactorENNReal p Q x θ := by
  rw [bayesFactorENNReal_apply, bayesFactorENNReal_apply, lintegral_const_mul' _ _ (hc_top x)]
  exact ENNReal.mul_div_mul_left _ _ (hc_pos x) (hc_top x)

/-- Proportionality invariance of `invBayesFactor` under strictly positive finite data-dependent
rescaling $p_\vartheta(x) \mapsto c(x) p_\vartheta(x)$. -/
theorem invBayesFactor_const_mul [MeasurableSpace Param] (p : Param → Sample → ℝ≥0∞)
    (Q : Measure Param) {c : Sample → ℝ≥0∞} (hc_pos : ∀ x, c x ≠ 0) (hc_top : ∀ x, c x ≠ ⊤)
    (θ : Param) (x : Sample) :
    invBayesFactor (fun ϑ y ↦ c y * p ϑ y) Q θ x = invBayesFactor p Q θ x := by
  rw [invBayesFactor_apply, invBayesFactor_apply, lintegral_const_mul' _ _ (hc_top x),
    ENNReal.mul_div_mul_left _ _ (hc_pos x) (hc_top x)]

/-- Proportionality invariance of `truncBayesFactor` under strictly positive finite data-dependent
rescaling $p_\vartheta(x) \mapsto c(x) p_\vartheta(x)$. -/
theorem truncBayesFactor_const_mul [MeasurableSpace Param] (p : Param → Sample → ℝ≥0∞)
    (Q : Measure Param) {c : Sample → ℝ≥0∞} (hc_pos : ∀ x, c x ≠ 0) (hc_top : ∀ x, c x ≠ ⊤)
    (x : Sample) (θ : Param) :
    truncBayesFactor (fun ϑ y ↦ c y * p ϑ y) Q x θ = truncBayesFactor p Q x θ := by
  simp only [truncBayesFactor_apply, bayesFactorENNReal_const_mul p Q hc_pos hc_top]

/-- Exact lintegral evaluation of the reciprocal Bayes factor under the parametric model
$\mu.\mathrm{withDensity}(p_\theta)$: the integral over $\mathcal{X}$ equals the prior
predictive measure of $\{x \mid 0 < p_\theta(x)\}$. -/
theorem lintegral_invBayesFactor_withDensity [MeasurableSpace Sample] [MeasurableSpace Param]
    (μ : Measure Sample) (p : Param → Sample → ℝ≥0∞)
    (hp_meas : Measurable (Function.uncurry p)) (Q : Measure Param) [IsProbabilityMeasure Q]
    (θ : Param) (hp_fin : ∫⁻ x, p θ x ∂μ ≠ ⊤) :
    ∫⁻ x, (∫⁻ ϑ, p ϑ x ∂Q) / p θ x ∂(μ.withDensity (p θ)) =
      (μ.withDensity fun x ↦ ∫⁻ ϑ, p ϑ x ∂Q) {x : Sample | 0 < p θ x} := by
  let mQ : Sample → ℝ≥0∞ := fun x ↦ ∫⁻ ϑ, p ϑ x ∂Q
  have hpθ_meas : Measurable (p θ) := hp_meas.of_uncurry_left
  have hmQ_meas : Measurable mQ := hp_meas.lintegral_prod_left'
  have hmQ_ratio_meas : Measurable (fun x ↦ mQ x / p θ x) := hmQ_meas.div hpθ_meas
  rw [lintegral_withDensity_eq_lintegral_mul₀ hpθ_meas.aemeasurable hmQ_ratio_meas.aemeasurable,
    withDensity_apply _ (measurableSet_lt measurable_const hpθ_meas),
    ← lintegral_indicator (measurableSet_lt measurable_const hpθ_meas)]
  have hae : ∀ᵐ x ∂μ, p θ x ≠ ⊤ := (ae_lt_top hpθ_meas hp_fin).mono fun _ hx ↦ hx.ne
  refine lintegral_congr_ae (hae.mono fun x htop ↦ ?_)
  by_cases hpos : (0 : ℝ≥0∞) < p θ x
  · simp only [Set.indicator_of_mem (show x ∈ {y : Sample | 0 < p θ y} from hpos)]
    change p θ x * (mQ x / p θ x) = mQ x
    rw [mul_comm, ENNReal.div_mul_cancel hpos.ne' htop]
  · have h0 : p θ x = 0 := not_lt.mp hpos |>.antisymm bot_le
    change p θ x * (mQ x / p θ x) = _
    rw [h0, zero_mul, Set.indicator_of_notMem hpos]

/-- If every density $p_\vartheta$ satisfies $\int p_\vartheta\,\mathrm{d}\mu \le 1$, then the
prior predictive density $m_Q(x) = \int p_\vartheta(x)\,\mathrm{d}Q(\vartheta)$ satisfies
$\int m_Q\,\mathrm{d}\mu \le 1$. -/
theorem lintegral_lintegral_bayes_le_one [MeasurableSpace Sample] [MeasurableSpace Param]
    (μ : Measure Sample) [SigmaFinite μ] (p : Param → Sample → ℝ≥0∞)
    (hp_meas : Measurable (Function.uncurry p)) (Q : Measure Param) [IsProbabilityMeasure Q]
    (hp_le : ∀ ϑ : Param, ∫⁻ x, p ϑ x ∂μ ≤ 1) :
    ∫⁻ x, ∫⁻ ϑ, p ϑ x ∂Q ∂μ ≤ 1 := by
  rw [← lintegral_lintegral_swap hp_meas.aemeasurable]
  calc ∫⁻ ϑ, ∫⁻ x, p ϑ x ∂μ ∂Q
      ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂Q := lintegral_mono fun ϑ ↦ hp_le ϑ
    _ = 1 := by simp

private lemma ae_withDensity_pos_and_lt_top [MeasurableSpace Sample] [MeasurableSpace Param]
    (μ : Measure Sample) [SigmaFinite μ] (p : Param → Sample → ℝ≥0∞)
    (hp_meas : Measurable (Function.uncurry p)) (Q : Measure Param) [IsProbabilityMeasure Q]
    (θ : Param) (hp_le : ∀ ϑ : Param, ∫⁻ x, p ϑ x ∂μ ≤ 1) :
    ∀ᵐ x ∂(μ.withDensity (p θ)),
      (∫⁻ ϑ, p ϑ x ∂Q) / p θ x < ⊤ := by
  let mQ : Sample → ℝ≥0∞ := fun x ↦ ∫⁻ ϑ, p ϑ x ∂Q
  have hpθ_meas : Measurable (p θ) := hp_meas.of_uncurry_left
  have hmQ_meas : Measurable mQ := hp_meas.lintegral_prod_left'
  have hmQ_fin : ∫⁻ x, mQ x ∂μ ≠ ⊤ :=
    ((lintegral_lintegral_bayes_le_one μ p hp_meas Q hp_le).trans_lt ENNReal.one_lt_top).ne
  have hmQ_lt : ∀ᵐ x ∂μ, mQ x < ⊤ := ae_lt_top hmQ_meas hmQ_fin
  have hmQ_lt_with : ∀ᵐ x ∂(μ.withDensity (p θ)), mQ x < ⊤ :=
    (withDensity_absolutelyContinuous μ (p θ)) hmQ_lt
  have hzero_null : μ.withDensity (p θ) {x : Sample | p θ x = 0} = 0 := by
    rw [withDensity_apply _ (measurableSet_eq_fun hpθ_meas measurable_const)]
    exact setLIntegral_eq_zero (measurableSet_eq_fun hpθ_meas measurable_const) fun _ hx ↦ hx
  have hpos_ae : ∀ᵐ x ∂(μ.withDensity (p θ)), 0 < p θ x := by
    rw [ae_iff]
    simpa [not_lt, nonpos_iff_eq_zero] using hzero_null
  filter_upwards [hmQ_lt_with, hpos_ae] with x h1 h2
  exact ENNReal.div_lt_top h1.ne h2.ne'

/-- **Bayes-Factor Expectation Identity (Support-Restricted Form)**: for any parametric
sub-probability density family $p_\vartheta$ with $\int p_\vartheta\,\mathrm{d}\mu \le 1$ and
prior probability measure $Q$,
$\int \eta_Q(X, \theta)^{-1}\,\mathrm{d}P_\theta = P_Q(\{x \mid 0 < p_\theta(x)\}) \le 1$.
Strict inequality holds whenever $P_Q$ assigns positive mass to $\{x \mid p_\theta(x) = 0\}$. -/
theorem integral_invBayesFactor_withDensity [MeasurableSpace Sample] [MeasurableSpace Param]
    (μ : Measure Sample) [SigmaFinite μ] (p : Param → Sample → ℝ≥0∞)
    (hp_meas : Measurable (Function.uncurry p)) (Q : Measure Param) [IsProbabilityMeasure Q]
    (θ : Param) (hp_le : ∀ ϑ : Param, ∫⁻ x, p ϑ x ∂μ ≤ 1) :
    ∫ x, invBayesFactor p Q θ x ∂(μ.withDensity (p θ)) =
      (μ.withDensity fun x ↦ ∫⁻ ϑ, p ϑ x ∂Q).real {x : Sample | 0 < p θ x} := by
  let mQ : Sample → ℝ≥0∞ := fun x ↦ ∫⁻ ϑ, p ϑ x ∂Q
  have hpθ_meas : Measurable (p θ) := hp_meas.of_uncurry_left
  have hmQ_meas : Measurable mQ := hp_meas.lintegral_prod_left'
  have hr_meas : Measurable (fun x ↦ mQ x / p θ x) := hmQ_meas.div hpθ_meas
  have hfin : ∫⁻ x, p θ x ∂μ ≠ ⊤ := ((hp_le θ).trans_lt ENNReal.one_lt_top).ne
  have hae_lt := ae_withDensity_pos_and_lt_top μ p hp_meas Q θ hp_le
  simp only [invBayesFactor_def]
  rw [integral_toReal hr_meas.aemeasurable hae_lt,
    lintegral_invBayesFactor_withDensity μ p hp_meas Q θ hfin, measureReal_def]

/-- **Bayes-Factor E-Variable Calibration**: under $\int p_\vartheta\,\mathrm{d}\mu \le 1$,
`invBayesFactor p Q θ` is a genuine e-variable (`ProbabilityTheory.IsEVariable`) under
$P_\theta = \mu.\mathrm{withDensity}(p_\theta)$. -/
theorem isEVariable_invBayesFactor [MeasurableSpace Sample] [MeasurableSpace Param]
    (μ : Measure Sample) [SigmaFinite μ] (p : Param → Sample → ℝ≥0∞)
    (hp_meas : Measurable (Function.uncurry p)) (Q : Measure Param) [IsProbabilityMeasure Q]
    (θ : Param) (hp_le : ∀ ϑ : Param, ∫⁻ x, p ϑ x ∂μ ≤ 1) :
    IsEVariable (invBayesFactor p Q θ) (μ.withDensity (p θ)) := by
  let mQ : Sample → ℝ≥0∞ := fun x ↦ ∫⁻ ϑ, p ϑ x ∂Q
  let Pθ := μ.withDensity (p θ)
  let PQ := μ.withDensity mQ
  have hpθ_meas : Measurable (p θ) := hp_meas.of_uncurry_left
  have hmQ_meas : Measurable mQ := hp_meas.lintegral_prod_left'
  have hr_meas : Measurable (fun x ↦ mQ x / p θ x) := hmQ_meas.div hpθ_meas
  have hfin_p : ∫⁻ x, p θ x ∂μ ≠ ⊤ := ((hp_le θ).trans_lt ENNReal.one_lt_top).ne
  have hmQ_le := lintegral_lintegral_bayes_le_one μ p hp_meas Q hp_le
  have hlint_le : ∫⁻ x, mQ x / p θ x ∂Pθ ≤ 1 := by
    rw [lintegral_invBayesFactor_withDensity μ p hp_meas Q θ hfin_p,
      withDensity_apply _ (measurableSet_lt measurable_const hpθ_meas)]
    exact (setLIntegral_le_lintegral _ _).trans hmQ_le
  have hint : Integrable (invBayesFactor p Q θ) Pθ :=
    integrable_toReal_of_lintegral_ne_top hr_meas.aemeasurable
      (hlint_le.trans_lt ENNReal.one_lt_top).ne
  refine ⟨hint, Eventually.of_forall fun x ↦ invBayesFactor_nonneg p Q θ x, ?_⟩
  rw [integral_invBayesFactor_withDensity μ p hp_meas Q θ hp_le, measureReal_def]
  have hPQ_le : PQ {x : Sample | 0 < p θ x} ≤ 1 := by
    change (μ.withDensity mQ) {x : Sample | 0 < p θ x} ≤ 1
    rw [withDensity_apply _ (measurableSet_lt measurable_const hpθ_meas)]
    exact (setLIntegral_le_lintegral _ _).trans hmQ_le
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hPQ_le

/-- **Markov Tail Calibration of `bayesFactorENNReal`**: under $\int p_\vartheta\,\mathrm{d}\mu
\le 1$, for every $\alpha \ge 0$ (including $\alpha = 0$),
$P_\theta^{\mathrm{r}}(\{x \mid \eta_Q(x, \theta) \le \alpha\}) \le \alpha$. -/
theorem measureReal_bayesFactorENNReal_le [MeasurableSpace Sample] [MeasurableSpace Param]
    (μ : Measure Sample) [SigmaFinite μ] (p : Param → Sample → ℝ≥0∞)
    (hp_meas : Measurable (Function.uncurry p)) (Q : Measure Param) [IsProbabilityMeasure Q]
    (θ : Param) (hp_le : ∀ ϑ : Param, ∫⁻ x, p ϑ x ∂μ ≤ 1) {α : ℝ} (hα : 0 ≤ α) :
    (μ.withDensity (p θ)).real {x : Sample | bayesFactorENNReal p Q x θ ≤ ENNReal.ofReal α} ≤
      α := by
  let mQ : Sample → ℝ≥0∞ := fun x ↦ ∫⁻ ϑ, p ϑ x ∂Q
  let Pθ := μ.withDensity (p θ)
  have hpθ_meas : Measurable (p θ) := hp_meas.of_uncurry_left
  have hmQ_meas : Measurable mQ := hp_meas.lintegral_prod_left'
  have hmQ_fin : ∫⁻ x, mQ x ∂μ ≠ ⊤ :=
    ((lintegral_lintegral_bayes_le_one μ p hp_meas Q hp_le).trans_lt ENNReal.one_lt_top).ne
  have hmQ_lt : ∀ᵐ x ∂Pθ, mQ x < ⊤ :=
    (withDensity_absolutelyContinuous μ (p θ)) (ae_lt_top hmQ_meas hmQ_fin)
  have hzero_null : Pθ {x : Sample | p θ x = 0} = 0 := by
    change (μ.withDensity (p θ)) {x : Sample | p θ x = 0} = 0
    rw [withDensity_apply _ (measurableSet_eq_fun hpθ_meas measurable_const)]
    exact setLIntegral_eq_zero (measurableSet_eq_fun hpθ_meas measurable_const) fun _ hx ↦ hx
  have hpos_ae : ∀ᵐ x ∂Pθ, 0 < p θ x := by
    rw [ae_iff]
    simpa [not_lt, nonpos_iff_eq_zero] using hzero_null
  rcases hα.eq_or_lt with rfl | hα_pos
  · have hzero : Pθ {x : Sample | bayesFactorENNReal p Q x θ ≤ ENNReal.ofReal 0} = 0 := by
      rw [ENNReal.ofReal_zero, ← nonpos_iff_eq_zero]
      have hae_not : ∀ᵐ x ∂Pθ, ¬ (bayesFactorENNReal p Q x θ ≤ 0) := by
        filter_upwards [hmQ_lt, hpos_ae] with x hmQ hxpos
        rw [bayesFactorENNReal_apply, nonpos_iff_eq_zero, ENNReal.div_eq_zero_iff]
        rintro (h | h)
        · exact hxpos.ne' h
        · exact hmQ.ne h
      exact (measure_mono_null (fun x hx ↦ not_not.mpr hx) (ae_iff.mp hae_not)).le
    change Pθ.real {x : Sample | bayesFactorENNReal p Q x θ ≤ ENNReal.ofReal 0} ≤ 0
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
  · have hev := isEVariable_invBayesFactor μ p hp_meas Q θ hp_le
    have hmark := hev.measureReal_one_div_le hα_pos
    have : IsFiniteMeasure Pθ :=
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
          exact (hp_le θ).trans_lt ENNReal.one_lt_top⟩
    have hsub_ae : {x : Sample | bayesFactorENNReal p Q x θ ≤ ENNReal.ofReal α} ≤ᵐ[Pθ]
        {x : Sample | 1 / α ≤ invBayesFactor p Q θ x} := by
      filter_upwards [hmQ_lt, hpos_ae] with x hmQ hxpos hxle
      rw [bayesFactorENNReal_apply] at hxle
      have hmul : p θ x ≤ ENNReal.ofReal α * mQ x :=
        (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl hmQ.ne)).mp hxle
      have hdiv : (ENNReal.ofReal α)⁻¹ * p θ x ≤ mQ x := by
        calc (ENNReal.ofReal α)⁻¹ * p θ x
            ≤ (ENNReal.ofReal α)⁻¹ * (ENNReal.ofReal α * mQ x) := mul_le_mul' le_rfl hmul
          _ = ((ENNReal.ofReal α)⁻¹ * ENNReal.ofReal α) * mQ x := by rw [mul_assoc]
          _ ≤ 1 * mQ x := mul_le_mul' (ENNReal.inv_mul_le_one (ENNReal.ofReal α)) le_rfl
          _ = mQ x := one_mul _
      have hbf : (ENNReal.ofReal α)⁻¹ ≤ mQ x / p θ x :=
        (ENNReal.le_div_iff_mul_le (Or.inl hxpos.ne') (Or.inr hmQ.ne)).mpr hdiv
      have hratio_lt : mQ x / p θ x < ⊤ := ENNReal.div_lt_top hmQ.ne hxpos.ne'
      have htoReal := ENNReal.toReal_mono hratio_lt.ne hbf
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hα_pos.le, ← one_div] at htoReal
      simpa [invBayesFactor_apply] using htoReal
    rw [measureReal_def]
    exact (ENNReal.toReal_mono (measure_ne_top Pθ _) (measure_mono_ae hsub_ae)).trans
      (by simpa [measureReal_def] using hmark)

/-- Under a probability measure $Q$ with measurable likelihood $\vartheta \mapsto p_\vartheta(x)$
satisfying $0 < \int p_\vartheta(x)\,\mathrm{d}Q(\vartheta) < \infty$, there exists some
$\theta$ with $\int p_\vartheta(x)\,\mathrm{d}Q(\vartheta) \le p_\theta(x)$, so
`truncBayesFactor p Q x` attains $1$ and is a possibility contour. -/
theorem isPossibilityContour_truncBayesFactor [MeasurableSpace Param]
    (p : Param → Sample → ℝ≥0∞) (Q : Measure Param) [IsProbabilityMeasure Q]
    (x : Sample) (hp_meas : Measurable (fun ϑ ↦ p ϑ x))
    (hm_pos : 0 < ∫⁻ ϑ, p ϑ x ∂Q) (hm_lt : ∫⁻ ϑ, p ϑ x ∂Q < ⊤) :
    IsPossibilityContour (truncBayesFactor p Q x) := by
  let m : ℝ≥0∞ := ∫⁻ ϑ, p ϑ x ∂Q
  have hex : ∃ θ : Param, m ≤ p θ x := by
    by_contra hnot
    push Not at hnot
    have hpos : ∀ ϑ, 0 < m - p ϑ x := fun ϑ ↦ tsub_pos_of_lt (hnot ϑ)
    have hdiff_pos : 0 < ∫⁻ ϑ, (m - p ϑ x) ∂Q := by
      rw [lintegral_pos_iff_support (f := fun ϑ ↦ m - p ϑ x) (measurable_const.sub hp_meas)]
      have hsupp : Function.support (fun ϑ ↦ m - p ϑ x) = univ :=
        eq_univ_of_forall fun ϑ ↦ (hpos ϑ).ne'
      rw [hsupp]
      simp
    have hsum : ∫⁻ ϑ, (p ϑ x + (m - p ϑ x)) ∂Q = ∫⁻ ϑ, m ∂Q :=
      lintegral_congr fun ϑ ↦ add_tsub_cancel_of_le (hnot ϑ).le
    rw [lintegral_add_left hp_meas, lintegral_const, measure_univ, mul_one] at hsum
    have hadd_eq : m + ∫⁻ ϑ, (m - p ϑ x) ∂Q = m := hsum
    have hdiff_lt : ∫⁻ ϑ, (m - p ϑ x) ∂Q < ⊤ :=
      calc ∫⁻ ϑ, (m - p ϑ x) ∂Q
          ≤ m + ∫⁻ ϑ, (m - p ϑ x) ∂Q := le_add_self
        _ = m := hadd_eq
        _ < ⊤ := hm_lt
    have hreal : m.toReal + (∫⁻ ϑ, (m - p ϑ x) ∂Q).toReal = m.toReal := by
      have h := congrArg ENNReal.toReal hadd_eq
      rwa [ENNReal.toReal_add hm_lt.ne hdiff_lt.ne] at h
    have h0_real : (∫⁻ ϑ, (m - p ϑ x) ∂Q).toReal = 0 := by linarith
    have h0 : ∫⁻ ϑ, (m - p ϑ x) ∂Q = 0 := by
      rw [ENNReal.toReal_eq_zero_iff] at h0_real
      exact h0_real.resolve_right hdiff_lt.ne
    exact hdiff_pos.ne' h0
  obtain ⟨θ, hθ⟩ := hex
  have hbf1 : (1 : ℝ≥0∞) ≤ bayesFactorENNReal p Q x θ := by
    rw [bayesFactorENNReal_apply]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hm_pos.ne') (Or.inl hm_lt.ne)).mpr
      (by simpa using hθ)
  refine isPossibilityContour_of_exists_eq_one
    (fun ϑ ↦ truncBayesFactor_mem_Icc p Q x ϑ) ⟨θ, ?_⟩
  rw [truncBayesFactor_apply, min_eq_right hbf1, ENNReal.toReal_one]

/-- Tail calibration for `truncBayesFactor`: for all $\alpha \ge 0$,
$P_\theta^{\mathrm{r}}(\{x \mid \tilde\eta_Q(x, \theta) \le \alpha\}) \le \alpha$. -/
theorem measureReal_truncBayesFactor_le [MeasurableSpace Sample] [MeasurableSpace Param]
    (μ : Measure Sample) [SigmaFinite μ] (p : Param → Sample → ℝ≥0∞)
    (hp_meas : Measurable (Function.uncurry p)) (Q : Measure Param) [IsProbabilityMeasure Q]
    (θ : Param) (hp_le : ∀ ϑ : Param, ∫⁻ x, p ϑ x ∂μ ≤ 1) {α : ℝ} (hα : 0 ≤ α) :
    (μ.withDensity (p θ)).real {x : Sample | truncBayesFactor p Q x θ ≤ α} ≤ α := by
  let Pθ := μ.withDensity (p θ)
  have hPθ_fin : IsFiniteMeasure Pθ :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        exact (hp_le θ).trans_lt ENNReal.one_lt_top⟩
  rcases le_or_gt 1 α with h1α | hα1
  · have hP1 : Pθ.real {x : Sample | truncBayesFactor p Q x θ ≤ α} ≤ 1 := by
      rw [measureReal_def]
      calc (Pθ {x : Sample | truncBayesFactor p Q x θ ≤ α}).toReal
          ≤ (Pθ univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top Pθ _) (measure_mono (subset_univ _))
        _ ≤ 1 := by
            rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
            exact ENNReal.toReal_mono ENNReal.one_ne_top (hp_le θ)
    exact hP1.trans h1α
  · have hsub : {x : Sample | truncBayesFactor p Q x θ ≤ α} ⊆
        {x : Sample | bayesFactorENNReal p Q x θ ≤ ENNReal.ofReal α} := by
      intro x hx
      rw [mem_ofPred_eq, truncBayesFactor_apply] at hx
      have hlt_min : min (bayesFactorENNReal p Q x θ) 1 < 1 := by
        by_contra hge
        have h1le : 1 ≤ min (bayesFactorENNReal p Q x θ) 1 := not_lt.mp hge
        have hmin1 : (min (bayesFactorENNReal p Q x θ) 1).toReal = 1 := by
          rw [min_eq_right (le_min_iff.mp h1le).1, ENNReal.toReal_one]
        linarith
      have hbf_lt : bayesFactorENNReal p Q x θ < 1 := by
        simpa using hlt_min
      have hbf_top : bayesFactorENNReal p Q x θ ≠ ⊤ := (hbf_lt.trans ENNReal.one_lt_top).ne
      rw [min_eq_left hbf_lt.le] at hx
      rw [mem_ofPred_eq, ← ENNReal.ofReal_toReal hbf_top]
      exact ENNReal.ofReal_le_ofReal hx
    exact (measureReal_mono hsub).trans
      (measureReal_bayesFactorENNReal_le μ p hp_meas Q θ hp_le hα)

/-- **Variational Infimum Identity for Bayes Factors**: for any measurable likelihood $ϑ \mapsto
p_\vartheta(x)$ in `ℝ≥0∞`, taking the infimum over all probability measures $Q$ recovers the
relative likelihood ratio $p_\theta(x) / \sup_\vartheta p_\vartheta(x)$. -/
theorem iInf_bayesFactorENNReal_eq [MeasurableSpace Param] (p : Param → Sample → ℝ≥0∞)
    (x : Sample) (θ : Param) (hp_meas : Measurable (fun ϑ ↦ p ϑ x)) :
    (⨅ Q : ProbabilityMeasure Param, bayesFactorENNReal p Q.val x θ) =
      p θ x / ⨆ ϑ : Param, p ϑ x := by
  set L : ℝ≥0∞ := ⨅ Q : ProbabilityMeasure Param, bayesFactorENNReal p Q.val x θ
  set S : ℝ≥0∞ := ⨆ ϑ : Param, p ϑ x
  refine le_antisymm ?_ ?_
  · have hdirac : ∀ ϑ : Param, L ≤ p θ x / p ϑ x := fun ϑ ↦ by
      let δ : ProbabilityMeasure Param := ⟨Measure.dirac ϑ, inferInstance⟩
      have hle := iInf_le (fun Q : ProbabilityMeasure Param ↦ bayesFactorENNReal p Q.val x θ) δ
      simpa [L, bayesFactorENNReal_apply, δ, lintegral_dirac' _ hp_meas] using hle
    have hL_le_one : L ≤ 1 := (hdirac θ).trans ENNReal.div_self_le_one
    have hL_top : L ≠ ⊤ := (hL_le_one.trans_lt ENNReal.one_lt_top).ne
    rcases eq_or_ne (p θ x) 0 with hp0 | hp0
    · simpa [hp0] using hdirac θ
    rcases eq_or_ne (p θ x) ⊤ with hptop | hptop
    · have hStop : S = ⊤ := top_unique (hptop ▸ le_iSup (fun ϑ ↦ p ϑ x) θ)
      simpa [hptop, hStop] using hdirac θ
    rcases eq_or_ne S ⊤ with hStop | hStop
    · rw [hStop, ENNReal.div_top, nonpos_iff_eq_zero]
      by_contra hL0
      have hdiv_lt : p θ x / L < ⊤ := ENNReal.div_lt_top hptop hL0
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hdiv_lt.ne
      have hnS : (n : ℝ≥0∞) < ⨆ ϑ : Param, p ϑ x := by
        rw [← show S = ⨆ ϑ : Param, p ϑ x from rfl, hStop]
        exact ENNReal.natCast_lt_top n
      obtain ⟨ϑ, hϑ⟩ := lt_iSup_iff.mp hnS
      have hlt_div : p θ x / L < p ϑ x := hn.trans hϑ
      have hlt_mul : p θ x < p ϑ x * L :=
        (ENNReal.div_lt_iff (Or.inl hL0) (Or.inl hL_top)).mp hlt_div
      have hle_mul : p ϑ x * L ≤ p θ x := by
        calc p ϑ x * L ≤ p ϑ x * (p θ x / p ϑ x) := mul_le_mul' le_rfl (hdirac ϑ)
          _ ≤ p θ x := ENNReal.mul_div_le
      exact hlt_mul.not_ge hle_mul
    · have hS0 : S ≠ 0 := by
        have hpos : 0 < S := lt_of_lt_of_le (pos_iff_ne_zero.mpr hp0) (le_iSup (fun ϑ ↦ p ϑ x) θ)
        exact hpos.ne'
      refine (ENNReal.le_div_iff_mul_le (Or.inl hS0) (Or.inl hStop)).mpr ?_
      have hmul_eq : L * S = ⨆ ϑ : Param, L * p ϑ x := ENNReal.mul_iSup L _
      rw [hmul_eq]
      refine iSup_le fun ϑ ↦ ?_
      calc L * p ϑ x ≤ (p θ x / p ϑ x) * p ϑ x := mul_le_mul' (hdirac ϑ) le_rfl
        _ ≤ p θ x := by rw [mul_comm]; exact ENNReal.mul_div_le
  · refine le_iInf fun Q ↦ ?_
    rw [bayesFactorENNReal_apply]
    refine ENNReal.div_le_div_left ?_ _
    calc ∫⁻ ϑ, p ϑ x ∂Q.val
        ≤ ∫⁻ _, S ∂Q.val := lintegral_mono fun ϑ ↦ le_iSup (fun ϑ' ↦ p ϑ' x) ϑ
      _ = S := by rw [lintegral_const, Q.prop.measure_univ, mul_one]

end BayesFactors

/-! ### Benchmark positive, negative, and sharpness witnesses -/

section Witnesses

/-- Nontrivial positive witness for `IsPossibilityContour` on `Bool` (`π true = 1`,
`π false = 1/2`), together with verification of complement non-additivity
$1 \le \Pi(\{\mathrm{false}\}) + \Pi(\{\mathrm{false}\}^c)$. -/
theorem exists_isPossibilityContour :
    ∃ π : Bool → ℝ, π true ≠ π false ∧ IsPossibilityContour π ∧
      1 ≤ possibilityMeasure π {false} + possibilityMeasure π ({false} : Set Bool)ᶜ := by
  let π : Bool → ℝ := fun b ↦ if b then 1 else 1 / 2
  have hcont : IsPossibilityContour π :=
    isPossibilityContour_of_exists_eq_one (fun b ↦ by cases b <;> constructor <;> norm_num [π])
      ⟨true, by norm_num [π]⟩
  exact ⟨π, by norm_num [π], hcont, one_le_possibilityMeasure_add_compl hcont {false}⟩

/-- Nontrivial negative witness for `IsPossibilityContour`: a function into $[0, 1]$ with supremum
strictly below $1$ fails `IsPossibilityContour`. -/
theorem exists_not_isPossibilityContour :
    ∃ π : Bool → ℝ, (∀ b, 0 ≤ π b ∧ π b ≤ 1) ∧ ¬ IsPossibilityContour π := by
  refine ⟨fun _ ↦ 1 / 2, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun h ↦ ?_⟩
  have h1 := h.sSup_eq_one
  have hr : Set.range (fun _ : Bool ↦ (1 / 2 : ℝ)) = {1 / 2} := by ext y; simp
  rw [hr, csSup_singleton] at h1
  norm_num at h1

/-- Atom witness showing strict inequality in `MeasureTheory.Measure.measureReal_cdf_le_le`:
a Dirac mass on $\mathbb{R}$ attains $0 < 1/2$ at $\alpha = 1/2$. -/
theorem exists_measureReal_cdf_le_lt :
    ∃ (μ : Measure ℝ) (α : ℝ), IsProbabilityMeasure μ ∧ 0 ≤ α ∧
      μ.real {t : ℝ | cdf μ t ≤ α} < α := by
  refine ⟨Measure.dirac 0, 1 / 2, inferInstance, by norm_num, ?_⟩
  have hset : {t : ℝ | cdf (Measure.dirac (0 : ℝ)) t ≤ 1 / 2} = Iio 0 := by
    ext t
    have hcdf : cdf (Measure.dirac (0 : ℝ)) t = if 0 ≤ t then 1 else 0 := by
      rw [cdf_eq_real, measureReal_def]
      by_cases ht : (0 : ℝ) ≤ t <;> simp [Measure.dirac_apply' _ measurableSet_Iic, ht]
    rw [mem_ofPred_eq, mem_Iio, hcdf]
    split_ifs with ht
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
  rw [hset, measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
  simp

/-- Sharpness witness for `isPossibilityContour_scoreContour`: without MLE attainment of the score,
a fair coin score `scoreContour` can have supremum strictly less than $1$. -/
theorem exists_not_isPossibilityContour_scoreContour :
    ∃ (P : Bool → Measure Bool) (S : Bool → Bool → ℝ) (x : Bool),
      (∀ θ, IsProbabilityMeasure (P θ)) ∧ ¬ IsPossibilityContour (scoreContour P S x) := by
  let μ : Measure Bool := uniformOn univ
  let S : Bool → Bool → ℝ := fun y _ ↦ if y then 1 else 0
  refine ⟨fun _ ↦ μ, S, false, fun _ ↦ inferInstance, fun h ↦ ?_⟩
  have hval : ∀ θ : Bool, scoreContour (fun _ ↦ μ) S false θ = 1 / 2 := fun θ ↦ by
    have hset : {x' : Bool | S x' θ ≤ S false θ} = {false} := by
      ext b; cases b <;> norm_num [S]
    rw [scoreContour_apply, hset, measureReal_def, uniformOn_univ]
    simp
  have hr : Set.range (scoreContour (fun _ ↦ μ) S false) = {1 / 2} := by
    ext y; simp [hval]
  have hs := h.sSup_eq_one
  rw [hr, csSup_singleton] at hs
  norm_num at hs

end Witnesses

end ProbabilityTheory
