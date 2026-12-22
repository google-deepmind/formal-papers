module

public import PaperLib.Optimization.GameTheory.IteratedDominance
public import PaperLib.MeasureTheory.Integral.WeakSemicontinuity
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.Zorn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Mixed-Strategy Strict Dominance, Fubini Equivalence, and Maximal Mixed Dominators

This module develops expected-payoff calculus for Borel probability-measure mixed strategies
(`MeasureTheory.ProbabilityMeasure`), strict and weak mixed dominance relations relative to pure
opponent subsets and independent product mixed opponent profiles, constrained mixed best responses
and mixed Nash equilibria, and Zorn existence of undominated maximal mixed dominators:

- **Mixed expected payoffs and dominance relations**: `mixedPayoffAgainst`,
  `MixedStrictDominatesOpp`, `MixedWeaklyDominatesOpp`, `MixedStrictDominatesPure` (defined directly
  via pure-payoff evaluation to avoid measurability junk values), `MixedStrictDominatesProd`, Dirac
  bridges via `MeasureTheory.diracProba`, finite-game sum formulas, and Fubini product-measure
  equivalences (`mixedStrictDominatesProd_iff_mixedStrictDominatesOpp_of_integrable`,
  `mixedStrictDominatesProd_iff_mixedStrictDominatesOpp_of_finite`).
- **Constrained mixed equilibria and dominance exclusions**: `IsMixedBestResponseOn`,
  `IsMixedNashEquilibriumOn`, and exclusion of strictly dominated pure and mixed strategies from
  best responses and Nash equilibria.
- **Zorn maximal mixed dominators**: existence of undominated mixed strict dominators on compact
  metric strategy sets with upper-semicontinuous bounded-below payoff sections (via weak
  semicontinuity of expected integrals and Prokhorov compactness) and on finite discrete strategy
  spaces.
- **Concrete separation witness**: a $3 \times 2$ finite game (`mixedOnlyDomPayoff`) in which a pure
  strategy is strictly dominated by a mixed strategy yet not strictly dominated by any pure
  strategy.

## Main declarations

- `GameTheory.mixedPayoffAgainst`, `GameTheory.MixedStrictDominatesOpp`,
  `GameTheory.MixedWeaklyDominatesOpp`, `GameTheory.MixedStrictDominatesPure`,
  `GameTheory.MixedStrictDominatesProd`,
  `GameTheory.mixedStrictDominatesPure_iff_diracProba_of_stronglyMeasurable`,
  `GameTheory.mixedStrictDominatesPure_iff_diracProba`,
  `GameTheory.mixedStrictDominatesPure_diracProba_iff`,
  `GameTheory.mixedStrictDominatesProd_iff_mixedStrictDominatesOpp_of_integrable`,
  `GameTheory.mixedStrictDominatesProd_iff_mixedStrictDominatesOpp_of_finite`
- `GameTheory.IsMixedBestResponseOn`, `GameTheory.IsMixedNashEquilibriumOn`,
  `GameTheory.MixedStrictDominatesPure.not_isBestResponseOn`,
  `GameTheory.MixedStrictDominatesPure.ne_of_isNashEquilibriumOn`,
  `GameTheory.MixedStrictDominatesProd.not_isMixedBestResponseOn`,
  `GameTheory.MixedStrictDominatesProd.ne_of_isMixedNashEquilibriumOn`
- `GameTheory.integrable_of_upperSemicontinuousOn_of_mem_supportedOn`,
  `GameTheory.exists_maximal_mixedStrictDominatesOpp_of_isCompact_of_upperSemicontinuousOn`,
  `GameTheory.exists_maximal_mixedStrictDominatesPure_of_isCompact_of_upperSemicontinuousOn`,
  `GameTheory.exists_maximal_mixedStrictDominatesOpp_of_finite`,
  `GameTheory.exists_maximal_mixedStrictDominatesPure_of_finite`
- `GameTheory.mixedOnlyDomPayoff`, `GameTheory.mixedOnlyG`, `GameTheory.halfZeroOneMeasure`,
  `GameTheory.mixedStrictDominatesPure_halfZeroOne_two`,
  `GameTheory.not_strictDominatesRel_mixedOnly_two`,
  `GameTheory.exists_maximal_mixedStrictDominatesPure_mixedOnly_two`

## References

* Monica Patriche, *On the maximal reduction of games*, arXiv:1303.6991 (2013) (source licensed
  under CC BY 3.0).
-/

public section

namespace GameTheory

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### 1. Mixed expected payoffs, dominance relations, and Fubini equivalence -/

section MixedDominanceRelations

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ j, MeasurableSpace (X j)]

/-- Expected payoff of player $i$ playing $\mu \in \Delta(X_i)$ against pure profile $s_{-i}$. -/
noncomputable def mixedPayoffAgainst (u : ι → (∀ j, X j) → ℝ) (i : ι)
    (μ : ProbabilityMeasure (X i)) (s : ∀ j, X j) : ℝ :=
  ∫ x : X i, u i (Function.update s i x) ∂(μ : Measure (X i))

/-- Definitional equality for `mixedPayoffAgainst`. -/
theorem mixedPayoffAgainst_def (u : ι → (∀ j, X j) → ℝ) (i : ι)
    (μ : ProbabilityMeasure (X i)) (s : ∀ j, X j) :
    mixedPayoffAgainst u i μ s =
      ∫ x : X i, u i (Function.update s i x) ∂(μ : Measure (X i)) := by
  rfl

/-- Pointwise evaluation formula for `mixedPayoffAgainst`. -/
@[grind =]
theorem mixedPayoffAgainst_apply (u : ι → (∀ j, X j) → ℝ) (i : ι)
    (μ : ProbabilityMeasure (X i)) (s : ∀ j, X j) :
    mixedPayoffAgainst u i μ s =
      ∫ x : X i, u i (Function.update s i x) ∂(μ : Measure (X i)) := by
  rfl

/-- `mixedPayoffAgainst` depends only on opponent coordinates $s_j$ ($j \ne i$). -/
theorem mixedPayoffAgainst_congr_opp (u : ι → (∀ j, X j) → ℝ) (i : ι)
    (μ : ProbabilityMeasure (X i)) {s₁ s₂ : ∀ j, X j} (hs : ∀ j, j ≠ i → s₁ j = s₂ j) :
    mixedPayoffAgainst u i μ s₁ = mixedPayoffAgainst u i μ s₂ := by
  have hfun : (fun x : X i ↦ Function.update s₁ i x) = fun x ↦ Function.update s₂ i x := by
    ext x j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, hs j hji]
  simp only [mixedPayoffAgainst_apply, hfun]

/-- `mixedPayoffAgainst` at `diracProba x` equals the pure payoff when the unilateral section is
strongly measurable. -/
theorem mixedPayoffAgainst_diracProba' (u : ι → (∀ j, X j) → ℝ) (i : ι) (x : X i) (s : ∀ j, X j)
    (hf : StronglyMeasurable fun z : X i ↦ u i (Function.update s i z)) :
    mixedPayoffAgainst u i (diracProba x) s = u i (Function.update s i x) := by
  rw [mixedPayoffAgainst_apply]
  exact ProbabilityMeasure.integral_diracProba' (fun z ↦ u i (Function.update s i z)) x hf

/-- `mixedPayoffAgainst` at `diracProba x` equals the pure payoff when singletons are
measurable. -/
@[simp, grind =]
theorem mixedPayoffAgainst_diracProba (u : ι → (∀ j, X j) → ℝ) (i : ι)
    [MeasurableSingletonClass (X i)] (x : X i) (s : ∀ j, X j) :
    mixedPayoffAgainst u i (diracProba x) s = u i (Function.update s i x) := by
  rw [mixedPayoffAgainst_apply]
  exact ProbabilityMeasure.integral_diracProba (fun z ↦ u i (Function.update s i z)) x

/-- Finite-sum formula for `mixedPayoffAgainst` on a finite discrete strategy space. -/
theorem mixedPayoffAgainst_eq_sum_of_fintype (u : ι → (∀ j, X j) → ℝ) (i : ι)
    [Fintype (X i)] [DiscreteMeasurableSpace (X i)] (μ : ProbabilityMeasure (X i))
    (s : ∀ j, X j) :
    mixedPayoffAgainst u i μ s =
      ∑ x : X i, (μ : Measure (X i)).real {x} * u i (Function.update s i x) := by
  rw [mixedPayoffAgainst_apply]
  exact ProbabilityMeasure.integral_eq_sum_measureReal_of_fintype μ fun x ↦
    u i (Function.update s i x)

/-- Mixed strategy $\mu$ strictly dominates $\nu$ relative to pure opponent subsets
$(H_j)_{j \ne i}$. -/
def MixedStrictDominatesOpp (H : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → ℝ) (i : ι)
    (μ ν : ProbabilityMeasure (X i)) : Prop :=
  (∀ j, j ≠ i → (H j).Nonempty) ∧
    ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      mixedPayoffAgainst u i ν s < mixedPayoffAgainst u i μ s

/-- Definitional equality for `MixedStrictDominatesOpp`. -/
theorem mixedStrictDominatesOpp_def (H : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → ℝ) (i : ι)
    (μ ν : ProbabilityMeasure (X i)) :
    MixedStrictDominatesOpp H u i μ ν =
      ((∀ j, j ≠ i → (H j).Nonempty) ∧
        ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
          mixedPayoffAgainst u i ν s < mixedPayoffAgainst u i μ s) := by
  rfl

/-- Logical characterization of `MixedStrictDominatesOpp`. -/
@[simp, grind =]
theorem mixedStrictDominatesOpp_iff {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    {μ ν : ProbabilityMeasure (X i)} :
    MixedStrictDominatesOpp H u i μ ν ↔
      (∀ j, j ≠ i → (H j).Nonempty) ∧
        ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
          mixedPayoffAgainst u i ν s < mixedPayoffAgainst u i μ s :=
  Iff.rfl

/-- Opponent nonemptiness extracted from `MixedStrictDominatesOpp`. -/
theorem MixedStrictDominatesOpp.nonempty_opp {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {i : ι} {μ ν : ProbabilityMeasure (X i)} (h : MixedStrictDominatesOpp H u i μ ν) {j : ι}
    (hj : j ≠ i) : (H j).Nonempty :=
  (mixedStrictDominatesOpp_iff.mp h).1 j hj

/-- Strict expected payoff inequality extracted from `MixedStrictDominatesOpp`. -/
theorem MixedStrictDominatesOpp.lt_of_mem {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    {μ ν : ProbabilityMeasure (X i)} (h : MixedStrictDominatesOpp H u i μ ν) {s : ∀ j, X j}
    (hs : ∀ j, j ≠ i → s j ∈ H j) :
    mixedPayoffAgainst u i ν s < mixedPayoffAgainst u i μ s :=
  (mixedStrictDominatesOpp_iff.mp h).2 s hs

/-- Mixed strategy $\mu$ weakly dominates $\nu$ relative to pure opponent subsets
$(H_j)_{j \ne i}$. -/
def MixedWeaklyDominatesOpp (H : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → ℝ) (i : ι)
    (μ ν : ProbabilityMeasure (X i)) : Prop :=
  ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
    mixedPayoffAgainst u i ν s ≤ mixedPayoffAgainst u i μ s

/-- Definitional equality for `MixedWeaklyDominatesOpp`. -/
theorem mixedWeaklyDominatesOpp_def (H : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → ℝ) (i : ι)
    (μ ν : ProbabilityMeasure (X i)) :
    MixedWeaklyDominatesOpp H u i μ ν =
      (∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
        mixedPayoffAgainst u i ν s ≤ mixedPayoffAgainst u i μ s) := by
  rfl

/-- Logical characterization of `MixedWeaklyDominatesOpp`. -/
@[simp, grind =]
theorem mixedWeaklyDominatesOpp_iff {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    {μ ν : ProbabilityMeasure (X i)} :
    MixedWeaklyDominatesOpp H u i μ ν ↔
      ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
        mixedPayoffAgainst u i ν s ≤ mixedPayoffAgainst u i μ s :=
  Iff.rfl

/-- Weak expected payoff inequality extracted from `MixedWeaklyDominatesOpp`. -/
theorem MixedWeaklyDominatesOpp.le_of_mem {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {i : ι} {μ ν : ProbabilityMeasure (X i)} (h : MixedWeaklyDominatesOpp H u i μ ν)
    {s : ∀ j, X j} (hs : ∀ j, j ≠ i → s j ∈ H j) :
    mixedPayoffAgainst u i ν s ≤ mixedPayoffAgainst u i μ s :=
  mixedWeaklyDominatesOpp_iff.mp h s hs

omit [DecidableEq ι] [∀ j, MeasurableSpace (X j)] in
private lemma exists_opp_mem_profile {H : ∀ i, Set (X i)} {i : ι} (x₀ : X i)
    (hne : ∀ j, j ≠ i → (H j).Nonempty) : ∃ s : ∀ j, X j, ∀ j, j ≠ i → s j ∈ H j := by
  classical
  refine ⟨fun j ↦ if h : j = i then h ▸ x₀ else (hne j h).choose, fun j hj ↦ ?_⟩
  dsimp only
  split_ifs with h <;> [exact (hj h).elim; exact (hne j hj).choose_spec]

/-- `MixedStrictDominatesOpp` is irreflexive. -/
theorem MixedStrictDominatesOpp.irrefl {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    {μ : ProbabilityMeasure (X i)} : ¬ MixedStrictDominatesOpp H u i μ μ := fun h ↦
  let ⟨_, hs⟩ := exists_opp_mem_profile μ.nonempty.some fun _ hj ↦ h.nonempty_opp hj
  lt_irrefl _ (h.lt_of_mem hs)

/-- `MixedStrictDominatesOpp` is asymmetric. -/
theorem MixedStrictDominatesOpp.asymm {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    {μ ν : ProbabilityMeasure (X i)} (h : MixedStrictDominatesOpp H u i μ ν) :
    ¬ MixedStrictDominatesOpp H u i ν μ := fun h' ↦
  let ⟨_, hs⟩ := exists_opp_mem_profile μ.nonempty.some fun _ hj ↦ h.nonempty_opp hj
  lt_asymm (h.lt_of_mem hs) (h'.lt_of_mem hs)

/-- `MixedStrictDominatesOpp` is transitive. -/
theorem MixedStrictDominatesOpp.trans {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    {ρ μ ν : ProbabilityMeasure (X i)} (hρμ : MixedStrictDominatesOpp H u i ρ μ)
    (hμν : MixedStrictDominatesOpp H u i μ ν) : MixedStrictDominatesOpp H u i ρ ν :=
  mixedStrictDominatesOpp_iff.mpr ⟨fun _ hj ↦ hρμ.nonempty_opp hj,
    fun _ hs ↦ (hμν.lt_of_mem hs).trans (hρμ.lt_of_mem hs)⟩

/-- Strict mixed dominance implies weak mixed dominance. -/
theorem MixedStrictDominatesOpp.mixedWeaklyDominatesOpp {H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {μ ν : ProbabilityMeasure (X i)}
    (h : MixedStrictDominatesOpp H u i μ ν) : MixedWeaklyDominatesOpp H u i μ ν :=
  mixedWeaklyDominatesOpp_iff.mpr fun _ hs ↦ (h.lt_of_mem hs).le

/-- `MixedWeaklyDominatesOpp` is reflexive. -/
theorem MixedWeaklyDominatesOpp.refl {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    {μ : ProbabilityMeasure (X i)} : MixedWeaklyDominatesOpp H u i μ μ :=
  mixedWeaklyDominatesOpp_iff.mpr fun _ _ ↦ le_rfl

/-- `MixedWeaklyDominatesOpp` is transitive. -/
theorem MixedWeaklyDominatesOpp.trans {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    {ρ μ ν : ProbabilityMeasure (X i)} (hρμ : MixedWeaklyDominatesOpp H u i ρ μ)
    (hμν : MixedWeaklyDominatesOpp H u i μ ν) : MixedWeaklyDominatesOpp H u i ρ ν :=
  mixedWeaklyDominatesOpp_iff.mpr fun _ hs ↦ (hμν.le_of_mem hs).trans (hρμ.le_of_mem hs)

/-- Strict mixed dominance followed by weak mixed dominance yields strict dominance. -/
theorem MixedStrictDominatesOpp.trans_weakly {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {i : ι} {ρ μ ν : ProbabilityMeasure (X i)} (hρμ : MixedStrictDominatesOpp H u i ρ μ)
    (hμν : MixedWeaklyDominatesOpp H u i μ ν) : MixedStrictDominatesOpp H u i ρ ν :=
  mixedStrictDominatesOpp_iff.mpr ⟨fun _ hj ↦ hρμ.nonempty_opp hj,
    fun _ hs ↦ (hμν.le_of_mem hs).trans_lt (hρμ.lt_of_mem hs)⟩

/-- Weak mixed dominance followed by strict mixed dominance yields strict dominance. -/
theorem MixedWeaklyDominatesOpp.trans_strict {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {i : ι} {ρ μ ν : ProbabilityMeasure (X i)} (hρμ : MixedWeaklyDominatesOpp H u i ρ μ)
    (hμν : MixedStrictDominatesOpp H u i μ ν) : MixedStrictDominatesOpp H u i ρ ν :=
  mixedStrictDominatesOpp_iff.mpr ⟨fun _ hj ↦ hμν.nonempty_opp hj,
    fun _ hs ↦ (hμν.lt_of_mem hs).trans_le (hρμ.le_of_mem hs)⟩

/-- `MixedStrictDominatesOpp` is antitone in $H$ whenever $H'_{-i}$ is nonempty. -/
theorem MixedStrictDominatesOpp.mono {H H' : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    {μ ν : ProbabilityMeasure (X i)} (h : MixedStrictDominatesOpp H u i μ ν)
    (hsub : ∀ j, j ≠ i → H' j ⊆ H j) (hne : ∀ j, j ≠ i → (H' j).Nonempty) :
    MixedStrictDominatesOpp H' u i μ ν :=
  mixedStrictDominatesOpp_iff.mpr ⟨hne,
    fun _ hs ↦ h.lt_of_mem fun j hj ↦ hsub j hj (hs j hj)⟩

/-- `MixedWeaklyDominatesOpp` is antitone in $H$. -/
theorem MixedWeaklyDominatesOpp.mono {H H' : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    {μ ν : ProbabilityMeasure (X i)} (h : MixedWeaklyDominatesOpp H u i μ ν)
    (hsub : ∀ j, j ≠ i → H' j ⊆ H j) : MixedWeaklyDominatesOpp H' u i μ ν :=
  mixedWeaklyDominatesOpp_iff.mpr fun _ hs ↦ h.le_of_mem fun j hj ↦ hsub j hj (hs j hj)

/-- Mixed strategy $\mu$ strictly dominates pure strategy $x \in X_i$ relative to
$(H_j)_{j \ne i}$, defined directly via pure-payoff evaluation $u_i(x, s_{-i}) < V_i(\mu, s)$. -/
def MixedStrictDominatesPure (H : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → ℝ)
    (i : ι) (μ : ProbabilityMeasure (X i)) (x : X i) : Prop :=
  (∀ j, j ≠ i → (H j).Nonempty) ∧
    ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      u i (Function.update s i x) < mixedPayoffAgainst u i μ s

/-- Definitional equality for `MixedStrictDominatesPure`. -/
theorem mixedStrictDominatesPure_def (H : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → ℝ) (i : ι)
    (μ : ProbabilityMeasure (X i)) (x : X i) :
    MixedStrictDominatesPure H u i μ x =
      ((∀ j, j ≠ i → (H j).Nonempty) ∧
        ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
          u i (Function.update s i x) < mixedPayoffAgainst u i μ s) := by
  rfl

/-- Logical characterization of `MixedStrictDominatesPure`. -/
@[simp, grind =]
theorem mixedStrictDominatesPure_iff {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    {μ : ProbabilityMeasure (X i)} {x : X i} :
    MixedStrictDominatesPure H u i μ x ↔
      (∀ j, j ≠ i → (H j).Nonempty) ∧
        ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
          u i (Function.update s i x) < mixedPayoffAgainst u i μ s :=
  Iff.rfl

/-- Opponent nonemptiness extracted from `MixedStrictDominatesPure`. -/
theorem MixedStrictDominatesPure.nonempty_opp {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {i : ι} {μ : ProbabilityMeasure (X i)} {x : X i} (h : MixedStrictDominatesPure H u i μ x)
    {j : ι} (hj : j ≠ i) : (H j).Nonempty :=
  (mixedStrictDominatesPure_iff.mp h).1 j hj

/-- Strict inequality extracted from `MixedStrictDominatesPure`. -/
theorem MixedStrictDominatesPure.lt_of_mem {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    {μ : ProbabilityMeasure (X i)} {x : X i} (h : MixedStrictDominatesPure H u i μ x)
    {s : ∀ j, X j} (hs : ∀ j, j ≠ i → s j ∈ H j) :
    u i (Function.update s i x) < mixedPayoffAgainst u i μ s :=
  (mixedStrictDominatesPure_iff.mp h).2 s hs

/-- `MixedStrictDominatesPure` is antitone in $H$ whenever $H'_{-i}$ is nonempty. -/
theorem MixedStrictDominatesPure.mono {H H' : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    {μ : ProbabilityMeasure (X i)} {x : X i} (h : MixedStrictDominatesPure H u i μ x)
    (hsub : ∀ j, j ≠ i → H' j ⊆ H j) (hne : ∀ j, j ≠ i → (H' j).Nonempty) :
    MixedStrictDominatesPure H' u i μ x :=
  mixedStrictDominatesPure_iff.mpr ⟨hne,
    fun _ hs ↦ h.lt_of_mem fun j hj ↦ hsub j hj (hs j hj)⟩

/-- Weak mixed dominance followed by mixed strict dominance of a pure action yields mixed strict
dominance of that pure action. -/
theorem MixedWeaklyDominatesOpp.trans_strictPure {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {i : ι} {ρ μ : ProbabilityMeasure (X i)} {x : X i}
    (hρμ : MixedWeaklyDominatesOpp H u i ρ μ) (hμx : MixedStrictDominatesPure H u i μ x) :
    MixedStrictDominatesPure H u i ρ x :=
  mixedStrictDominatesPure_iff.mpr ⟨fun _ hj ↦ hμx.nonempty_opp hj,
    fun _ hs ↦ (hμx.lt_of_mem hs).trans_le (hρμ.le_of_mem hs)⟩

/-- Strict mixed dominance followed by mixed strict dominance of a pure action yields mixed strict
dominance of that pure action. -/
theorem MixedStrictDominatesOpp.trans_pure {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {i : ι} {ρ μ : ProbabilityMeasure (X i)} {x : X i}
    (hρμ : MixedStrictDominatesOpp H u i ρ μ) (hμx : MixedStrictDominatesPure H u i μ x) :
    MixedStrictDominatesPure H u i ρ x :=
  hρμ.mixedWeaklyDominatesOpp.trans_strictPure hμx

/-- Mixed strict dominance of a pure action $y$ followed by pure weak dominance $y \succeq_H^i x$
yields mixed strict dominance of $x$. -/
theorem MixedStrictDominatesPure.trans_weaklyPure {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {i : ι} {μ : ProbabilityMeasure (X i)} {y x : X i}
    (hμy : MixedStrictDominatesPure H u i μ y) (hyx : WeaklyDominatesRel H u i y x) :
    MixedStrictDominatesPure H u i μ x :=
  mixedStrictDominatesPure_iff.mpr ⟨fun _ hj ↦ hμy.nonempty_opp hj,
    fun _ hs ↦ (hyx.le_of_mem hs).trans_lt (hμy.lt_of_mem hs)⟩

/-- Bridge between `MixedStrictDominatesPure` and `MixedStrictDominatesOpp` at `diracProba x` under
section strong measurability (without requiring measurable singletons). -/
theorem mixedStrictDominatesPure_iff_diracProba_of_stronglyMeasurable {H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {μ : ProbabilityMeasure (X i)} {x : X i}
    (hf : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      StronglyMeasurable fun z : X i ↦ u i (Function.update s i z)) :
    MixedStrictDominatesPure H u i μ x ↔ MixedStrictDominatesOpp H u i μ (diracProba x) := by
  simp only [mixedStrictDominatesPure_iff, mixedStrictDominatesOpp_iff]
  refine ⟨fun ⟨hne, hlt⟩ ↦ ⟨hne, fun s hs ↦ ?_⟩, fun ⟨hne, hlt⟩ ↦ ⟨hne, fun s hs ↦ ?_⟩⟩
  · rw [mixedPayoffAgainst_diracProba' u i x s (hf s hs)]
    exact hlt s hs
  · have h := hlt s hs
    rwa [mixedPayoffAgainst_diracProba' u i x s (hf s hs)] at h

/-- Bridge between `MixedStrictDominatesPure` and `MixedStrictDominatesOpp` at `diracProba x` when
singletons are measurable. -/
theorem mixedStrictDominatesPure_iff_diracProba {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {i : ι} [MeasurableSingletonClass (X i)] {μ : ProbabilityMeasure (X i)} {x : X i} :
    MixedStrictDominatesPure H u i μ x ↔ MixedStrictDominatesOpp H u i μ (diracProba x) := by
  simp only [mixedStrictDominatesPure_iff, mixedStrictDominatesOpp_iff,
    mixedPayoffAgainst_diracProba]

/-- Pure strict dominance holds if and only if `diracProba y` strictly dominates $x$ when
singletons are measurable. -/
theorem mixedStrictDominatesPure_diracProba_iff {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {i : ι} [MeasurableSingletonClass (X i)] {y x : X i} :
    MixedStrictDominatesPure H u i (diracProba y) x ↔ StrictDominatesRel H u i y x := by
  simp only [mixedStrictDominatesPure_iff, mixedPayoffAgainst_diracProba, strictDominatesRel_iff]

/-- Pure strict dominance implies mixed strict dominance by `diracProba y`. -/
theorem StrictDominatesRel.mixedStrictDominatesPure {H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} [MeasurableSingletonClass (X i)] {y x : X i}
    (h : StrictDominatesRel H u i y x) :
    MixedStrictDominatesPure H u i (diracProba y) x :=
  mixedStrictDominatesPure_diracProba_iff.mpr h

/-- Mixed strategy $\mu$ strictly dominates $\nu$ against independent mixed opponent profiles
$\sigma_{-i}$ supported on $(H_j)_{j \ne i}$. -/
def MixedStrictDominatesProd [Fintype ι] (H : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → ℝ)
    (i : ι) (μ ν : ProbabilityMeasure (X i)) : Prop :=
  (∀ j, j ≠ i → (H j).Nonempty) ∧
    ∀ σ : ∀ j, ProbabilityMeasure (X j),
      (∀ j, j ≠ i → σ j ∈ ProbabilityMeasure.SupportedOn (H j)) →
        ∫ s, u i s ∂(Measure.pi fun j ↦
          ((Function.update σ i ν j : ProbabilityMeasure (X j)) : Measure (X j))) <
        ∫ s, u i s ∂(Measure.pi fun j ↦
          ((Function.update σ i μ j : ProbabilityMeasure (X j)) : Measure (X j)))

/-- Definitional equality for `MixedStrictDominatesProd`. -/
theorem mixedStrictDominatesProd_def [Fintype ι] (H : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → ℝ)
    (i : ι) (μ ν : ProbabilityMeasure (X i)) :
    MixedStrictDominatesProd H u i μ ν =
      ((∀ j, j ≠ i → (H j).Nonempty) ∧
        ∀ σ : ∀ j, ProbabilityMeasure (X j),
          (∀ j, j ≠ i → σ j ∈ ProbabilityMeasure.SupportedOn (H j)) →
            ∫ s, u i s ∂(Measure.pi fun j ↦
              ((Function.update σ i ν j : ProbabilityMeasure (X j)) : Measure (X j))) <
            ∫ s, u i s ∂(Measure.pi fun j ↦
              ((Function.update σ i μ j : ProbabilityMeasure (X j)) : Measure (X j)))) := by
  rfl

/-- Logical characterization of `MixedStrictDominatesProd`. -/
@[simp, grind =]
theorem mixedStrictDominatesProd_iff [Fintype ι] {H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {μ ν : ProbabilityMeasure (X i)} :
    MixedStrictDominatesProd H u i μ ν ↔
      (∀ j, j ≠ i → (H j).Nonempty) ∧
        ∀ σ : ∀ j, ProbabilityMeasure (X j),
          (∀ j, j ≠ i → σ j ∈ ProbabilityMeasure.SupportedOn (H j)) →
            ∫ s, u i s ∂(Measure.pi fun j ↦
              ((Function.update σ i ν j : ProbabilityMeasure (X j)) : Measure (X j))) <
            ∫ s, u i s ∂(Measure.pi fun j ↦
              ((Function.update σ i μ j : ProbabilityMeasure (X j)) : Measure (X j))) :=
  Iff.rfl

/-- Opponent nonemptiness extracted from `MixedStrictDominatesProd`. -/
theorem MixedStrictDominatesProd.nonempty_opp [Fintype ι] {H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {μ ν : ProbabilityMeasure (X i)}
    (h : MixedStrictDominatesProd H u i μ ν) {j : ι} (hj : j ≠ i) : (H j).Nonempty :=
  (mixedStrictDominatesProd_iff.mp h).1 j hj

/-- Product-measure strict payoff inequality extracted from `MixedStrictDominatesProd`. -/
theorem MixedStrictDominatesProd.lt_of_mem [Fintype ι] {H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {μ ν : ProbabilityMeasure (X i)}
    (h : MixedStrictDominatesProd H u i μ ν) {σ : ∀ j, ProbabilityMeasure (X j)}
    (hσ : ∀ j, j ≠ i → σ j ∈ ProbabilityMeasure.SupportedOn (H j)) :
    ∫ s, u i s ∂(Measure.pi fun j ↦
      ((Function.update σ i ν j : ProbabilityMeasure (X j)) : Measure (X j))) <
    ∫ s, u i s ∂(Measure.pi fun j ↦
      ((Function.update σ i μ j : ProbabilityMeasure (X j)) : Measure (X j))) :=
  (mixedStrictDominatesProd_iff.mp h).2 σ hσ

omit [DecidableEq ι] in
private lemma exists_opp_prob_mem {H : ∀ i, Set (X i)} {i : ι}
    [∀ j, MeasurableSingletonClass (X j)] (x₀ : X i) (hne : ∀ j, j ≠ i → (H j).Nonempty) :
    ∃ σ : ∀ j, ProbabilityMeasure (X j),
      ∀ j, j ≠ i → σ j ∈ ProbabilityMeasure.SupportedOn (H j) :=
  let ⟨s, hs⟩ := exists_opp_mem_profile x₀ hne
  ⟨fun j ↦ diracProba (s j), fun j hj ↦
    ProbabilityMeasure.diracProba_mem_supportedOn_iff'.mpr (hs j hj)⟩

/-- `MixedStrictDominatesProd` is irreflexive when singletons are measurable. -/
theorem MixedStrictDominatesProd.irrefl [Fintype ι] [∀ j, MeasurableSingletonClass (X j)]
    {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι} {μ : ProbabilityMeasure (X i)} :
    ¬ MixedStrictDominatesProd H u i μ μ := fun h ↦
  let ⟨_, hσ⟩ := exists_opp_prob_mem μ.nonempty.some fun _ hj ↦ h.nonempty_opp hj
  lt_irrefl _ (h.lt_of_mem hσ)

/-- `MixedStrictDominatesProd` is asymmetric when singletons are measurable. -/
theorem MixedStrictDominatesProd.asymm [Fintype ι] [∀ j, MeasurableSingletonClass (X j)]
    {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι} {μ ν : ProbabilityMeasure (X i)}
    (h : MixedStrictDominatesProd H u i μ ν) : ¬ MixedStrictDominatesProd H u i ν μ := fun h' ↦
  let ⟨_, hσ⟩ := exists_opp_prob_mem μ.nonempty.some fun _ hj ↦ h.nonempty_opp hj
  lt_asymm (h.lt_of_mem hσ) (h'.lt_of_mem hσ)

/-- `MixedStrictDominatesProd` is transitive. -/
theorem MixedStrictDominatesProd.trans [Fintype ι] {H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {ρ μ ν : ProbabilityMeasure (X i)}
    (hρμ : MixedStrictDominatesProd H u i ρ μ) (hμν : MixedStrictDominatesProd H u i μ ν) :
    MixedStrictDominatesProd H u i ρ ν :=
  mixedStrictDominatesProd_iff.mpr ⟨fun _ hj ↦ hρμ.nonempty_opp hj,
    fun _ hσ ↦ (hμν.lt_of_mem hσ).trans (hρμ.lt_of_mem hσ)⟩

/-- `MixedStrictDominatesProd` is antitone in $H$ whenever $H'_{-i}$ is nonempty. -/
theorem MixedStrictDominatesProd.mono [Fintype ι] {H H' : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {μ ν : ProbabilityMeasure (X i)}
    (h : MixedStrictDominatesProd H u i μ ν) (hsub : ∀ j, j ≠ i → H' j ⊆ H j)
    (hne : ∀ j, j ≠ i → (H' j).Nonempty) : MixedStrictDominatesProd H' u i μ ν :=
  mixedStrictDominatesProd_iff.mpr ⟨hne, fun _ hσ ↦
    h.lt_of_mem fun j hj ↦ ProbabilityMeasure.supportedOn_mono (hsub j hj) (hσ j hj)⟩

private lemma measurable_update_coord (i : ι) (s : ∀ j, X j) :
    Measurable (Function.update s i) :=
  measurable_pi_iff.mpr fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; exact measurable_id'
    · simp only [Function.update_of_ne hji]; exact measurable_const

private lemma measure_pi_update_diracProba [Fintype ι] (i : ι) (s : ∀ j, X j)
    (μ : ProbabilityMeasure (X i)) :
    Measure.pi (fun j ↦
      ((Function.update (fun k ↦ diracProba (s k)) i μ j : ProbabilityMeasure (X j)) :
        Measure (X j))) =
      (μ : Measure (X i)).map (Function.update s i) := by
  refine Measure.pi_eq fun A hA ↦ ?_
  rw [Measure.map_apply (measurable_update_coord i s) (MeasurableSet.univ_pi hA)]
  by_cases hs : ∀ j, j ≠ i → s j ∈ A j
  · have hpre : Function.update s i ⁻¹' Set.univ.pi A = A i := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      refine ⟨fun hx ↦ by simpa only [Function.update_self] using hx i, fun hxi j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simpa using hxi
      · simp [Function.update_of_ne hji, hs j hji]
    rw [hpre, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
    have hprod : ∏ j ∈ Finset.univ.erase i,
        ((Function.update (fun k ↦ diracProba (s k)) i μ j : ProbabilityMeasure (X j)) :
          Measure (X j)) (A j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        rw [Function.update_of_ne hji, ProbabilityMeasure.toMeasure_diracProba,
          Measure.dirac_apply' _ (hA j), Set.indicator_of_mem (hs j hji), Pi.one_apply]
    simp only [Function.update_self] at *
    rw [hprod, one_mul]
  · push Not at hs
    obtain ⟨j₀, hj₀, hnj₀⟩ := hs
    have hpre : Function.update s i ⁻¹' Set.univ.pi A = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hnj₀ (by simpa only [Function.update_of_ne hj₀] using hx j₀ (Set.mem_univ j₀))
    rw [hpre, measure_empty, eq_comm]
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [Function.update_of_ne hj₀, ProbabilityMeasure.toMeasure_diracProba,
      Measure.dirac_apply' _ (hA j₀), Set.indicator_of_notMem hnj₀]

/-- Product-measure strict dominance implies pure-opponent mixed strict dominance when singletons
are measurable and $u_i$ is strongly measurable. -/
theorem MixedStrictDominatesProd.mixedStrictDominatesOpp [Fintype ι]
    [∀ j, MeasurableSingletonClass (X j)] {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    {μ ν : ProbabilityMeasure (X i)} (hu : StronglyMeasurable (u i))
    (h : MixedStrictDominatesProd H u i μ ν) : MixedStrictDominatesOpp H u i μ ν := by
  refine mixedStrictDominatesOpp_iff.mpr ⟨fun _ hj ↦ h.nonempty_opp hj, fun s hs ↦ ?_⟩
  have hlt := h.lt_of_mem (σ := fun j ↦ diracProba (s j)) fun j hj ↦
    ProbabilityMeasure.diracProba_mem_supportedOn_iff'.mpr (hs j hj)
  rw [measure_pi_update_diracProba i s ν, measure_pi_update_diracProba i s μ,
    integral_map_of_stronglyMeasurable (measurable_update_coord i s) hu,
    integral_map_of_stronglyMeasurable (measurable_update_coord i s) hu] at hlt
  simpa only [mixedPayoffAgainst_apply] using hlt

/-- Product-measure strict dominance implies pure-opponent mixed strict dominance when opponent
strategy sets $H_j$ ($j \ne i$) are measurable and $u_i$ is strongly measurable (without requiring
measurable singletons). -/
theorem MixedStrictDominatesProd.mixedStrictDominatesOpp_of_measurable [Fintype ι]
    {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι} {μ ν : ProbabilityMeasure (X i)}
    (hu : StronglyMeasurable (u i)) (hH : ∀ j, j ≠ i → MeasurableSet (H j))
    (h : MixedStrictDominatesProd H u i μ ν) : MixedStrictDominatesOpp H u i μ ν := by
  refine mixedStrictDominatesOpp_iff.mpr ⟨fun _ hj ↦ h.nonempty_opp hj, fun s hs ↦ ?_⟩
  have hlt := h.lt_of_mem (σ := fun j ↦ diracProba (s j)) fun j hj ↦
    (ProbabilityMeasure.diracProba_mem_supportedOn_iff (hH j hj)).mpr (hs j hj)
  rw [measure_pi_update_diracProba i s ν, measure_pi_update_diracProba i s μ,
    integral_map_of_stronglyMeasurable (measurable_update_coord i s) hu,
    integral_map_of_stronglyMeasurable (measurable_update_coord i s) hu] at hlt
  simpa only [mixedPayoffAgainst_apply] using hlt

private noncomputable def piSplitAtEquiv (i : ι) :
    (∀ j, X j) ≃ᵐ X i × (∀ j : {j // j ≠ i}, X j.val) where
  toFun s := (s i, fun j ↦ s j.val)
  invFun p j := if h : j = i then h ▸ p.1 else p.2 ⟨j, h⟩
  left_inv s := funext fun j ↦ by
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv p := Prod.ext (by simp) (funext fun j ↦ by simp [j.property])
  measurable_toFun := Measurable.prodMk (measurable_pi_apply i)
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val)
  measurable_invFun := measurable_pi_iff.mpr fun j ↦ by
    by_cases hji : j = i
    · subst hji
      change Measurable fun p : X j × (∀ k : {k // k ≠ j}, X k.val) ↦
        if h : j = j then h ▸ p.1 else p.2 ⟨j, h⟩
      simp only [↓reduceDIte]
      exact measurable_fst
    · change Measurable fun p : X i × (∀ k : {k // k ≠ i}, X k.val) ↦
        if h : j = i then h ▸ p.1 else p.2 ⟨j, h⟩
      have hm : Measurable (fun p : X i × (∀ k : {k // k ≠ i}, X k.val) ↦ p.2 ⟨j, hji⟩) :=
        (measurable_pi_apply (⟨j, hji⟩ : {k // k ≠ i})).comp measurable_snd
      convert hm using 1
      ext p
      split_ifs
      rfl

private lemma piSplitAtEquiv_symm_apply (i : ι) (p : X i × (∀ j : {j // j ≠ i}, X j.val)) (j : ι) :
    (piSplitAtEquiv (X := X) i).symm p j = if h : j = i then h ▸ p.1 else p.2 ⟨j, h⟩ :=
  rfl

private lemma measurePreserving_piSplitAtEquiv [Fintype ι] (i : ι) (τ : ∀ j, Measure (X j))
    [∀ j, IsProbabilityMeasure (τ j)] :
    MeasurePreserving (piSplitAtEquiv (X := X) i)
      (Measure.pi τ) ((τ i).prod (Measure.pi fun j : {j // j ≠ i} ↦ τ j.val)) := by
  let e := (piSplitAtEquiv (X := X) i).symm
  refine MeasurePreserving.symm e ⟨e.measurable, (Measure.pi_eq fun A _ ↦ ?_).symm⟩
  have hpre : e ⁻¹' Set.univ.pi A = (A i) ×ˢ Set.univ.pi (fun j : {j // j ≠ i} ↦ A j.val) := by
    ext ⟨x, s_opp⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, e,
      piSplitAtEquiv_symm_apply]
    refine ⟨fun h ↦ ⟨by simpa using h i, fun j ↦ by simpa [j.property] using h j.val⟩, fun ⟨hx,
        ho⟩ j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simpa only [↓reduceDIte] using hx
    · split_ifs; exact ho ⟨j, hji⟩
  rw [MeasurableEquiv.map_apply, hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod : ∏ j : {j // j ≠ i}, τ j.val (A j.val) = ∏ j ∈ Finset.univ.erase i, τ j (A j) :=
    Finset.prod_bij (fun j _ ↦ j.val)
        (fun j _ ↦ Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩)
      (fun _ _ _ _ hab ↦ Subtype.ext hab)
      (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hprod, mul_comm, Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]

private lemma piSplitAtEquiv_symm_eq_update {i : ι} (x : X i)
    (s_opp : ∀ j : {j // j ≠ i}, X j.val) (x₀ : X i) :
    (piSplitAtEquiv (X := X) i).symm (x, s_opp) =
      Function.update ((piSplitAtEquiv (X := X) i).symm (x₀, s_opp)) i x := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [piSplitAtEquiv_symm_apply]
  · simp [piSplitAtEquiv_symm_apply, hji, Function.update_of_ne]

/-- Pure-opponent mixed strict dominance implies product-measure strict dominance whenever the
payoff is integrable under the relevant product measures. -/
theorem MixedStrictDominatesOpp.mixedStrictDominatesProd [Fintype ι] {H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {μ ν : ProbabilityMeasure (X i)}
    (h : MixedStrictDominatesOpp H u i μ ν)
    (hint : ∀ σ : ∀ j, ProbabilityMeasure (X j),
      (∀ j, j ≠ i → σ j ∈ ProbabilityMeasure.SupportedOn (H j)) →
        Integrable (u i) (Measure.pi fun j ↦
          ((Function.update σ i ν j : ProbabilityMeasure (X j)) : Measure (X j))) ∧
        Integrable (u i) (Measure.pi fun j ↦
          ((Function.update σ i μ j : ProbabilityMeasure (X j)) : Measure (X j)))) :
    MixedStrictDominatesProd H u i μ ν := by
  refine mixedStrictDominatesProd_iff.mpr ⟨fun _ hj ↦ h.nonempty_opp hj, fun σ hσ ↦ ?_⟩
  obtain ⟨hintν, hintμ⟩ := hint σ hσ
  let ρ : Measure (∀ j : {j // j ≠ i}, X j.val) :=
    Measure.pi fun j : {j // j ≠ i} ↦ (σ j.val : Measure (X j.val))
  let e := piSplitAtEquiv (X := X) i
  have hmp : ∀ ξ : ProbabilityMeasure (X i), MeasurePreserving e
      (Measure.pi fun j ↦ ((Function.update σ i ξ j : ProbabilityMeasure (X j)) : Measure (X j)))
      ((ξ : Measure (X i)).prod ρ) := fun ξ ↦ by
    have hρ : (Measure.pi fun j : {j // j ≠ i} ↦ ((Function.update σ i ξ j.val :
        ProbabilityMeasure (X j.val)) : Measure (X j.val))) = ρ := by
      congr 1; ext1 j; simp [Function.update_of_ne j.property]
    simpa only [Function.update_self, hρ] using measurePreserving_piSplitAtEquiv i fun j ↦
      ((Function.update σ i ξ j : ProbabilityMeasure (X j)) : Measure (X j))
  have hint_prodν : Integrable (fun p ↦ u i (e.symm p)) ((ν : Measure (X i)).prod ρ) :=
    ((hmp ν).symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hintν
  have hint_prodμ : Integrable (fun p ↦ u i (e.symm p)) ((μ : Measure (X i)).prod ρ) :=
    ((hmp μ).symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hintμ
  let x₀ : X i := μ.nonempty.some
  have heq : ∀ (ξ : ProbabilityMeasure (X i))
      (hint_p : Integrable (fun p ↦ u i (e.symm p)) ((ξ : Measure (X i)).prod ρ)),
      ∫ s, u i s ∂(Measure.pi fun j ↦ ((Function.update σ i ξ j : ProbabilityMeasure (X j)) :
        Measure (X j))) = ∫ s_opp, mixedPayoffAgainst u i ξ (e.symm (x₀, s_opp)) ∂ρ :=
    fun ξ hint_p ↦ by
      rw [← (hmp ξ).symm.integral_comp e.symm.measurableEmbedding (fun s ↦ u i s),
        integral_prod_symm (fun p ↦ u i (e.symm p)) hint_p]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s_opp ↦ by
        dsimp only; rw [mixedPayoffAgainst_apply]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
          congrArg (u i) (piSplitAtEquiv_symm_eq_update x s_opp x₀)))
  rw [heq ν hint_prodν, heq μ hint_prodμ]
  have hae_H : ∀ᵐ s_opp ∂ρ, ∀ j : {j // j ≠ i}, s_opp j ∈ H j.val := by
    rw [ae_iff]
    have hsub : {s_opp : ∀ j : {j // j ≠ i}, X j.val | ¬ ∀ j, s_opp j ∈ H j.val} =
        ⋃ j : {j // j ≠ i}, Function.eval j ⁻¹' (H j.val)ᶜ := by ext; simp
    rw [hsub]
    exact measure_iUnion_null fun j ↦
      Measure.pi_eval_preimage_null _ (ProbabilityMeasure.mem_supportedOn_iff.mp
          (hσ j.val j.property))
  have hint_f : ∀ (ξ : ProbabilityMeasure (X i))
      (hint_p : Integrable (fun p ↦ u i (e.symm p)) ((ξ : Measure (X i)).prod ρ)),
      Integrable (fun s_opp ↦ mixedPayoffAgainst u i ξ (e.symm (x₀, s_opp))) ρ := fun ξ hint_p ↦
    hint_p.integral_prod_right.congr (Filter.Eventually.of_forall fun s_opp ↦ by
      dsimp only; rw [mixedPayoffAgainst_apply]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
        congrArg (u i) (piSplitAtEquiv_symm_eq_update x s_opp x₀)))
  have h1 := hint_f μ hint_prodμ
  have h2 := hint_f ν hint_prodν
  let F := fun s_opp ↦ mixedPayoffAgainst u i μ (e.symm (x₀, s_opp)) -
    mixedPayoffAgainst u i ν (e.symm (x₀, s_opp))
  have hF_pos : ∀ᵐ s_opp ∂ρ, 0 < F s_opp := by
    filter_upwards [hae_H] with s_opp hs_opp
    exact sub_pos.mpr (h.lt_of_mem fun j hj ↦ by
      simpa [e, piSplitAtEquiv_symm_apply, hj] using hs_opp ⟨j, hj⟩)
  have hF_int_pos : 0 < ∫ s_opp, F s_opp ∂ρ := by
    rw [integral_pos_iff_support_of_nonneg_ae (hF_pos.mono fun _ h ↦ h.le) (h1.sub h2)]
    have hsupp : (Function.support F)ᶜ ⊆ {s_opp | ¬ 0 < F s_opp} := fun s_opp hs hpos ↦
      hs (ne_of_gt hpos)
    have hnull : ρ (Function.support F)ᶜ = 0 := measure_mono_null hsupp (ae_iff.mp hF_pos)
    refine pos_iff_ne_zero.mpr fun hzero ↦ ?_
    have hle : ρ Set.univ ≤ ρ (Function.support F) + ρ (Function.support F)ᶜ := by
      rw [← Set.union_compl_self (Function.support F)]
      exact measure_union_le _ _
    rw [hzero, hnull, zero_add, measure_univ] at hle
    exact absurd hle (by norm_num)
  rw [integral_sub h1 h2] at hF_int_pos
  linarith

/-- Equivalence between product-measure strict dominance and pure-opponent mixed strict dominance
when $u_i$ is strongly measurable and integrable under the relevant product measures. -/
theorem mixedStrictDominatesProd_iff_mixedStrictDominatesOpp_of_integrable [Fintype ι]
    [∀ j, MeasurableSingletonClass (X j)] {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    {μ ν : ProbabilityMeasure (X i)} (hu : StronglyMeasurable (u i))
    (hint : ∀ σ : ∀ j, ProbabilityMeasure (X j),
      (∀ j, j ≠ i → σ j ∈ ProbabilityMeasure.SupportedOn (H j)) →
        Integrable (u i) (Measure.pi fun j ↦
          ((Function.update σ i ν j : ProbabilityMeasure (X j)) : Measure (X j))) ∧
        Integrable (u i) (Measure.pi fun j ↦
          ((Function.update σ i μ j : ProbabilityMeasure (X j)) : Measure (X j)))) :
    MixedStrictDominatesProd H u i μ ν ↔ MixedStrictDominatesOpp H u i μ ν :=
  ⟨fun h ↦ h.mixedStrictDominatesOpp hu, fun h ↦ h.mixedStrictDominatesProd hint⟩

/-- Unconditional equivalence between `MixedStrictDominatesProd` and `MixedStrictDominatesOpp`
on finite discrete games. -/
theorem mixedStrictDominatesProd_iff_mixedStrictDominatesOpp_of_finite [Fintype ι]
    [∀ j, Finite (X j)] [∀ j, DiscreteMeasurableSpace (X j)] {H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {μ ν : ProbabilityMeasure (X i)} :
    MixedStrictDominatesProd H u i μ ν ↔ MixedStrictDominatesOpp H u i μ ν :=
  mixedStrictDominatesProd_iff_mixedStrictDominatesOpp_of_integrable
    Measurable.of_discrete.stronglyMeasurable fun _ _ ↦ ⟨Integrable.of_finite, Integrable.of_finite⟩

end MixedDominanceRelations

/-! ### 2. Constrained mixed best responses, mixed Nash equilibria, and dominance exclusions -/

section MixedEquilibriumExclusions

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ j, MeasurableSpace (X j)]

/-- Constrained mixed best response on $S$: $\mu \in \Delta(S_i)$ maximizes player $i$'s
product-measure expected payoff over $\Delta(S_i)$ against $\sigma_{-i}$. -/
def IsMixedBestResponseOn [Fintype ι] (S : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → ℝ) (i : ι)
    (σ : ∀ j, ProbabilityMeasure (X j)) (μ : ProbabilityMeasure (X i)) : Prop :=
  μ ∈ ProbabilityMeasure.SupportedOn (S i) ∧
    ∀ ν ∈ ProbabilityMeasure.SupportedOn (S i),
      ∫ s, u i s ∂(Measure.pi fun j ↦
        ((Function.update σ i ν j : ProbabilityMeasure (X j)) : Measure (X j))) ≤
      ∫ s, u i s ∂(Measure.pi fun j ↦
        ((Function.update σ i μ j : ProbabilityMeasure (X j)) : Measure (X j)))

/-- Definitional equality for `IsMixedBestResponseOn`. -/
theorem isMixedBestResponseOn_def [Fintype ι] (S : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → ℝ)
    (i : ι) (σ : ∀ j, ProbabilityMeasure (X j)) (μ : ProbabilityMeasure (X i)) :
    IsMixedBestResponseOn S u i σ μ =
      (μ ∈ ProbabilityMeasure.SupportedOn (S i) ∧
        ∀ ν ∈ ProbabilityMeasure.SupportedOn (S i),
          ∫ s, u i s ∂(Measure.pi fun j ↦
            ((Function.update σ i ν j : ProbabilityMeasure (X j)) : Measure (X j))) ≤
          ∫ s, u i s ∂(Measure.pi fun j ↦
            ((Function.update σ i μ j : ProbabilityMeasure (X j)) : Measure (X j)))) := by
  rfl

/-- Logical characterization of `IsMixedBestResponseOn`. -/
@[simp, grind =]
theorem isMixedBestResponseOn_iff [Fintype ι] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {i : ι} {σ : ∀ j, ProbabilityMeasure (X j)} {μ : ProbabilityMeasure (X i)} :
    IsMixedBestResponseOn S u i σ μ ↔
      μ ∈ ProbabilityMeasure.SupportedOn (S i) ∧
        ∀ ν ∈ ProbabilityMeasure.SupportedOn (S i),
          ∫ s, u i s ∂(Measure.pi fun j ↦
            ((Function.update σ i ν j : ProbabilityMeasure (X j)) : Measure (X j))) ≤
          ∫ s, u i s ∂(Measure.pi fun j ↦
            ((Function.update σ i μ j : ProbabilityMeasure (X j)) : Measure (X j))) :=
  Iff.rfl

/-- Support membership extracted from `IsMixedBestResponseOn`. -/
theorem IsMixedBestResponseOn.mem [Fintype ι] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {i : ι} {σ : ∀ j, ProbabilityMeasure (X j)} {μ : ProbabilityMeasure (X i)}
    (h : IsMixedBestResponseOn S u i σ μ) : μ ∈ ProbabilityMeasure.SupportedOn (S i) :=
  (isMixedBestResponseOn_iff.mp h).1

/-- Expected payoff optimality extracted from `IsMixedBestResponseOn`. -/
theorem IsMixedBestResponseOn.le [Fintype ι] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {i : ι} {σ : ∀ j, ProbabilityMeasure (X j)} {μ ν : ProbabilityMeasure (X i)}
    (h : IsMixedBestResponseOn S u i σ μ) (hν : ν ∈ ProbabilityMeasure.SupportedOn (S i)) :
    ∫ s, u i s ∂(Measure.pi fun j ↦
      ((Function.update σ i ν j : ProbabilityMeasure (X j)) : Measure (X j))) ≤
    ∫ s, u i s ∂(Measure.pi fun j ↦
      ((Function.update σ i μ j : ProbabilityMeasure (X j)) : Measure (X j))) :=
  (isMixedBestResponseOn_iff.mp h).2 ν hν

/-- Constrained mixed Nash equilibrium on $S$: every player's mixed strategy $\sigma_i$ is
supported on $S_i$ and maximizes product-measure expected payoff over $\Delta(S_i)$. -/
def IsMixedNashEquilibriumOn [Fintype ι] (S : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → ℝ)
    (σ : ∀ j, ProbabilityMeasure (X j)) : Prop :=
  (∀ i, σ i ∈ ProbabilityMeasure.SupportedOn (S i)) ∧
    ∀ i, ∀ ν ∈ ProbabilityMeasure.SupportedOn (S i),
      ∫ s, u i s ∂(Measure.pi fun j ↦
        ((Function.update σ i ν j : ProbabilityMeasure (X j)) : Measure (X j))) ≤
      ∫ s, u i s ∂(Measure.pi fun j ↦ ((σ j : ProbabilityMeasure (X j)) : Measure (X j)))

/-- Definitional equality for `IsMixedNashEquilibriumOn`. -/
theorem isMixedNashEquilibriumOn_def [Fintype ι] (S : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → ℝ)
    (σ : ∀ j, ProbabilityMeasure (X j)) :
    IsMixedNashEquilibriumOn S u σ =
      ((∀ i, σ i ∈ ProbabilityMeasure.SupportedOn (S i)) ∧
        ∀ i, ∀ ν ∈ ProbabilityMeasure.SupportedOn (S i),
          ∫ s, u i s ∂(Measure.pi fun j ↦
            ((Function.update σ i ν j : ProbabilityMeasure (X j)) : Measure (X j))) ≤
          ∫ s, u i s ∂(Measure.pi fun j ↦
            ((σ j : ProbabilityMeasure (X j)) : Measure (X j)))) := by
  rfl

/-- Logical characterization of `IsMixedNashEquilibriumOn`. -/
@[simp, grind =]
theorem isMixedNashEquilibriumOn_iff [Fintype ι] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {σ : ∀ j, ProbabilityMeasure (X j)} :
    IsMixedNashEquilibriumOn S u σ ↔
      (∀ i, σ i ∈ ProbabilityMeasure.SupportedOn (S i)) ∧
        ∀ i, ∀ ν ∈ ProbabilityMeasure.SupportedOn (S i),
          ∫ s, u i s ∂(Measure.pi fun j ↦
            ((Function.update σ i ν j : ProbabilityMeasure (X j)) : Measure (X j))) ≤
          ∫ s, u i s ∂(Measure.pi fun j ↦
            ((σ j : ProbabilityMeasure (X j)) : Measure (X j))) :=
  Iff.rfl

/-- Coordinatewise support membership extracted from `IsMixedNashEquilibriumOn`. -/
theorem IsMixedNashEquilibriumOn.mem [Fintype ι] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {σ : ∀ j, ProbabilityMeasure (X j)} (h : IsMixedNashEquilibriumOn S u σ) (i : ι) :
    σ i ∈ ProbabilityMeasure.SupportedOn (S i) :=
  (isMixedNashEquilibriumOn_iff.mp h).1 i

/-- Unilateral mixed deviation inequality extracted from `IsMixedNashEquilibriumOn`. -/
theorem IsMixedNashEquilibriumOn.le [Fintype ι] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {σ : ∀ j, ProbabilityMeasure (X j)} (h : IsMixedNashEquilibriumOn S u σ) {i : ι}
    {ν : ProbabilityMeasure (X i)} (hν : ν ∈ ProbabilityMeasure.SupportedOn (S i)) :
    ∫ s, u i s ∂(Measure.pi fun j ↦
      ((Function.update σ i ν j : ProbabilityMeasure (X j)) : Measure (X j))) ≤
    ∫ s, u i s ∂(Measure.pi fun j ↦ ((σ j : ProbabilityMeasure (X j)) : Measure (X j))) :=
  (isMixedNashEquilibriumOn_iff.mp h).2 i ν hν

/-- Equivalence between `IsMixedNashEquilibriumOn` and coordinatewise `IsMixedBestResponseOn`. -/
theorem isMixedNashEquilibriumOn_iff_forall_isMixedBestResponseOn [Fintype ι]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {σ : ∀ j, ProbabilityMeasure (X j)} :
    IsMixedNashEquilibriumOn S u σ ↔ ∀ i, IsMixedBestResponseOn S u i σ (σ i) := by
  simp only [isMixedNashEquilibriumOn_iff, isMixedBestResponseOn_iff, Function.update_eq_self,
    forall_and]

/-- A pure strategy strictly dominated by an integrable mixed strategy supported on $H_i$ cannot be
a constrained pure best response on $H$ against any opponent profile in $H_{-i}$. -/
theorem MixedStrictDominatesPure.not_isBestResponseOn {H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {s : ∀ j, X j} {μ : ProbabilityMeasure (X i)} {x : X i}
    (hdom : MixedStrictDominatesPure H u i μ x) (hμ : μ ∈ ProbabilityMeasure.SupportedOn (H i))
    (hs : ∀ j, j ≠ i → s j ∈ H j)
    (hint : Integrable (fun z ↦ u i (Function.update s i z)) (μ : Measure (X i))) :
    ¬ IsBestResponseOn H u i s x := by
  intro hbr
  have hlt := hdom.lt_of_mem hs
  have hae : ∀ᵐ z ∂(μ : Measure (X i)),
      u i (Function.update s i z) ≤ u i (Function.update s i x) := by
    filter_upwards [mem_ae_iff.mpr (ProbabilityMeasure.mem_supportedOn_iff.mp hμ)] with z hz
    exact hbr.le hz
  have hle : mixedPayoffAgainst u i μ s ≤ u i (Function.update s i x) := by
    rw [mixedPayoffAgainst_apply]
    exact (integral_mono_ae hint (integrable_const _) hae).trans_eq (by simp)
  exact not_le_of_gt hlt hle

/-- No constrained pure Nash equilibrium $s$ on $H$ plays a pure action $x$ strictly dominated by
an integrable mixed strategy $\mu \in \Delta(H_i)$. -/
theorem MixedStrictDominatesPure.ne_of_isNashEquilibriumOn {H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {s : ∀ j, X j} {μ : ProbabilityMeasure (X i)} {x : X i}
    (hdom : MixedStrictDominatesPure H u i μ x) (hμ : μ ∈ ProbabilityMeasure.SupportedOn (H i))
    (hne : IsNashEquilibriumOn H u s)
    (hint : Integrable (fun z ↦ u i (Function.update s i z)) (μ : Measure (X i))) :
    s i ≠ x := by
  rintro rfl
  have hbr : IsBestResponseOn H u i s (s i) :=
    (isNashEquilibriumOn_iff_forall_isBestResponseOn.mp hne) i
  exact hdom.not_isBestResponseOn hμ (fun j _ ↦ hne.mem j) hint hbr

/-- A mixed strategy $\nu$ strictly dominated in the product sense by $\mu \in \Delta(H_i)$ cannot
be a constrained mixed best response on $H$ against any opponent profile in $\Delta(H_{-i})$. -/
theorem MixedStrictDominatesProd.not_isMixedBestResponseOn [Fintype ι] {H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {σ : ∀ j, ProbabilityMeasure (X j)}
    {μ ν : ProbabilityMeasure (X i)} (hdom : MixedStrictDominatesProd H u i μ ν)
    (hμ : μ ∈ ProbabilityMeasure.SupportedOn (H i))
    (hσ : ∀ j, j ≠ i → σ j ∈ ProbabilityMeasure.SupportedOn (H j)) :
    ¬ IsMixedBestResponseOn H u i σ ν := fun hbr ↦
  not_le_of_gt (hdom.lt_of_mem hσ) (hbr.le hμ)

/-- No constrained mixed Nash equilibrium $\sigma$ on $H$ assigns to player $i$ a mixed strategy
$\nu$ strictly dominated in the product sense by some $\mu \in \Delta(H_i)$. -/
theorem MixedStrictDominatesProd.ne_of_isMixedNashEquilibriumOn [Fintype ι] {H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {σ : ∀ j, ProbabilityMeasure (X j)}
    {μ ν : ProbabilityMeasure (X i)} (hdom : MixedStrictDominatesProd H u i μ ν)
    (hμ : μ ∈ ProbabilityMeasure.SupportedOn (H i)) (hne : IsMixedNashEquilibriumOn H u σ) :
    σ i ≠ ν := by
  rintro rfl
  have hbr : IsMixedBestResponseOn H u i σ (σ i) :=
    (isMixedNashEquilibriumOn_iff_forall_isMixedBestResponseOn.mp hne) i
  exact hdom.not_isMixedBestResponseOn hμ (fun j _ ↦ hne.mem j) hbr

end MixedEquilibriumExclusions

/-! ### 3. Zorn maximal mixed dominators on compact metric and finite spaces -/

section MaximalMixedDominators

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ j, MeasurableSpace (X j)]

/-- On a compact measurable set $S$, any upper semicontinuous function bounded below on $S$ is
Bochner integrable against every probability measure supported on $S$. -/
theorem integrable_of_upperSemicontinuousOn_of_mem_supportedOn {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] {S : Set α}
    (hS : IsCompact S) (hS_meas : MeasurableSet S) {f : α → ℝ}
    (hf_usc : UpperSemicontinuousOn f S) (hf_below : BddBelow (f '' S))
    {ν : ProbabilityMeasure α} (hν : ν ∈ ProbabilityMeasure.SupportedOn S) :
    Integrable f (ν : Measure α) := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let eqv := ProbabilityMeasure.supportedOnEquiv S hS_meas
  let ν₀ : ProbabilityMeasure S := eqv.symm ⟨ν, hν⟩
  have hf_sub : Integrable (fun z : S ↦ f z.val) (ν₀ : Measure S) :=
    (upperSemicontinuous_restrict_iff.mpr hf_usc).integrable_probabilityMeasure
      (by convert hf_below using 1; ext y; simp) ν₀
  have hmap : ((ν₀ : ProbabilityMeasure S) : Measure S).map ((↑) : S → α) = (ν : Measure α) := by
    rw [← ProbabilityMeasure.supportedOnEquiv_apply_toMeasure hS_meas ν₀]
    simp [eqv, ν₀]
  rw [← hmap]
  exact ((MeasurableEmbedding.subtypeVal hS_meas).integrable_map_iff).mpr hf_sub

private lemma exists_maximal_mixedWeaklyDominatesOpp_of_compact_rep
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {G H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} (e : P → ProbabilityMeasure (X i))
    (he_mem : ∀ p, e p ∈ ProbabilityMeasure.SupportedOn (G i))
    (he_surj : ∀ μ ∈ ProbabilityMeasure.SupportedOn (G i), ∃ p, e p = μ)
    (husc : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      UpperSemicontinuous fun p : P ↦ mixedPayoffAgainst u i (e p) s)
    {μ' : ProbabilityMeasure (X i)} (hμ' : μ' ∈ ProbabilityMeasure.SupportedOn (G i)) :
    ∃ μStar ∈ ProbabilityMeasure.SupportedOn (G i),
      (∀ μ ∈ ProbabilityMeasure.SupportedOn (G i), ¬ MixedStrictDominatesOpp H u i μ μStar) ∧
        MixedWeaklyDominatesOpp H u i μStar μ' := by
  let W : ProbabilityMeasure (X i) → Set P :=
    fun η ↦ {p : P | MixedWeaklyDominatesOpp H u i (e p) η}
  have hW_closed : ∀ η, IsClosed (W η) := fun η ↦ by
    have hEq : W η = ⋂ s : {s : ∀ j, X j // ∀ j, j ≠ i → s j ∈ H j},
        (fun p : P ↦ mixedPayoffAgainst u i (e p) s.val) ⁻¹'
          Set.Ici (mixedPayoffAgainst u i η s.val) := by
      ext p
      simp only [W, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici,
        mixedWeaklyDominatesOpp_iff, Subtype.forall]
    rw [hEq]
    exact isClosed_iInter fun s ↦ (husc s.val s.property).isClosed_preimage _
  let S : Set P := W μ'
  have hS_closed : IsClosed S := hW_closed μ'
  have hS_compact : IsCompact S := hS_closed.isCompact
  obtain ⟨p₀, hp₀_eq⟩ := he_surj μ' hμ'
  have hp₀ : p₀ ∈ S := by
    simp only [S, W, Set.mem_ofPred_eq, hp₀_eq]
    exact MixedWeaklyDominatesOpp.refl
  let r : ↥S → ↥S → Prop := fun a b ↦ a = b ∨ MixedStrictDominatesOpp H u i (e b.val) (e a.val)
  have hr_trans : ∀ {a b c : ↥S}, r a b → r b c → r a c := by
    rintro a b c (rfl | hba) (rfl | hcb)
    exacts [Or.inl rfl, Or.inr hcb, Or.inr hba, Or.inr (hcb.trans hba)]
  have hbounded : ∀ C : Set ↥S, IsChain r C → ∃ ub : ↥S, ∀ a ∈ C, r a ub := fun C hCchain ↦ by
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · exact ⟨⟨p₀, hp₀⟩, fun _ ha ↦ ha.elim⟩
    · by_cases hmax : ∃ m ∈ C, ∀ a ∈ C, r a m
      · obtain ⟨m, _, hm⟩ := hmax
        exact ⟨m, hm⟩
      · push Not at hmax
        let _ : Nonempty C := hCne.to_subtype
        let F : C → Set P := fun c ↦ S ∩ W (e c.val.val)
        have hF_dir : Directed (· ⊇ ·) F := fun c₁ c₂ ↦ by
          by_cases h12 : c₁ = c₂
          · subst h12; exact ⟨c₁, Subset.rfl, Subset.rfl⟩
          · have hsub : ∀ {a b : C}, MixedWeaklyDominatesOpp H u i (e b.val.val) (e a.val.val) →
                F b ⊆ F a := fun hab _ hx ↦ ⟨hx.1, hx.2.trans hab⟩
            rcases hCchain c₁.property c₂.property (fun h ↦ h12 (Subtype.ext h)) with (h | h) |
                (h | h)
            · exact (h12 (Subtype.ext h)).elim
            · exact ⟨c₂, hsub h.mixedWeaklyDominatesOpp, Subset.rfl⟩
            · exact (h12 (Subtype.ext h).symm).elim
            · exact ⟨c₁, Subset.rfl, hsub h.mixedWeaklyDominatesOpp⟩
        obtain ⟨pUb, hpUb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
          hF_dir (fun c ↦ ⟨c.val.val, c.val.property, MixedWeaklyDominatesOpp.refl⟩)
          (fun c ↦ hS_compact.inter_right (hW_closed _)) (fun c ↦ hS_closed.inter (hW_closed _))
        obtain ⟨c₀, hc₀⟩ := hCne
        refine ⟨⟨pUb, (Set.mem_iInter.mp hpUb ⟨c₀, hc₀⟩).1⟩, fun c hc ↦ ?_⟩
        obtain ⟨a, haC, hnac⟩ := hmax c hc
        have hca_ne : c ≠ a := fun h ↦ hnac (Or.inl h.symm)
        have hca : MixedStrictDominatesOpp H u i (e a.val) (e c.val) := by
          rcases hCchain hc haC hca_ne with (rfl | h) | (rfl | h)
          · exact (hca_ne rfl).elim
          · exact h
          · exact (hca_ne rfl).elim
          · exact (hnac (Or.inr h)).elim
        exact Or.inr ((Set.mem_iInter.mp hpUb ⟨a, haC⟩).2.trans_strict hca)
  obtain ⟨pStar, hpStar⟩ := exists_maximal_of_chains_bounded hbounded hr_trans
  refine ⟨e pStar.val, he_mem pStar.val, fun μ hμ hμdom ↦ ?_, pStar.property⟩
  obtain ⟨p, rfl⟩ := he_surj μ hμ
  rcases hpStar ⟨p, hμdom.mixedWeaklyDominatesOpp.trans pStar.property⟩
      (Or.inr hμdom) with heq | hStar
  · have hpeq : p = pStar.val := congrArg Subtype.val heq
    rw [hpeq] at hμdom
    exact MixedStrictDominatesOpp.irrefl hμdom
  · exact hμdom.asymm hStar

private lemma exists_maximal_mixedWeaklyDominatesOpp_of_isCompact_aux
    {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    [MetricSpace (X i)] [BorelSpace (X i)] (hGi : IsCompact (G i))
    (husc : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      UpperSemicontinuousOn (fun z ↦ u i (Function.update s i z)) (G i))
    (hbelow : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      BddBelow ((fun z ↦ u i (Function.update s i z)) '' G i))
    {μ' : ProbabilityMeasure (X i)} (hμ' : μ' ∈ ProbabilityMeasure.SupportedOn (G i)) :
    ∃ μStar ∈ ProbabilityMeasure.SupportedOn (G i),
      (∀ μ ∈ ProbabilityMeasure.SupportedOn (G i), ¬ MixedStrictDominatesOpp H u i μ μStar) ∧
        MixedWeaklyDominatesOpp H u i μStar μ' := by
  let K := ↥(G i)
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hGi
  have hGi_meas : MeasurableSet (G i) := hGi.isClosed.measurableSet
  let eqv := ProbabilityMeasure.supportedOnEquiv (G i) hGi_meas
  let e : ProbabilityMeasure K → ProbabilityMeasure (X i) := fun q ↦ (eqv q).val
  refine exists_maximal_mixedWeaklyDominatesOpp_of_compact_rep e (fun q ↦ (eqv q).property)
    (fun μ hμ ↦ ⟨eqv.symm ⟨μ, hμ⟩, by simp [e]⟩) (fun s hs ↦ ?_) hμ'
  have hfun : (fun q : ProbabilityMeasure K ↦ mixedPayoffAgainst u i (e q) s) =
      fun q : ProbabilityMeasure K ↦ ∫ z : K, u i (Function.update s i z.val) ∂(q : Measure K) := by
    ext q
    rw [mixedPayoffAgainst_apply]
    exact (ProbabilityMeasure.integral_subtype_eq hGi_meas q _).symm
  rw [hfun]
  refine UpperSemicontinuous.upperSemicontinuous_integral_probabilityMeasure
    (upperSemicontinuous_restrict_iff.mpr (husc s hs)) ?_
  simpa only [Set.image_eq_range] using hbelow s hs

/-- On compact metric $G_i$, if every pure opponent section against $H_{-i}$ is upper
semicontinuous and bounded below on $G_i$, any mixed dominator $\mu' \in \Delta(G_i)$ of $\nu$
yields an undominated dominator $\mu^* \in \Delta(G_i)$ of $\nu$. -/
theorem exists_maximal_mixedStrictDominatesOpp_of_isCompact_of_upperSemicontinuousOn
    {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    [MetricSpace (X i)] [BorelSpace (X i)] (hGi : IsCompact (G i))
    (husc : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      UpperSemicontinuousOn (fun z ↦ u i (Function.update s i z)) (G i))
    (hbelow : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      BddBelow ((fun z ↦ u i (Function.update s i z)) '' G i))
    {μ' ν : ProbabilityMeasure (X i)} (hμ' : μ' ∈ ProbabilityMeasure.SupportedOn (G i))
    (hdom : MixedStrictDominatesOpp H u i μ' ν) :
    ∃ μStar ∈ ProbabilityMeasure.SupportedOn (G i),
      (∀ μ ∈ ProbabilityMeasure.SupportedOn (G i), ¬ MixedStrictDominatesOpp H u i μ μStar) ∧
        MixedStrictDominatesOpp H u i μStar ν := by
  obtain ⟨μStar, hmem, hmax, hweak⟩ :=
    exists_maximal_mixedWeaklyDominatesOpp_of_isCompact_aux hGi husc hbelow hμ'
  exact ⟨μStar, hmem, hmax, hweak.trans_strict hdom⟩

/-- On compact metric $G_i$, if every pure opponent section against $H_{-i}$ is upper
semicontinuous and bounded below on $G_i$, any mixed dominator $\mu' \in \Delta(G_i)$ of a pure
strategy $x \in X_i$ yields an undominated dominator $\mu^* \in \Delta(G_i)$ of $x$. -/
theorem exists_maximal_mixedStrictDominatesPure_of_isCompact_of_upperSemicontinuousOn
    {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    [MetricSpace (X i)] [BorelSpace (X i)] (hGi : IsCompact (G i))
    (husc : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      UpperSemicontinuousOn (fun z ↦ u i (Function.update s i z)) (G i))
    (hbelow : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      BddBelow ((fun z ↦ u i (Function.update s i z)) '' G i))
    {μ' : ProbabilityMeasure (X i)} {x : X i} (hμ' : μ' ∈ ProbabilityMeasure.SupportedOn (G i))
    (hdom : MixedStrictDominatesPure H u i μ' x) :
    ∃ μStar ∈ ProbabilityMeasure.SupportedOn (G i),
      (∀ μ ∈ ProbabilityMeasure.SupportedOn (G i), ¬ MixedStrictDominatesOpp H u i μ μStar) ∧
        MixedStrictDominatesPure H u i μStar x := by
  obtain ⟨μStar, hmem, hmax, hweak⟩ :=
    exists_maximal_mixedWeaklyDominatesOpp_of_isCompact_aux hGi husc hbelow hμ'
  exact ⟨μStar, hmem, hmax, hweak.trans_strictPure hdom⟩

private lemma exists_maximal_mixedWeaklyDominatesOpp_of_finite_aux
    {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    [Finite (X i)] [DiscreteMeasurableSpace (X i)]
    {μ' : ProbabilityMeasure (X i)} (hμ' : μ' ∈ ProbabilityMeasure.SupportedOn (G i)) :
    ∃ μStar ∈ ProbabilityMeasure.SupportedOn (G i),
      (∀ μ ∈ ProbabilityMeasure.SupportedOn (G i), ¬ MixedStrictDominatesOpp H u i μ μStar) ∧
        MixedWeaklyDominatesOpp H u i μStar μ' := by
  classical
  have _ : Fintype (X i) := Fintype.ofFinite (X i)
  let W : Set (X i → ℝ) := {w | (∀ z, 0 ≤ w z) ∧ (∑ z, w z = 1) ∧ ∀ z ∉ G i, w z = 0}
  have hW_sub : W ⊆ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := fun w hw z _ ↦
    ⟨hw.1 z, (Finset.single_le_sum (fun y _ ↦ hw.1 y) (Finset.mem_univ z)).trans_eq hw.2.1⟩
  have hW_closed : IsClosed W := by
    have hEq : W = (⋂ z, (fun w : X i → ℝ ↦ w z) ⁻¹' Set.Ici 0) ∩
        ((fun w : X i → ℝ ↦ ∑ z : X i, w z) ⁻¹' {1}) ∩
        (⋂ z ∈ (G i)ᶜ, (fun w : X i → ℝ ↦ w z) ⁻¹' {0}) := by ext w; simp [W, and_assoc]
    rw [hEq]
    refine ((isClosed_iInter fun z ↦ isClosed_Ici.preimage (continuous_apply z)).inter
      (isClosed_singleton.preimage (continuous_finsetSum _ fun z _ ↦ continuous_apply z))).inter
      (isClosed_biInter fun z _ ↦ isClosed_singleton.preimage (continuous_apply z))
  have _ : CompactSpace ↥W := isCompact_iff_compactSpace.mp
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hW_closed hW_sub)
  let e : ↥W → ProbabilityMeasure (X i) := fun w ↦
    ⟨∑ z : X i, ENNReal.ofReal (w.val z) • Measure.dirac z, ⟨by
      simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
        ← ENNReal.ofReal_sum_of_nonneg
            (fun z _ ↦ w.property.1 z), w.property.2.1, ENNReal.ofReal_one]⟩⟩
  have he_mem : ∀ w : ↥W, e w ∈ ProbabilityMeasure.SupportedOn (G i) := fun w ↦ by
    rw [ProbabilityMeasure.mem_supportedOn_iff]
    change (∑ z : X i, ENNReal.ofReal (w.val z) • Measure.dirac z) (G i)ᶜ = 0
    simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hz : z ∈ G i <;> simp [hz, w.property.2.2 z]
  have he_surj : ∀ μ ∈ ProbabilityMeasure.SupportedOn (G i), ∃ w : ↥W, e w = μ := fun μ hμ ↦ by
    let w : X i → ℝ := fun z ↦ (μ : Measure (X i)).real {z}
    refine ⟨⟨w, ⟨fun _ ↦ measureReal_nonneg,
      ProbabilityMeasure.sum_measureReal_singleton_of_fintype μ, fun z hz ↦ by
        simp [w, Measure.real,
          measure_mono_null (Set.singleton_subset_iff.mpr hz)
            (ProbabilityMeasure.mem_supportedOn_iff.mp hμ)]⟩⟩,
      ProbabilityMeasure.toMeasure_injective
        (ProbabilityMeasure.toMeasure_eq_sum_dirac_of_fintype μ).symm⟩
  have husc : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      UpperSemicontinuous fun w : ↥W ↦ mixedPayoffAgainst u i (e w) s := fun s _ ↦ by
    have hcont : Continuous fun w : ↥W ↦ mixedPayoffAgainst u i (e w) s := by
      have heq : (fun w : ↥W ↦ mixedPayoffAgainst u i (e w) s) =
          fun w : ↥W ↦ ∑ z : X i, w.val z * u i (Function.update s i z) := by
        ext w
        rw [mixedPayoffAgainst_eq_sum_of_fintype]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hreal : ((e w : ProbabilityMeasure (X i)) : Measure (X i)).real {z} = w.val z := by
          change Measure.real (∑ y : X i, ENNReal.ofReal (w.val y) • Measure.dirac y) {z} = w.val z
          simp only [Measure.real, sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
          rw [Finset.sum_eq_single z (fun y _ hyz ↦ by simp [hyz])
            (fun hz ↦ (hz (Finset.mem_univ _)).elim)]
          simp [ENNReal.toReal_ofReal (w.property.1 z)]
        rw [hreal]
      rw [heq]
      exact continuous_finsetSum _ fun z _ ↦
        ((continuous_apply z).comp continuous_subtypeVal).mul continuous_const
    exact hcont.upperSemicontinuous
  exact exists_maximal_mixedWeaklyDominatesOpp_of_compact_rep e he_mem he_surj husc hμ'

/-- On a finite discrete strategy space $X_i$, any mixed dominator $\mu' \in \Delta(G_i)$ of $\nu$
relative to $H_{-i}$ yields an undominated dominator $\mu^* \in \Delta(G_i)$ of $\nu$. -/
theorem exists_maximal_mixedStrictDominatesOpp_of_finite
    {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    [Finite (X i)] [DiscreteMeasurableSpace (X i)]
    {μ' ν : ProbabilityMeasure (X i)} (hμ' : μ' ∈ ProbabilityMeasure.SupportedOn (G i))
    (hdom : MixedStrictDominatesOpp H u i μ' ν) :
    ∃ μStar ∈ ProbabilityMeasure.SupportedOn (G i),
      (∀ μ ∈ ProbabilityMeasure.SupportedOn (G i), ¬ MixedStrictDominatesOpp H u i μ μStar) ∧
        MixedStrictDominatesOpp H u i μStar ν := by
  obtain ⟨μStar, hmem, hmax, hweak⟩ := exists_maximal_mixedWeaklyDominatesOpp_of_finite_aux hμ'
  exact ⟨μStar, hmem, hmax, hweak.trans_strict hdom⟩

/-- On a finite discrete strategy space $X_i$, any mixed dominator $\mu' \in \Delta(G_i)$ of a pure
strategy $x \in X_i$ relative to $H_{-i}$ yields an undominated dominator $\mu^* \in \Delta(G_i)$
of $x$. -/
theorem exists_maximal_mixedStrictDominatesPure_of_finite
    {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    [Finite (X i)] [DiscreteMeasurableSpace (X i)]
    {μ' : ProbabilityMeasure (X i)} {x : X i} (hμ' : μ' ∈ ProbabilityMeasure.SupportedOn (G i))
    (hdom : MixedStrictDominatesPure H u i μ' x) :
    ∃ μStar ∈ ProbabilityMeasure.SupportedOn (G i),
      (∀ μ ∈ ProbabilityMeasure.SupportedOn (G i), ¬ MixedStrictDominatesOpp H u i μ μStar) ∧
        MixedStrictDominatesPure H u i μStar x := by
  obtain ⟨μStar, hmem, hmax, hweak⟩ := exists_maximal_mixedWeaklyDominatesOpp_of_finite_aux hμ'
  exact ⟨μStar, hmem, hmax, hweak.trans_strictPure hdom⟩

end MaximalMixedDominators

/-! ### 4. Concrete non-vacuity and separation witnesses -/

section ConcreteWitnesses

/-- Two-player payoff on `Fin 3 × Fin 2` where action `2` of player `0` is strictly dominated by
$\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ yet not strictly dominated by any pure strategy. -/
def mixedOnlyDomPayoff (i : Fin 2) (s : Fin 2 → Fin 3) : ℝ :=
  if i = 0 then
    match s 0, s 1 with
    | 0, 0 => 3
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 3
    | 2, 0 => 1
    | 2, 1 => 1
    | _, _ => 0
  else if s 1 = 0 then 1 else 0

/-- Definitional equality for `mixedOnlyDomPayoff`. -/
theorem mixedOnlyDomPayoff_def (i : Fin 2) (s : Fin 2 → Fin 3) :
    mixedOnlyDomPayoff i s = (if i = 0 then match s 0, s 1 with
      | 0, 0 => 3 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 3 | 2, 0 => 1 | 2, 1 => 1 | _, _ => 0
      else if s 1 = 0 then 1 else 0) := by
  rfl

/-- Strategy sets `{0, 1, 2} × {0, 1}` for the mixed-only dominance witness game. -/
def mixedOnlyG : Fin 2 → Set (Fin 3)
  | 0 => {0, 1, 2}
  | 1 => {0, 1}

/-- Evaluation of `mixedOnlyG` for player `0`. -/
@[simp]
theorem mixedOnlyG_zero : mixedOnlyG 0 = ({0, 1, 2} : Set (Fin 3)) := by
  rfl

/-- Evaluation of `mixedOnlyG` for player `1`. -/
@[simp]
theorem mixedOnlyG_one : mixedOnlyG 1 = ({0, 1} : Set (Fin 3)) := by
  rfl

/-- The uniform mixture $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ on `Fin 3`. -/
noncomputable def halfZeroOneMeasure : ProbabilityMeasure (Fin 3) :=
  ⟨ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 1, ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num⟩⟩

/-- Underlying measure of `halfZeroOneMeasure`. -/
theorem halfZeroOneMeasure_toMeasure :
    (halfZeroOneMeasure : Measure (Fin 3)) =
      ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 1 := by
  rfl

/-- `halfZeroOneMeasure` is supported on `mixedOnlyG 0`. -/
theorem halfZeroOneMeasure_mem_supportedOn_mixedOnlyG :
    halfZeroOneMeasure ∈ ProbabilityMeasure.SupportedOn (mixedOnlyG 0) := by
  rw [ProbabilityMeasure.mem_supportedOn_iff, halfZeroOneMeasure_toMeasure, mixedOnlyG_zero]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
  have h0 : (0 : Fin 3) ∉ ({0, 1, 2} : Set (Fin 3))ᶜ := by simp
  have h1 : (1 : Fin 3) ∉ ({0, 1, 2} : Set (Fin 3))ᶜ := by simp
  rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1]
  simp

/-- In `mixedOnlyDomPayoff`, $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ strictly dominates pure
strategy `2` for player `0` relative to `mixedOnlyG`. -/
theorem mixedStrictDominatesPure_halfZeroOne_two :
    MixedStrictDominatesPure mixedOnlyG mixedOnlyDomPayoff 0 halfZeroOneMeasure 2 := by
  refine mixedStrictDominatesPure_iff.mpr ⟨fun j hj ↦ ?_, fun s hs ↦ ?_⟩
  · rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with rfl | rfl
    · exact (hj rfl).elim
    · exact ⟨0, by simp⟩
  · have hsum : mixedPayoffAgainst mixedOnlyDomPayoff 0 halfZeroOneMeasure s =
        1 / 2 * mixedOnlyDomPayoff 0 (Function.update s 0 0) +
        1 / 2 * mixedOnlyDomPayoff 0 (Function.update s 0 1) := by
      rw [mixedPayoffAgainst_apply, halfZeroOneMeasure_toMeasure]
      have _ : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : Fin 3)) := ⟨by simp⟩
      have _ : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac (1 : Fin 3)) := ⟨by simp⟩
      rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp [smul_eq_mul]
    rw [hsum]
    have hs1 := hs 1 (by decide)
    rw [mixedOnlyG_one] at hs1
    rcases hs1 with h0 | h1
    · simp only [mixedOnlyDomPayoff, ↓reduceIte, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), h0]
      norm_num
    · have hs1' : s 1 = 1 := h1
      simp only [mixedOnlyDomPayoff, ↓reduceIte, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), hs1']
      norm_num

/-- In `mixedOnlyDomPayoff`, no pure strategy in `Fin 3` strictly dominates `2` relative to
`mixedOnlyG`. -/
theorem not_strictDominatesRel_mixedOnly_two (y : Fin 3) :
    ¬ StrictDominatesRel mixedOnlyG mixedOnlyDomPayoff 0 y 2 := by
  intro hdom
  fin_cases y
  · have hlt := hdom.lt_of_mem (s := fun _ ↦ 1) fun j hj ↦ by
      rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with rfl | rfl
      · exact (hj rfl).elim
      · simp
    simp [mixedOnlyDomPayoff] at hlt
    linarith
  · have hlt := hdom.lt_of_mem (s := fun _ ↦ 0) fun j hj ↦ by
      rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with rfl | rfl
      · exact (hj rfl).elim
      · simp
    simp [mixedOnlyDomPayoff] at hlt
    linarith
  · exact StrictDominatesRel.irrefl hdom

/-- Concrete non-vacuity witness for `exists_maximal_mixedStrictDominatesPure_of_finite` on
`mixedOnlyDomPayoff`: action `2` admits an undominated mixed strict dominator supported on
`mixedOnlyG 0`. -/
theorem exists_maximal_mixedStrictDominatesPure_mixedOnly_two :
    ∃ μStar ∈ ProbabilityMeasure.SupportedOn (mixedOnlyG 0),
      (∀ μ ∈ ProbabilityMeasure.SupportedOn (mixedOnlyG 0),
        ¬ MixedStrictDominatesOpp mixedOnlyG mixedOnlyDomPayoff 0 μ μStar) ∧
        MixedStrictDominatesPure mixedOnlyG mixedOnlyDomPayoff 0 μStar 2 :=
  exists_maximal_mixedStrictDominatesPure_of_finite halfZeroOneMeasure_mem_supportedOn_mixedOnlyG
    mixedStrictDominatesPure_halfZeroOne_two

end ConcreteWitnesses

end GameTheory

end
