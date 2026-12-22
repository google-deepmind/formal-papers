module

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Beta.Cdf
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Optimization.ChanceConstrained.ConvexScenarioMeasurability
import Mathlib.Probability.Independence.Basic
import TauCeti.Data.Fin.Tuple.OrderStatistic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Scenario-Based Empirical Shortfall Optimization: Definitions, Regularity, and Sharpness

Reusable theory for scenario-based empirical Conditional Value-at-Risk (Expected Shortfall)
optimization on a decision domain `Xset ⊆ X` and a probability uncertainty space `(Ξ, P)`,
under standard Lean axioms:

1. **Empirical top-`m` sum, empirical CVaR, unique minimizers, and shortfall**:
   `ChanceConstrained.empiricalTopSum`, `ChanceConstrained.empiricalCVaR`,
   `ChanceConstrained.IsEmpiricalCVaRUniqueMinimizer`,
   `ChanceConstrained.empiricalCVaRSolution`, `ChanceConstrained.shortfallThreshold`,
   `ChanceConstrained.shortfallProb`, and `ChanceConstrained.HasNoSimultaneousSampleTie`.
2. **Variational representation, symmetry, convexity, continuity, and Borel measurability**:
   representation of `empiricalCVaR` as a finite supremum over `m`-subsets
   (`ChanceConstrained.empiricalCVaR_eq_sup'_powersetCard`), permutation invariance of
   `empiricalCVaR`, `empiricalCVaRSolution`, and `shortfallThreshold`, convexity and continuity
   preservation (`ChanceConstrained.empiricalCVaR_convexOn`,
   `ChanceConstrained.empiricalCVaR_continuousOn`), and Borel measurability of the unique
   empirical CVaR minimizer (`ChanceConstrained.measurable_empiricalCVaRSolution`) via epigraph
   reduction to `ChanceConstrained.measurable_scenarioSolution_of_convex`.
3. **Zero-dimensional base case and hypothesis-sharpness counterexamples**:
   `ChanceConstrained.shortfallProb_hasLaw_beta_of_subsingleton` (`X` a subsingleton, `d = 0`),
   together with `ChanceConstrained.not_shortfallProb_hasLaw_beta_of_dirac` (Dirac point mass)
   and `ChanceConstrained.not_shortfallProb_hasLaw_beta_of_const` (constant objective).

## Main declarations

- `ChanceConstrained.empiricalTopSum`, `ChanceConstrained.empiricalCVaR`,
  `ChanceConstrained.IsEmpiricalCVaRUniqueMinimizer`, `ChanceConstrained.empiricalCVaRSolution`,
  `ChanceConstrained.shortfallThreshold`, `ChanceConstrained.shortfallProb`,
  `ChanceConstrained.HasNoSimultaneousSampleTie`.
- `ChanceConstrained.empiricalCVaR_eq_sup'_powersetCard`,
  `ChanceConstrained.empiricalCVaR_comp_perm`,
  `ChanceConstrained.empiricalCVaRSolution_comp_perm`,
  `ChanceConstrained.shortfallThreshold_comp_perm`,
  `ChanceConstrained.empiricalCVaR_convexOn`,
  `ChanceConstrained.empiricalCVaR_continuousOn`,
  `ChanceConstrained.measurable_empiricalCVaR`,
  `ChanceConstrained.measurable_empiricalCVaRSolution`.
- `ChanceConstrained.shortfallProb_hasLaw_beta_of_subsingleton`,
  `ChanceConstrained.not_shortfallProb_hasLaw_beta_of_dirac`,
  `ChanceConstrained.not_shortfallProb_hasLaw_beta_of_const`.

## References

* Sribalaji C. Anand, André M. H. Teixeira, *Risk-averse controller design against data
  injection attacks on actuators for uncertain control systems*, arXiv:2203.00055 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology

namespace ChanceConstrained

/-! ### 1. Empirical top-`m` sum, empirical CVaR, and unique minimizers -/

section Definitions

/-- Sum of the `m` largest entries of a finite tuple `v : Fin N → ℝ`. -/
noncomputable def empiricalTopSum {N : ℕ} (m : ℕ) (v : Fin N → ℝ) : ℝ :=
  TauCeti.prefixSum m (TauCeti.decSort v)

/-- Definitional unfolding of `empiricalTopSum`. -/
lemma empiricalTopSum_def {N : ℕ} (m : ℕ) (v : Fin N → ℝ) :
    empiricalTopSum m v = TauCeti.prefixSum m (TauCeti.decSort v) := by rfl

@[simp, grind =]
lemma empiricalTopSum_apply {N : ℕ} (m : ℕ) (v : Fin N → ℝ) :
    empiricalTopSum m v = TauCeti.prefixSum m (TauCeti.decSort v) := by rfl

/-- Empirical Conditional Value-at-Risk (average of the `m` largest entries of `v : Fin N → ℝ`). -/
noncomputable def empiricalCVaR {N : ℕ} (m : ℕ) (v : Fin N → ℝ) : ℝ :=
  (1 / (m : ℝ)) * empiricalTopSum m v

/-- Definitional unfolding of `empiricalCVaR`. -/
lemma empiricalCVaR_def {N : ℕ} (m : ℕ) (v : Fin N → ℝ) :
    empiricalCVaR m v = (1 / (m : ℝ)) * empiricalTopSum m v := by rfl

@[simp, grind =]
lemma empiricalCVaR_apply {N : ℕ} (m : ℕ) (v : Fin N → ℝ) :
    empiricalCVaR m v = (1 / (m : ℝ)) * empiricalTopSum m v := by rfl

/-- Strict global minimizer predicate for the empirical CVaR program on domain `Xset ⊆ X`. -/
def IsEmpiricalCVaRUniqueMinimizer {X Ξ : Type*} (Xset : Set X) (f : X → Ξ → ℝ)
    {N : ℕ} (m : ℕ) (D : Fin N → Ξ) (xStar : X) : Prop :=
  xStar ∈ Xset ∧
    ∀ y ∈ Xset, y ≠ xStar →
      empiricalCVaR m (fun i ↦ f xStar (D i)) < empiricalCVaR m (fun i ↦ f y (D i))

/-- Definitional unfolding of `IsEmpiricalCVaRUniqueMinimizer`. -/
lemma isEmpiricalCVaRUniqueMinimizer_def {X Ξ : Type*} (Xset : Set X) (f : X → Ξ → ℝ)
    {N : ℕ} (m : ℕ) (D : Fin N → Ξ) (xStar : X) :
    IsEmpiricalCVaRUniqueMinimizer Xset f m D xStar =
      (xStar ∈ Xset ∧
        ∀ y ∈ Xset, y ≠ xStar →
          empiricalCVaR m (fun i ↦ f xStar (D i)) < empiricalCVaR m (fun i ↦ f y (D i))) := by rfl

@[simp, grind =]
lemma isEmpiricalCVaRUniqueMinimizer_iff {X Ξ : Type*} {Xset : Set X} {f : X → Ξ → ℝ}
    {N m : ℕ} {D : Fin N → Ξ} {xStar : X} :
    IsEmpiricalCVaRUniqueMinimizer Xset f m D xStar ↔
      xStar ∈ Xset ∧
        ∀ y ∈ Xset, y ≠ xStar →
          empiricalCVaR m (fun i ↦ f xStar (D i)) < empiricalCVaR m (fun i ↦ f y (D i)) := by
  exact Iff.rfl

/-- Domain membership of a unique empirical CVaR minimizer. -/
theorem IsEmpiricalCVaRUniqueMinimizer.mem_domain {X Ξ : Type*} {Xset : Set X} {f : X → Ξ → ℝ}
    {N m : ℕ} {D : Fin N → Ξ} {xStar : X}
    (hx : IsEmpiricalCVaRUniqueMinimizer Xset f m D xStar) : xStar ∈ Xset := hx.1

/-- Non-strict optimality inequality for a unique empirical CVaR minimizer. -/
theorem IsEmpiricalCVaRUniqueMinimizer.cost_le {X Ξ : Type*} {Xset : Set X} {f : X → Ξ → ℝ}
    {N m : ℕ} {D : Fin N → Ξ} {xStar : X}
    (hx : IsEmpiricalCVaRUniqueMinimizer Xset f m D xStar) {y : X} (hy : y ∈ Xset) :
    empiricalCVaR m (fun i ↦ f xStar (D i)) ≤ empiricalCVaR m (fun i ↦ f y (D i)) := by
  by_cases hne : y = xStar
  · subst hne; exact le_rfl
  · exact (hx.2 y hy hne).le

/-- Uniqueness of points satisfying `IsEmpiricalCVaRUniqueMinimizer`. -/
theorem IsEmpiricalCVaRUniqueMinimizer.eq_of_isEmpiricalCVaRUniqueMinimizer {X Ξ : Type*}
    {Xset : Set X} {f : X → Ξ → ℝ} {N m : ℕ} {D : Fin N → Ξ} {x₁ x₂ : X}
    (hx₁ : IsEmpiricalCVaRUniqueMinimizer Xset f m D x₁)
    (hx₂ : IsEmpiricalCVaRUniqueMinimizer Xset f m D x₂) : x₁ = x₂ := by
  by_contra hne
  exact (hx₁.2 x₂ hx₂.1 (Ne.symm hne)).not_gt (hx₂.2 x₁ hx₁.1 hne)

/-- Selected optimal decision `x_N^*(D)` of the empirical CVaR program when a unique minimizer
exists, defaulting via `Classical.choice` otherwise. -/
noncomputable def empiricalCVaRSolution {X Ξ : Type*} [Nonempty X] (Xset : Set X)
    (f : X → Ξ → ℝ) {N : ℕ} (m : ℕ) (D : Fin N → Ξ) : X :=
  @dite _ (∃ x, IsEmpiricalCVaRUniqueMinimizer Xset f m D x) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ Classical.arbitrary X)

/-- Definitional unfolding of `empiricalCVaRSolution`. -/
lemma empiricalCVaRSolution_def {X Ξ : Type*} [Nonempty X] (Xset : Set X)
    (f : X → Ξ → ℝ) {N : ℕ} (m : ℕ) (D : Fin N → Ξ) :
    empiricalCVaRSolution Xset f m D =
      @dite _ (∃ x, IsEmpiricalCVaRUniqueMinimizer Xset f m D x) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ Classical.arbitrary X) := by rfl

/-- Specification of `empiricalCVaRSolution` when a unique minimizer exists. -/
theorem empiricalCVaRSolution_spec {X Ξ : Type*} [Nonempty X] {Xset : Set X} {f : X → Ξ → ℝ}
    {N m : ℕ} {D : Fin N → Ξ} (h : ∃ x, IsEmpiricalCVaRUniqueMinimizer Xset f m D x) :
    IsEmpiricalCVaRUniqueMinimizer Xset f m D (empiricalCVaRSolution Xset f m D) := by
  classical
  rw [empiricalCVaRSolution_def]
  split_ifs
  exact Classical.choose_spec h

/-- Identification of `empiricalCVaRSolution` with any witness of `IsEmpiricalCVaRUniqueMinimizer`.
-/
theorem empiricalCVaRSolution_eq_of_isEmpiricalCVaRUniqueMinimizer {X Ξ : Type*} [Nonempty X]
    {Xset : Set X} {f : X → Ξ → ℝ} {N m : ℕ} {D : Fin N → Ξ} {xStar : X}
    (hx : IsEmpiricalCVaRUniqueMinimizer Xset f m D xStar) :
    empiricalCVaRSolution Xset f m D = xStar :=
  (empiricalCVaRSolution_spec ⟨xStar, hx⟩).eq_of_isEmpiricalCVaRUniqueMinimizer hx

/-- Sampled `(r + 1)`-th largest value `f_{(r + 1)}(x, D)` (`0`-indexed `r : Fin N` in descending
order) serving as a shortfall threshold. -/
noncomputable def shortfallThreshold {X Ξ : Type*} (f : X → Ξ → ℝ) {N : ℕ} (r : Fin N)
    (D : Fin N → Ξ) (x : X) : ℝ :=
  TauCeti.decSort (fun i ↦ f x (D i)) r

/-- Definitional unfolding of `shortfallThreshold`. -/
lemma shortfallThreshold_def {X Ξ : Type*} (f : X → Ξ → ℝ) {N : ℕ} (r : Fin N)
    (D : Fin N → Ξ) (x : X) :
    shortfallThreshold f r D x = TauCeti.decSort (fun i ↦ f x (D i)) r := by rfl

@[simp, grind =]
lemma shortfallThreshold_apply {X Ξ : Type*} (f : X → Ξ → ℝ) {N : ℕ} (r : Fin N)
    (D : Fin N → Ξ) (x : X) :
    shortfallThreshold f r D x = TauCeti.decSort (fun i ↦ f x (D i)) r := by rfl

/-- Out-of-sample Probability of Shortfall `P {ξ | shortfallThreshold f r D x ≤ f x ξ}`. -/
noncomputable def shortfallProb {X Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (f : X → Ξ → ℝ) {N : ℕ} (r : Fin N) (D : Fin N → Ξ) (x : X) : ℝ :=
  P.real { ξ | shortfallThreshold f r D x ≤ f x ξ }

/-- Definitional unfolding of `shortfallProb`. -/
lemma shortfallProb_def {X Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (f : X → Ξ → ℝ) {N : ℕ} (r : Fin N) (D : Fin N → Ξ) (x : X) :
    shortfallProb P f r D x = P.real { ξ | shortfallThreshold f r D x ≤ f x ξ } := by rfl

@[simp, grind =]
lemma shortfallProb_apply {X Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (f : X → Ξ → ℝ) {N : ℕ} (r : Fin N) (D : Fin N → Ξ) (x : X) :
    shortfallProb P f r D x = P.real { ξ | shortfallThreshold f r D x ≤ f x ξ } := by rfl

/-- Out-of-sample Probability of Shortfall is nonnegative. -/
theorem shortfallProb_nonneg {X Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (f : X → Ξ → ℝ) {N : ℕ} (r : Fin N) (D : Fin N → Ξ) (x : X) :
    0 ≤ shortfallProb P f r D x :=
  measureReal_nonneg

/-- Out-of-sample Probability of Shortfall is at most `1` for any probability measure `P`. -/
theorem shortfallProb_le_one {X Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    [IsProbabilityMeasure P] (f : X → Ξ → ℝ) {N : ℕ} (r : Fin N) (D : Fin N → Ξ) (x : X) :
    shortfallProb P f r D x ≤ 1 :=
  measureReal_le_one

/-- Ramponi–Campi non-tie condition on `(d + 2)`-tuples: for `P^(d + 2)`-almost every multisample
`D' : Fin (d + 2) → Ξ`, there is no decision `x ∈ Xset` at which all `d + 2` sampled values
`f x (D' i)` coincide. -/
def HasNoSimultaneousSampleTie {X Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (Xset : Set X) (f : X → Ξ → ℝ) (d : ℕ) : Prop :=
  ∀ᵐ D' ∂(Measure.pi fun _ : Fin (d + 2) ↦ P),
    ¬ ∃ x ∈ Xset, ∃ l : ℝ, ∀ i : Fin (d + 2), f x (D' i) = l

/-- Definitional unfolding of `HasNoSimultaneousSampleTie`. -/
lemma hasNoSimultaneousSampleTie_def {X Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (Xset : Set X) (f : X → Ξ → ℝ) (d : ℕ) :
    HasNoSimultaneousSampleTie P Xset f d =
      (∀ᵐ D' ∂(Measure.pi fun _ : Fin (d + 2) ↦ P),
        ¬ ∃ x ∈ Xset, ∃ l : ℝ, ∀ i : Fin (d + 2), f x (D' i) = l) := by rfl

@[simp, grind =]
lemma hasNoSimultaneousSampleTie_iff {X Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    {Xset : Set X} {f : X → Ξ → ℝ} {d : ℕ} :
    HasNoSimultaneousSampleTie P Xset f d ↔
      ∀ᵐ D' ∂(Measure.pi fun _ : Fin (d + 2) ↦ P),
        ¬ ∃ x ∈ Xset, ∃ l : ℝ, ∀ i : Fin (d + 2), f x (D' i) = l := by
  exact Iff.rfl

end Definitions

/-! ### 2. Variational representation, permutation invariance, regularity, and measurability -/

section Regularity

/-- Representation of `empiricalTopSum m v` as the maximum of `m`-subset sums for `m ≤ N`. -/
theorem empiricalTopSum_eq_sup'_powersetCard {N m : ℕ} (hmN : m ≤ N) (v : Fin N → ℝ) :
    empiricalTopSum m v =
      ((Finset.univ : Finset (Fin N)).powersetCard m).sup'
        (Finset.powersetCard_nonempty.mpr (by simpa using hmN))
        (fun S ↦ ∑ i ∈ S, v i) := by
  have hne : ((Finset.univ : Finset (Fin N)).powersetCard m).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hmN)
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort v
    let F : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.val < m
    have hF_card : F.card = m := by
      have hbij : F = (Finset.univ : Finset (Fin m)).map (Fin.castLEOrderEmb hmN).toEmbedding := by
        ext i
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          RelEmbedding.coe_toEmbedding, Fin.castLEOrderEmb_apply]
        exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    let S : Finset (Fin N) := F.image σ
    have hS_mem : S ∈ (Finset.univ : Finset (Fin N)).powersetCard m := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ σ.injective, hF_card]⟩
    have hsum : empiricalTopSum m v = ∑ i ∈ S, v i := by
      rw [empiricalTopSum_apply, TauCeti.prefixSum_def,
        Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact congrFun hσ i
    rw [hsum]
    exact Finset.le_sup' (fun S : Finset (Fin N) ↦ ∑ i ∈ S, v i) hS_mem
  · refine Finset.sup'_le hne _ fun S hS ↦ ?_
    rw [Finset.mem_powersetCard] at hS
    rw [empiricalTopSum_apply, ← hS.2]
    exact TauCeti.sum_le_prefixSum_decSort v S

/-- Representation of `empiricalCVaR m v` as the maximum of `m`-subset averages for `m ≤ N`. -/
theorem empiricalCVaR_eq_sup'_powersetCard {N m : ℕ} (hmN : m ≤ N) (v : Fin N → ℝ) :
    empiricalCVaR m v =
      ((Finset.univ : Finset (Fin N)).powersetCard m).sup'
        (Finset.powersetCard_nonempty.mpr (by simpa using hmN))
        (fun S ↦ (1 / (m : ℝ)) * ∑ i ∈ S, v i) := by
  have hne : ((Finset.univ : Finset (Fin N)).powersetCard m).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hmN)
  rw [empiricalCVaR_apply, empiricalTopSum_eq_sup'_powersetCard hmN v]
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hS_eq⟩ := Finset.exists_mem_eq_sup' hne (fun S ↦ ∑ i ∈ S, v i)
    rw [hS_eq]
    exact Finset.le_sup' (fun S ↦ (1 / (m : ℝ)) * ∑ i ∈ S, v i) hS
  · refine Finset.sup'_le hne _ fun S hS ↦ ?_
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun S ↦ ∑ i ∈ S, v i) hS) (by positivity)

/-- Permutation invariance of `empiricalCVaR`. -/
theorem empiricalCVaR_comp_perm {N : ℕ} (m : ℕ) (v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    empiricalCVaR m (v ∘ σ) = empiricalCVaR m v := by
  rw [empiricalCVaR_apply, empiricalCVaR_apply, empiricalTopSum_apply, empiricalTopSum_apply,
    TauCeti.decSort_comp_perm]

/-- Permutation invariance of `IsEmpiricalCVaRUniqueMinimizer`. -/
theorem isEmpiricalCVaRUniqueMinimizer_comp_perm_iff {X Ξ : Type*} (Xset : Set X)
    (f : X → Ξ → ℝ) {N : ℕ} (m : ℕ) (D : Fin N → Ξ) (σ : Equiv.Perm (Fin N)) (xStar : X) :
    IsEmpiricalCVaRUniqueMinimizer Xset f m (D ∘ σ) xStar ↔
      IsEmpiricalCVaRUniqueMinimizer Xset f m D xStar := by
  simp only [isEmpiricalCVaRUniqueMinimizer_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ imp_congr_right fun _ ↦ ?_
  rw [show (fun i ↦ f xStar ((D ∘ σ) i)) = (fun i ↦ f xStar (D i)) ∘ σ from rfl,
    show (fun i ↦ f y ((D ∘ σ) i)) = (fun i ↦ f y (D i)) ∘ σ from rfl,
    empiricalCVaR_comp_perm, empiricalCVaR_comp_perm]

/-- Permutation invariance of `empiricalCVaRSolution`. -/
theorem empiricalCVaRSolution_comp_perm {X Ξ : Type*} [Nonempty X] (Xset : Set X)
    (f : X → Ξ → ℝ) {N : ℕ} (m : ℕ) (D : Fin N → Ξ) (σ : Equiv.Perm (Fin N)) :
    empiricalCVaRSolution Xset f m (D ∘ σ) = empiricalCVaRSolution Xset f m D := by
  by_cases h : ∃ x, IsEmpiricalCVaRUniqueMinimizer Xset f m D x
  · obtain ⟨xStar, hxStar⟩ := h
    have hxσ : IsEmpiricalCVaRUniqueMinimizer Xset f m (D ∘ σ) xStar :=
      (isEmpiricalCVaRUniqueMinimizer_comp_perm_iff Xset f m D σ xStar).mpr hxStar
    rw [empiricalCVaRSolution_eq_of_isEmpiricalCVaRUniqueMinimizer hxσ,
      empiricalCVaRSolution_eq_of_isEmpiricalCVaRUniqueMinimizer hxStar]
  · have hσ : ¬ ∃ x, IsEmpiricalCVaRUniqueMinimizer Xset f m (D ∘ σ) x := by
      rintro ⟨x, hx⟩
      exact h ⟨x, (isEmpiricalCVaRUniqueMinimizer_comp_perm_iff Xset f m D σ x).mp hx⟩
    classical
    rw [empiricalCVaRSolution_def, empiricalCVaRSolution_def]
    split_ifs; rfl

/-- Permutation invariance of `shortfallThreshold`. -/
theorem shortfallThreshold_comp_perm {X Ξ : Type*} (f : X → Ξ → ℝ) {N : ℕ} (r : Fin N)
    (D : Fin N → Ξ) (σ : Equiv.Perm (Fin N)) (x : X) :
    shortfallThreshold f r (D ∘ σ) x = shortfallThreshold f r D x := by
  rw [shortfallThreshold_apply, shortfallThreshold_apply,
    show (fun i ↦ f x ((D ∘ σ) i)) = (fun i ↦ f x (D i)) ∘ σ from rfl,
    TauCeti.decSort_comp_perm]

private lemma convexOn_finset_sum {X ι : Type*} [AddCommMonoid X] [Module ℝ X]
    {Xset : Set X} (hX : Convex ℝ Xset) (s : Finset ι) {g : ι → X → ℝ}
    (hg : ∀ i ∈ s, ConvexOn ℝ Xset (g i)) :
    ConvexOn ℝ Xset (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hX
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_sum {X ι : Type*} [TopologicalSpace X] {Xset : Set X}
    (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, ContinuousOn (g i) Xset) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, g i x) Xset := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma convexOn_finset_sup' {X ι : Type*} [AddCommMonoid X] [Module ℝ X]
    {Xset : Set X} {s : Finset ι} (hs : s.Nonempty)
    {g : ι → X → ℝ} (hg : ∀ i ∈ s, ConvexOn ℝ Xset (g i)) :
    ConvexOn ℝ Xset (fun x ↦ s.sup' hs (fun i ↦ g i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hg a (Finset.mem_singleton_self a)
    · have hconv_a : ConvexOn ℝ Xset (g a) := hg a (Finset.mem_insert_self a s)
      have hconv_s : ConvexOn ℝ Xset (fun x ↦ s.sup' hs' (fun i ↦ g i x)) :=
        ih hs' fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have hsup : (fun x ↦ (insert a s).sup' (Finset.insert_nonempty a s) (fun i ↦ g i x)) =
          fun x ↦ max (g a x) (s.sup' hs' (fun i ↦ g i x)) := by
        funext x; exact Finset.sup'_insert hs' (fun i ↦ g i x)
      rw [hsup]
      exact hconv_a.sup hconv_s

private lemma continuousOn_finset_sup' {X ι : Type*} [TopologicalSpace X] {Xset : Set X}
    {s : Finset ι} (hs : s.Nonempty) {g : ι → X → ℝ}
    (hg : ∀ i ∈ s, ContinuousOn (g i) Xset) :
    ContinuousOn (fun x ↦ s.sup' hs (fun i ↦ g i x)) Xset := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hg a (Finset.mem_singleton_self a)
    · have hcont_a : ContinuousOn (g a) Xset := hg a (Finset.mem_insert_self a s)
      have hcont_s : ContinuousOn (fun x ↦ s.sup' hs' (fun i ↦ g i x)) Xset :=
        ih hs' fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have hsup : (fun x ↦ (insert a s).sup' (Finset.insert_nonempty a s) (fun i ↦ g i x)) =
          fun x ↦ max (g a x) (s.sup' hs' (fun i ↦ g i x)) := by
        funext x; exact Finset.sup'_insert hs' (fun i ↦ g i x)
      rw [hsup]
      exact hcont_a.sup hcont_s

private lemma measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Measurable (g i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ g i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hg a (Finset.mem_singleton_self a)
    · have hmeas_a : Measurable (g a) := hg a (Finset.mem_insert_self a s)
      have hmeas_s : Measurable (fun ω ↦ s.sup' hs' (fun i ↦ g i ω)) :=
        ih hs' fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have hsup : (fun ω ↦ (insert a s).sup' (Finset.insert_nonempty a s) (fun i ↦ g i ω)) =
          fun ω ↦ max (g a ω) (s.sup' hs' (fun i ↦ g i ω)) := by
        funext ω; exact Finset.sup'_insert hs' (fun i ↦ g i ω)
      rw [hsup]
      exact hmeas_a.max hmeas_s

/-- Convexity of empirical CVaR in the decision variable `x` on a convex domain `Xset`. -/
theorem empiricalCVaR_convexOn {X Ξ : Type*} [AddCommMonoid X] [Module ℝ X]
    {Xset : Set X} (hX : Convex ℝ Xset) {f : X → Ξ → ℝ}
    (hf_convex : ∀ ξ, ConvexOn ℝ Xset (fun x ↦ f x ξ)) {N m : ℕ} (hmN : m ≤ N)
    (D : Fin N → Ξ) :
    ConvexOn ℝ Xset (fun x ↦ empiricalCVaR m (fun i ↦ f x (D i))) := by
  have heq : (fun x ↦ empiricalCVaR m (fun i ↦ f x (D i))) =
      fun x ↦ ((Finset.univ : Finset (Fin N)).powersetCard m).sup'
        (Finset.powersetCard_nonempty.mpr (by simpa using hmN))
        (fun S ↦ (1 / (m : ℝ)) * ∑ i ∈ S, f x (D i)) := by
    funext x; exact empiricalCVaR_eq_sup'_powersetCard hmN (fun i ↦ f x (D i))
  rw [heq]
  refine convexOn_finset_sup' _ fun S _ ↦ ?_
  have hsum : ConvexOn ℝ Xset (fun x ↦ ∑ i ∈ S, f x (D i)) :=
    convexOn_finset_sum hX S fun i _ ↦ hf_convex (D i)
  simpa only [smul_eq_mul] using hsum.smul (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))

/-- Continuity of empirical CVaR in the decision variable `x` on `Xset`. -/
theorem empiricalCVaR_continuousOn {X Ξ : Type*} [TopologicalSpace X]
    {Xset : Set X} {f : X → Ξ → ℝ}
    (hf_cont : ∀ ξ, ContinuousOn (fun x ↦ f x ξ) Xset) {N m : ℕ} (hmN : m ≤ N)
    (D : Fin N → Ξ) :
    ContinuousOn (fun x ↦ empiricalCVaR m (fun i ↦ f x (D i))) Xset := by
  have heq : (fun x ↦ empiricalCVaR m (fun i ↦ f x (D i))) =
      fun x ↦ ((Finset.univ : Finset (Fin N)).powersetCard m).sup'
        (Finset.powersetCard_nonempty.mpr (by simpa using hmN))
        (fun S ↦ (1 / (m : ℝ)) * ∑ i ∈ S, f x (D i)) := by
    funext x; exact empiricalCVaR_eq_sup'_powersetCard hmN (fun i ↦ f x (D i))
  rw [heq]
  refine continuousOn_finset_sup' _ fun S _ ↦ ?_
  exact continuousOn_const.mul (continuousOn_finset_sum S fun i _ ↦ hf_cont (D i))

/-- Measurability of `D ↦ empiricalCVaR m (fun i ↦ f x (D i))` for fixed `x ∈ Xset`. -/
theorem measurable_empiricalCVaR {X Ξ : Type*} [MeasurableSpace Ξ]
    {Xset : Set X} {f : X → Ξ → ℝ} (hf_meas : ∀ x ∈ Xset, Measurable (f x))
    {N m : ℕ} (hmN : m ≤ N) {x : X} (hx : x ∈ Xset) :
    Measurable (fun D : Fin N → Ξ ↦ empiricalCVaR m (fun i ↦ f x (D i))) := by
  have heq : (fun D : Fin N → Ξ ↦ empiricalCVaR m (fun i ↦ f x (D i))) =
      fun D ↦ ((Finset.univ : Finset (Fin N)).powersetCard m).sup'
        (Finset.powersetCard_nonempty.mpr (by simpa using hmN))
        (fun S ↦ (1 / (m : ℝ)) * ∑ i ∈ S, f x (D i)) := by
    funext D; exact empiricalCVaR_eq_sup'_powersetCard hmN (fun i ↦ f x (D i))
  rw [heq]
  refine measurable_finset_sup' _ fun S _ ↦ ?_
  exact measurable_const.mul (Finset.measurable_sum S fun i _ ↦
    (hf_meas x hx).comp (measurable_pi_apply i))

private lemma epigraph_isScenarioUniqueMinimizer_iff {X Ξ : Type*} (Xset : Set X)
    (f : X → Ξ → ℝ) {N m : ℕ} (D : Fin N → Ξ) (p : X × ℝ) :
    IsScenarioUniqueMinimizer (Xset ×ˢ (Set.univ : Set ℝ)) Prod.snd
        (fun (q : X × ℝ) (D' : Fin N → Ξ) ↦ empiricalCVaR m (fun i ↦ f q.1 (D' i)) - q.2)
        (fun _ : Fin 1 ↦ D) Finset.univ p ↔
      IsEmpiricalCVaRUniqueMinimizer Xset f m D p.1 ∧
        p.2 = empiricalCVaR m (fun i ↦ f p.1 (D i)) := by
  rw [isScenarioUniqueMinimizer_iff, isEmpiricalCVaRUniqueMinimizer_iff]
  simp only [mem_scenarioFeasibleSet_iff, Set.mem_prod, Set.mem_univ, and_true,
    Finset.mem_univ, forall_const, sub_nonpos]
  constructor
  · rintro ⟨⟨hx, hle⟩, hstrict⟩
    have hpeq : p.2 = empiricalCVaR m (fun i ↦ f p.1 (D i)) := by
      by_contra hne
      have hlt : empiricalCVaR m (fun i ↦ f p.1 (D i)) < p.2 := lt_of_le_of_ne hle (Ne.symm hne)
      have hq : (p.1, empiricalCVaR m (fun i ↦ f p.1 (D i))) ≠ p := fun heq ↦
        hne (congrArg Prod.snd heq).symm
      exact hlt.not_gt (hstrict (p.1, empiricalCVaR m (fun i ↦ f p.1 (D i))) ⟨hx, le_rfl⟩ hq)
    refine ⟨⟨hx, fun y hy hyne ↦ ?_⟩, hpeq⟩
    have hq : (y, empiricalCVaR m (fun i ↦ f y (D i))) ≠ p := fun heq ↦
      hyne (congrArg Prod.fst heq)
    simpa [hpeq] using hstrict (y, empiricalCVaR m (fun i ↦ f y (D i))) ⟨hy, le_rfl⟩ hq
  · rintro ⟨⟨hx, hstrict⟩, hpeq⟩
    refine ⟨⟨hx, hpeq.ge⟩, fun q ⟨hqx, hqle⟩ hqne ↦ ?_⟩
    by_cases hfst : q.1 = p.1
    · have hsnd : q.2 ≠ p.2 := fun hs ↦ hqne (Prod.ext hfst hs)
      rw [hfst, ← hpeq] at hqle
      exact lt_of_le_of_ne hqle hsnd.symm
    · exact lt_of_lt_of_le (hpeq ▸ hstrict q.1 hqx hfst) hqle

private lemma epigraph_convexOn {X Ξ : Type*} [AddCommMonoid X] [Module ℝ X]
    {Xset : Set X} (hX_convex : Convex ℝ Xset) {f : X → Ξ → ℝ}
    (hf_convex : ∀ ξ, ConvexOn ℝ Xset (fun x ↦ f x ξ)) {N m : ℕ} (hmN : m ≤ N)
    (D' : Fin N → Ξ) :
    ConvexOn ℝ (Xset ×ˢ (Set.univ : Set ℝ))
      (fun q : X × ℝ ↦ empiricalCVaR m (fun i ↦ f q.1 (D' i)) - q.2) := by
  refine ⟨hX_convex.prod convex_univ, fun p hp q hq a b ha hb hab ↦ ?_⟩
  have hc := (empiricalCVaR_convexOn hX_convex hf_convex hmN D').2 hp.1 hq.1 ha hb hab
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hc ⊢
  linarith

/-- Measurability of the unique-minimizer existence event for the empirical CVaR program. -/
theorem measurableSet_exists_isEmpiricalCVaRUniqueMinimizer {X Ξ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace Ξ]
    {Xset : Set X} (hX_convex : Convex ℝ Xset) (hX_closed : IsClosed Xset)
    {f : X → Ξ → ℝ} (hf_convex : ∀ ξ, ConvexOn ℝ Xset (fun x ↦ f x ξ))
    (hf_cont : ∀ ξ, ContinuousOn (fun x ↦ f x ξ) Xset)
    (hf_meas : ∀ x ∈ Xset, Measurable (f x)) {N m : ℕ} (hmN : m ≤ N) :
    MeasurableSet {D : Fin N → Ξ | ∃ x, IsEmpiricalCVaRUniqueMinimizer Xset f m D x} := by
  let g : (X × ℝ) → (Fin N → Ξ) → ℝ :=
    fun q D' ↦ empiricalCVaR m (fun i ↦ f q.1 (D' i)) - q.2
  have hX'_convex : Convex ℝ (Xset ×ˢ (Set.univ : Set ℝ)) := hX_convex.prod convex_univ
  have hX'_closed : IsClosed (Xset ×ˢ (Set.univ : Set ℝ)) := hX_closed.prod isClosed_univ
  have hJ_convex : ConvexOn ℝ (Xset ×ˢ (Set.univ : Set ℝ)) (Prod.snd : X × ℝ → ℝ) :=
    (LinearMap.snd ℝ X ℝ).convexOn hX'_convex
  have hJ_cont : ContinuousOn (Prod.snd : X × ℝ → ℝ) (Xset ×ˢ (Set.univ : Set ℝ)) :=
    continuous_snd.continuousOn
  have hg_convex : ∀ D' : Fin N → Ξ, ConvexOn ℝ (Xset ×ˢ (Set.univ : Set ℝ)) (fun q ↦ g q D') :=
    fun D' ↦ epigraph_convexOn hX_convex hf_convex hmN D'
  have hg_cont : ∀ D' : Fin N → Ξ, ContinuousOn (fun q ↦ g q D') (Xset ×ˢ (Set.univ : Set ℝ)) :=
    fun D' ↦ ((empiricalCVaR_continuousOn hf_cont hmN D').comp continuous_fst.continuousOn
      (fun _ (hq : _ ∈ Xset ×ˢ (Set.univ : Set ℝ)) ↦ hq.1)).sub continuous_snd.continuousOn
  have hg_meas : ∀ q ∈ Xset ×ˢ (Set.univ : Set ℝ), Measurable (g q) :=
    fun q hq ↦ (measurable_empiricalCVaR hf_meas hmN hq.1).sub measurable_const
  have hU_epi := measurableSet_exists_isScenarioUniqueMinimizer_of_isClosed hX'_convex hX'_closed
    hJ_convex hJ_cont hg_convex hg_cont hg_meas isClosed_univ (Finset.univ : Finset (Fin 1))
  have hpre : {D : Fin N → Ξ | ∃ x, IsEmpiricalCVaRUniqueMinimizer Xset f m D x} =
      (fun D : Fin N → Ξ ↦ (fun _ : Fin 1 ↦ D)) ⁻¹'
        {DD : Fin 1 → (Fin N → Ξ) | ∃ p ∈ Set.univ,
          IsScenarioUniqueMinimizer (Xset ×ˢ (Set.univ : Set ℝ)) Prod.snd g DD Finset.univ p} := by
    ext D
    simp only [mem_ofPred_eq, mem_preimage, Set.mem_univ, true_and, g,
      epigraph_isScenarioUniqueMinimizer_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨(x, empiricalCVaR m (fun i ↦ f x (D i))), hx, rfl⟩,
      fun ⟨p, hp, _⟩ ↦ ⟨p.1, hp⟩⟩
  rw [hpre]
  exact hU_epi.preimage (Measurable.of_eval fun _ ↦ measurable_id)

/-- Borel measurability of the empirical CVaR optimal decision map `D ↦ empiricalCVaRSolution`. -/
theorem measurable_empiricalCVaRSolution {X Ξ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ξ]
    {Xset : Set X} (hX_convex : Convex ℝ Xset) (hX_closed : IsClosed Xset)
    {f : X → Ξ → ℝ} (hf_convex : ∀ ξ, ConvexOn ℝ Xset (fun x ↦ f x ξ))
    (hf_cont : ∀ ξ, ContinuousOn (fun x ↦ f x ξ) Xset)
    (hf_meas : ∀ x ∈ Xset, Measurable (f x)) {N m : ℕ} (hmN : m ≤ N) :
    Measurable (fun D : Fin N → Ξ ↦ empiricalCVaRSolution Xset f m D) := by
  let g : (X × ℝ) → (Fin N → Ξ) → ℝ :=
    fun q D' ↦ empiricalCVaR m (fun i ↦ f q.1 (D' i)) - q.2
  have hX'_convex : Convex ℝ (Xset ×ˢ (Set.univ : Set ℝ)) := hX_convex.prod convex_univ
  have hX'_closed : IsClosed (Xset ×ˢ (Set.univ : Set ℝ)) := hX_closed.prod isClosed_univ
  have hJ_convex : ConvexOn ℝ (Xset ×ˢ (Set.univ : Set ℝ)) (Prod.snd : X × ℝ → ℝ) :=
    (LinearMap.snd ℝ X ℝ).convexOn hX'_convex
  have hJ_cont : ContinuousOn (Prod.snd : X × ℝ → ℝ) (Xset ×ˢ (Set.univ : Set ℝ)) :=
    continuous_snd.continuousOn
  have hg_convex : ∀ D' : Fin N → Ξ, ConvexOn ℝ (Xset ×ˢ (Set.univ : Set ℝ)) (fun q ↦ g q D') :=
    fun D' ↦ epigraph_convexOn hX_convex hf_convex hmN D'
  have hg_cont : ∀ D' : Fin N → Ξ, ContinuousOn (fun q ↦ g q D') (Xset ×ˢ (Set.univ : Set ℝ)) :=
    fun D' ↦ ((empiricalCVaR_continuousOn hf_cont hmN D').comp continuous_fst.continuousOn
      (fun _ (hq : _ ∈ Xset ×ˢ (Set.univ : Set ℝ)) ↦ hq.1)).sub continuous_snd.continuousOn
  have hg_meas : ∀ q ∈ Xset ×ˢ (Set.univ : Set ℝ), Measurable (g q) :=
    fun q hq ↦ (measurable_empiricalCVaR hf_meas hmN hq.1).sub measurable_const
  have hsol_epi : Measurable fun D : Fin N → Ξ ↦
      (scenarioSolution (Xset ×ˢ (Set.univ : Set ℝ)) Prod.snd g (fun _ : Fin 1 ↦ D)
        Finset.univ).1 :=
    measurable_fst.comp
      ((measurable_scenarioSolution_of_convex hX'_convex hX'_closed hJ_convex hJ_cont hg_convex
        hg_cont hg_meas (Finset.univ : Finset (Fin 1))).comp
          (Measurable.of_eval fun _ ↦ measurable_id))
  have hU_meas := measurableSet_exists_isEmpiricalCVaRUniqueMinimizer hX_convex hX_closed
    hf_convex hf_cont hf_meas hmN
  classical
  have hfn : (fun D : Fin N → Ξ ↦ empiricalCVaRSolution Xset f m D) =
      fun D ↦ if D ∈ {D : Fin N → Ξ | ∃ x, IsEmpiricalCVaRUniqueMinimizer Xset f m D x} then
        (scenarioSolution (Xset ×ˢ (Set.univ : Set ℝ)) Prod.snd g (fun _ : Fin 1 ↦ D)
          Finset.univ).1
      else Classical.arbitrary X := by
    funext D
    split_ifs with hD
    · obtain ⟨x, hx⟩ := hD
      have hp : IsScenarioUniqueMinimizer (Xset ×ˢ (Set.univ : Set ℝ)) Prod.snd g
          (fun _ : Fin 1 ↦ D) Finset.univ (x, empiricalCVaR m (fun i ↦ f x (D i))) :=
        (epigraph_isScenarioUniqueMinimizer_iff Xset f D _).mpr ⟨hx, rfl⟩
      rw [empiricalCVaRSolution_eq_of_isEmpiricalCVaRUniqueMinimizer hx,
        scenarioSolution_eq_of_isScenarioUniqueMinimizer hp]
    · rw [empiricalCVaRSolution_def]
      exact dite_eq_right_iff.mpr fun h' ↦ absurd h' (by simpa using hD)
  rw [hfn]
  exact Measurable.ite hU_meas hsol_epi measurable_const

end Regularity

/-! ### 3. Unconditional zero-dimensional base case and sharpness counterexamples -/

section BaseAndSharpness

private lemma shortfallProb_eq_one_sub_cdf_of_nullSingleton {X Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) [IsProbabilityMeasure P] {f : X → Ξ → ℝ} (x : X)
    (hf : Measurable (f x)) (hatom : NullSingletonClass (P.map (f x))) {N : ℕ}
    (r : Fin N) (D : Fin N → Ξ) :
    shortfallProb P f r D x = 1 - cdf (P.map (f x)) (shortfallThreshold f r D x) := by
  let _ : IsProbabilityMeasure (P.map (f x)) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let t := shortfallThreshold f r D x
  have hpre : { ξ | t ≤ f x ξ } = (f x) ⁻¹' Set.Ici t := rfl
  rw [shortfallProb_apply, hpre, ← map_measureReal_apply_of_aemeasurable hf.aemeasurable
    measurableSet_Ici, ← Set.compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
    measureReal_congr (MeasureTheory.Iio_ae_eq_Iic (μ := P.map (f x))), ← cdf_eq_real]

/-- **Unconditional zero-dimensional base case (`d = 0`, `Subsingleton X`)**: when `X` is a
subsingleton (`d = 0`) and `f x₀` has an atomless pushforward law under `P`, the out-of-sample
Probability of Shortfall at threshold index `⟨m - 1, _⟩` (`1 ≤ m ≤ N`) has exact law
`betaMeasure m (N + 1 - m)` under `P^N`. -/
theorem shortfallProb_hasLaw_beta_of_subsingleton {X Ξ : Type*} [Nonempty X] [Subsingleton X]
    [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    {Xset : Set X} (hne : Xset.Nonempty) {f : X → Ξ → ℝ}
    (hf_meas : ∀ x ∈ Xset, Measurable (f x))
    (hatom : ∀ x ∈ Xset, NullSingletonClass (P.map (f x)))
    {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    HasLaw
      (fun D : Fin N → Ξ ↦
        shortfallProb P f ⟨m - 1, by omega⟩ D (empiricalCVaRSolution Xset f m D))
      (betaMeasure (m : ℝ) ((N + 1 - m : ℕ) : ℝ))
      (Measure.pi fun _ : Fin N ↦ P) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hsol : ∀ D : Fin N → Ξ, empiricalCVaRSolution Xset f m D = x₀ := fun _ ↦
    Subsingleton.elim _ _
  let μ : Measure ℝ := P.map (f x₀)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hf_meas x₀ hx₀).aemeasurable).mpr inferInstance
  let _ : NullSingletonClass μ := hatom x₀ hx₀
  have hunif : μ.map (cdf μ) = uniformMeasure 0 1 := by
    rw [Measure.cdf_map_eq_volume_restrict μ, uniformMeasure_eq_smul]
    norm_num
    exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  let U : Fin N → (Fin N → Ξ) → ℝ := fun j D ↦ cdf μ (f x₀ (D j))
  have hindD : iIndepFun (fun (j : Fin N) (D : Fin N → Ξ) ↦ D j)
      (Measure.pi fun _ : Fin N ↦ P) := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hindU : iIndepFun U (Measure.pi fun _ : Fin N ↦ P) :=
    hindD.comp (fun _ ↦ cdf μ ∘ f x₀)
      (fun _ ↦ (monotone_cdf μ).measurable.comp (hf_meas x₀ hx₀))
  have hlawU : ∀ j : Fin N, HasLaw (U j) (uniformMeasure 0 1)
      (Measure.pi fun _ : Fin N ↦ P) := fun j ↦ by
    have hj : HasLaw (fun D : Fin N → Ξ ↦ D j) P (Measure.pi fun _ : Fin N ↦ P) :=
      ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval (fun _ : Fin N ↦ P) j).map_eq⟩
    have hfx : HasLaw (f x₀) μ P := ⟨(hf_meas x₀ hx₀).aemeasurable, rfl⟩
    have hcdf : HasLaw (cdf μ) (uniformMeasure 0 1) μ :=
      ⟨(monotone_cdf μ).measurable.aemeasurable, hunif⟩
    exact (hcdf.comp hfx).comp hj
  let k : Fin N := ⟨N - m, by omega⟩
  have hord := hasLaw_orderStatistic_iid_uniformMeasure hindU hlawU k
  have hbeta := hord.one_sub_betaMeasure
  have ha : ((N : ℝ) - (k : ℝ)) = (m : ℝ) := by
    dsimp [k]; rw [Nat.cast_sub hmN]; ring
  have hb : ((k : ℝ) + 1) = ((N + 1 - m : ℕ) : ℝ) := by
    dsimp [k]
    have hnat : N + 1 - m = N - m + 1 := by omega
    rw [hnat, Nat.cast_add, Nat.cast_sub hmN, Nat.cast_one]
  rw [ha, hb] at hbeta
  have hfn : (fun D : Fin N → Ξ ↦
      shortfallProb P f ⟨m - 1, by omega⟩ D (empiricalCVaRSolution Xset f m D)) =
      fun D : Fin N → Ξ ↦ 1 - TauCeti.orderStatistic k (fun j ↦ U j D) := by
    ext D
    rw [hsol D, shortfallProb_eq_one_sub_cdf_of_nullSingleton P x₀ (hf_meas x₀ hx₀) (hatom x₀ hx₀)]
    congr 1
    rw [shortfallThreshold_apply, TauCeti.decSort_def, TauCeti.incSort_def]
    have hrev : Fin.rev (⟨m - 1, by omega⟩ : Fin N) = k := by
      ext; simp [k]; omega
    rw [Function.comp_apply, Function.comp_apply, hrev,
      ← TauCeti.orderStatistic_def k (fun j ↦ f x₀ (D j))]
    exact (TauCeti.orderStatistic_comp_of_monotone (cdf μ) (monotone_cdf μ) k
      (fun j ↦ f x₀ (D j))).symm
  rwa [hfn]

/-- **Sharpness of atomlessness (Dirac point-mass counterexample)**: if `P = Measure.dirac ξ₀` is
purely atomic, `shortfallProb` is almost surely `1` and therefore does **not** follow
`betaMeasure m (N + 1 - m)` for any `1 ≤ m ≤ N`. -/
theorem not_shortfallProb_hasLaw_beta_of_dirac {X Ξ : Type*} [Nonempty X]
    [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ] (ξ₀ : Ξ) (Xset : Set X) (f : X → Ξ → ℝ)
    {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ¬ HasLaw
      (fun D : Fin N → Ξ ↦
        shortfallProb (Measure.dirac ξ₀) f ⟨m - 1, by omega⟩ D (empiricalCVaRSolution Xset f m D))
      (betaMeasure (m : ℝ) ((N + 1 - m : ℕ) : ℝ))
      (Measure.pi fun _ : Fin N ↦ Measure.dirac ξ₀) := by
  intro hlaw
  let D₀ : Fin N → Ξ := fun _ ↦ ξ₀
  let x₀ : X := empiricalCVaRSolution Xset f m D₀
  let S : Set (Fin N → Ξ) :=
    { D | shortfallProb (Measure.dirac ξ₀) f ⟨m - 1, by omega⟩ D
      (empiricalCVaRSolution Xset f m D) ≤ 1 / 2 }
  have hval : shortfallProb (Measure.dirac ξ₀) f ⟨m - 1, by omega⟩ D₀ x₀ = 1 := by
    rw [shortfallProb_apply, shortfallThreshold_apply]
    obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun i : Fin N ↦ f x₀ (D₀ i))
    have hthresh : TauCeti.decSort (fun i : Fin N ↦ f x₀ (D₀ i)) ⟨m - 1, by omega⟩ = f x₀ ξ₀ := by
      rw [hσ]; rfl
    rw [hthresh]
    have hmem : ξ₀ ∈ { ξ | f x₀ ξ₀ ≤ f x₀ ξ } := by simp [mem_ofPred_eq]
    have hset : (Measure.dirac ξ₀) { ξ | f x₀ ξ₀ ≤ f x₀ ξ } = 1 :=
      Measure.dirac_apply_of_mem hmem
    rw [Measure.real, hset, ENNReal.toReal_one]
  have hD₀_not : D₀ ∉ S := by
    intro hmem
    rw [mem_ofPred_eq] at hmem
    change shortfallProb (Measure.dirac ξ₀) f ⟨m - 1, by omega⟩ D₀ x₀ ≤ 1 / 2 at hmem
    linarith [hval]
  have hsub : S ⊆ (Set.univ.pi fun _ : Fin N ↦ ({ξ₀} : Set Ξ))ᶜ := by
    intro D hDS hpi
    have hEq : D = D₀ := by
      ext i
      exact Set.mem_singleton_iff.mp (hpi i (Set.mem_univ i))
    exact hD₀_not (hEq ▸ hDS)
  have hpi_one : (Measure.pi fun _ : Fin N ↦ Measure.dirac ξ₀)
      (Set.univ.pi fun _ : Fin N ↦ ({ξ₀} : Set Ξ)) = 1 := by
    rw [Measure.pi_pi]
    simp
  have hpi_compl : (Measure.pi fun _ : Fin N ↦ Measure.dirac ξ₀)
      (Set.univ.pi fun _ : Fin N ↦ ({ξ₀} : Set Ξ))ᶜ = 0 := by
    have hm_pi : MeasurableSet (Set.univ.pi fun _ : Fin N ↦ ({ξ₀} : Set Ξ)) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton ξ₀
    have hadd := measure_add_measure_compl (μ := Measure.pi fun _ : Fin N ↦ Measure.dirac ξ₀) hm_pi
    rw [hpi_one, measure_univ] at hadd
    exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hadd)
  have hS_zero : (Measure.pi fun _ : Fin N ↦ Measure.dirac ξ₀) S = 0 :=
    nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq hpi_compl)
  have hlhs : (Measure.pi fun _ : Fin N ↦ Measure.dirac ξ₀).real S = 0 := by
    rw [Measure.real, hS_zero, ENNReal.toReal_zero]
  have ha : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hb : (0 : ℝ) < ((N + 1 - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprob_half : (Measure.pi fun _ : Fin N ↦ Measure.dirac ξ₀).real S =
      (betaMeasure (m : ℝ) ((N + 1 - m : ℕ) : ℝ)).real (Set.Iic (1 / 2 : ℝ)) :=
    hlaw.measureReal_eq (p := fun u : ℝ ↦ u ≤ 1 / 2) measurableSet_Iic
  have hrhs_pos : 0 < (betaMeasure (m : ℝ) ((N + 1 - m : ℕ) : ℝ)).real (Set.Iic (1 / 2 : ℝ)) := by
    rw [measureReal_Iic_betaMeasure ha hb, TauCeti.regularizedIncompleteBeta_pos_iff ha hb]
    norm_num
  linarith [hlhs.symm.trans hprob_half]

/-- **Sharpness of pushforward atomlessness (constant-cost counterexample)**: even on an atomless
probability space `(ℝ, uniformMeasure 0 1)`, if `f x ξ = c` is constant in `ξ` (violating both
pushforward atomlessness `NullSingletonClass (P.map (f x))` and `HasNoSimultaneousSampleTie`),
`shortfallProb` is identically `1` and does **not** follow `betaMeasure 1 1`. -/
theorem not_shortfallProb_hasLaw_beta_of_const (c : ℝ) :
    let P : Measure ℝ := uniformMeasure 0 1
    let f : Unit → ℝ → ℝ := fun _ _ ↦ c
    ¬ HasLaw
      (fun D : Fin 1 → ℝ ↦
        shortfallProb P f ⟨0, Nat.zero_lt_one⟩ D (empiricalCVaRSolution Set.univ f 1 D))
      (betaMeasure 1 1)
      (Measure.pi fun _ : Fin 1 ↦ P) := by
  intro P f hlaw
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_uniformMeasure zero_lt_one
  have hval : ∀ D : Fin 1 → ℝ,
      shortfallProb P f ⟨0, Nat.zero_lt_one⟩ D (empiricalCVaRSolution Set.univ f 1 D) = 1 := by
    intro D
    rw [shortfallProb_apply, shortfallThreshold_apply]
    obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun i : Fin 1 ↦ f () (D i))
    have hthresh : TauCeti.decSort (fun i : Fin 1 ↦ f () (D i)) ⟨0, Nat.zero_lt_one⟩ = c := by
      rw [hσ]; rfl
    have hext : (fun i : Fin 1 ↦ f (empiricalCVaRSolution Set.univ f 1 D) (D i)) =
        (fun i : Fin 1 ↦ f () (D i)) := rfl
    rw [hext, hthresh]
    have hset : { ξ : ℝ | c ≤ f (empiricalCVaRSolution Set.univ f 1 D) ξ } = Set.univ := by
      ext ξ; simp [f]
    rw [hset, probReal_univ]
  have hprob_half : (Measure.pi fun _ : Fin 1 ↦ P).real
      { D : Fin 1 → ℝ | shortfallProb P f ⟨0, Nat.zero_lt_one⟩ D
        (empiricalCVaRSolution Set.univ f 1 D) ≤ 1 / 2 } =
      (betaMeasure 1 1).real (Set.Iic (1 / 2 : ℝ)) :=
    hlaw.measureReal_eq (p := fun u : ℝ ↦ u ≤ 1 / 2) measurableSet_Iic
  have hlhs : (Measure.pi fun _ : Fin 1 ↦ P).real
      { D : Fin 1 → ℝ | shortfallProb P f ⟨0, Nat.zero_lt_one⟩ D
        (empiricalCVaRSolution Set.univ f 1 D) ≤ 1 / 2 } = 0 := by
    have hempty : { D : Fin 1 → ℝ | shortfallProb P f ⟨0, Nat.zero_lt_one⟩ D
        (empiricalCVaRSolution Set.univ f 1 D) ≤ 1 / 2 } = ∅ := by
      ext D; simp only [mem_ofPred_eq, hval D, Set.mem_empty_iff_false, iff_false]; norm_num
    rw [hempty, measureReal_empty]
  have hrhs : (betaMeasure 1 1).real (Set.Iic (1 / 2 : ℝ)) = 1 / 2 := by
    rw [measureReal_Iic_betaMeasure zero_lt_one zero_lt_one,
      ← cdf_betaMeasure_eq zero_lt_one zero_lt_one,
      cdf_betaMeasure_one_right zero_lt_one ⟨by norm_num, by norm_num⟩, Real.rpow_one]
  linarith [hlhs.symm.trans hprob_half |>.trans hrhs]

end BaseAndSharpness

end ChanceConstrained
