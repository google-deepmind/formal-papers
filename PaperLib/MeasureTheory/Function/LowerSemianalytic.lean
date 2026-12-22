/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Defs
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.MeasureTheory.Constructions.SuslinSpace

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PaperLib.SetTheory.Descriptive.UniversalProjective
import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.MeasureTheory.MeasurableSpace.Analytic
import TauCeti.Topology.Instances.NatNat

/-!
# Lower Semianalytic Functions, Infimal Projections, and Kernel Integration

This module develops the theory of real-valued lower semianalytic functions on topological and
Suslin/Polish Borel spaces, following Bertsekas and Shreve (*Stochastic Optimal Control*,
Chapter 7). All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Lower semianalytic functions and algebraic/order stability**:
   `MeasureTheory.IsLowerSemianalytic` (`AnalyticSet {x | f x < a}` for every `a : ℝ`),
   equivalence with analytic closed sublevel sets `{x | f x ≤ a}` on Hausdorff spaces and rational
   thresholds, inclusion of constants, Borel measurable functions, lower and upper semicontinuous
   functions on Suslin spaces, negative indicators of analytic sets, Lusin universal
   null-measurability and finite-measure integrability of bounded lower semianalytic functions, and
   closure under addition, nonnegative scaling, continuous pullback, binary `min`/`max`, countable
   `iInf`/`iSup`, and pointwise sequential limits (`MeasureTheory.IsLowerSemianalytic.of_tendsto`).
2. **Infimal projection of lower semianalytic functions**: unconstrained infimal projection
   `⨅ y, f (x, y)` and correspondence infimal projection
   `x ↦ sInf ((fun y ↦ f (x, y)) '' Φ x)` whenever `SetValuedMap.graph Φ` is analytic (in
   particular Borel on Polish Borel spaces).
3. **Analytic set kernel measures and kernel integration**: Bertsekas–Shreve's theorem that for
   every finite kernel `κ : ProbabilityTheory.Kernel Y Z` from a Suslin Borel space `Y` to a
   Hausdorff space `Z` with measurable open sets, `{y | r < κ y A}` is analytic for every analytic
   `A : Set Z` and `r : ℝ≥0∞`, `y ↦ -((κ y A).toReal)` is lower semianalytic, and
   `y ↦ ∫ z, f z ∂(κ y)` is lower semianalytic for bounded (and more generally integrable) lower
   semianalytic `f : Z → ℝ`.
4. **Separating examples on `ℝ` and `{0, 1} ^ (ℕ → ℕ)`**: non-continuous Borel lower semianalytic
   indicators (`-1_{(0, 1)}` and `-1_{[0, 1)}`), existence of a bounded non-Borel lower
   semianalytic function on `ℝ`, failure of negation to preserve lower semianalyticity on `ℝ`, and
   failure of constant functions to be lower semianalytic on non-Suslin compact Hausdorff spaces.

## Main definitions

- `MeasureTheory.IsLowerSemianalytic`: a function `f : X → ℝ` is lower semianalytic if every strict
  sublevel set `{x | f x < a}` is analytic in `X`.

## Main results

- `MeasureTheory.isLowerSemianalytic_iff_forall_analyticSet_le`,
  `MeasureTheory.isLowerSemianalytic_iff_rat`: closed-sublevel and rational-threshold
  characterizations of lower semianalytic functions.
- `MeasureTheory.Measurable.isLowerSemianalytic`, `LowerSemicontinuous.isLowerSemianalytic`,
  `UpperSemicontinuous.isLowerSemianalytic`, `Continuous.isLowerSemianalytic`,
  `MeasureTheory.isLowerSemianalytic_neg_indicator_iff`,
  `MeasureTheory.isLowerSemianalytic_indicator_iff`: inclusion of Borel, semicontinuous, and
  indicator functions.
- `MeasureTheory.IsLowerSemianalytic.nullMeasurable`,
  `MeasureTheory.IsLowerSemianalytic.aemeasurable`,
  `MeasureTheory.IsLowerSemianalytic.aestronglyMeasurable`,
  `MeasureTheory.IsLowerSemianalytic.integrable_of_bdd`: Lusin universal null-measurability and
  finite-measure Bochner integrability.
- `MeasureTheory.IsLowerSemianalytic.comp_continuous`, `MeasureTheory.IsLowerSemianalytic.add`,
  `MeasureTheory.IsLowerSemianalytic.const_mul`, `MeasureTheory.IsLowerSemianalytic.iInf`,
  `MeasureTheory.IsLowerSemianalytic.iSup`, `MeasureTheory.IsLowerSemianalytic.of_tendsto`:
  algebraic, lattice, pullback, and pointwise-limit closure.
- `MeasureTheory.isLowerSemianalytic_iInf_snd`,
  `MeasureTheory.isLowerSemianalytic_sInf_image_of_analyticSet_graph`,
  `MeasureTheory.isLowerSemianalytic_sInf_image`: infimal projection theorems.
- `MeasureTheory.analyticSet_lt_kernel_apply`,
  `MeasureTheory.isLowerSemianalytic_neg_kernel_toReal_apply`,
  `MeasureTheory.isLowerSemianalytic_integral_kernel_of_bdd`,
  `MeasureTheory.isLowerSemianalytic_integral_kernel`: analytic set kernel evaluation and kernel
  integration theorems (Bertsekas–Shreve Proposition 7.46).
- `MeasureTheory.exists_isLowerSemianalytic_not_measurable_real`,
  `MeasureTheory.exists_isLowerSemianalytic_not_neg_real`,
  `MeasureTheory.not_isLowerSemianalytic_const_cantor_baire`: non-Borel, negation-failure, and
  non-Suslin counterexamples.

## References

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
  Mathematics in Science and Engineering **139**, Academic Press, New York, 1978,
  `ISBN 0-12-093260-1`, `Zbl 0471.93002`, Chapter 7 (Proposition 7.46).
- S. E. Shreve and D. P. Bertsekas, *Alternative Theoretical Frameworks for Finite Horizon
  Discrete-Time Stochastic Optimal Control*, SIAM J. Control Optim. **16** (1978), 953–978,
  `doi:10.1137/0316065`, `Zbl 0405.93044`.
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer-Verlag, New York, 1995, `doi:10.1007/978-1-4612-4190-4`, `ISBN 0-387-94374-9`,
  `MR1321597`.
- S. M. Srivastava, *A Course on Borel Sets*, Graduate Texts in Mathematics **180**,
  Springer-Verlag, New York, 1998, `doi:10.1007/b98956`.
- V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`, `ISBN 978-3-540-34513-8`.
* Erhan Bayraktar, Ali D. Kara, *Infinite Horizon Average Cost Optimality Criteria for
  Mean-Field Control*, arXiv:2309.11744 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ENNReal

noncomputable section

namespace MeasureTheory

/-! ### Definition and Basic Characterizations -/

section Definition

variable {X : Type*} [TopologicalSpace X]

/-- A real-valued function $f : X \to \mathbb{R}$ on a topological space $X$ is *lower
semianalytic* if every strict sublevel set $\{x \in X \mid f(x) < a\}$ ($a \in \mathbb{R}$) is
an analytic subset of $X$. -/
@[expose] def IsLowerSemianalytic (f : X → ℝ) : Prop :=
  ∀ a : ℝ, AnalyticSet {x | f x < a}

/-- Definitional unfolding of `MeasureTheory.IsLowerSemianalytic`. -/
lemma isLowerSemianalytic_def (f : X → ℝ) :
    IsLowerSemianalytic f = ∀ a : ℝ, AnalyticSet {x | f x < a} :=
  rfl

/-- Logical characterization of `MeasureTheory.IsLowerSemianalytic`. -/
@[simp, grind =]
lemma isLowerSemianalytic_iff {f : X → ℝ} :
    IsLowerSemianalytic f ↔ ∀ a : ℝ, AnalyticSet {x | f x < a} :=
  Iff.rfl

/-- Every strict sublevel set $\{x \in X \mid f(x) < a\}$ of a lower semianalytic function $f$ is
analytic. -/
lemma IsLowerSemianalytic.analyticSet_setOf_lt {f : X → ℝ} (hf : IsLowerSemianalytic f) (a : ℝ) :
    AnalyticSet {x | f x < a} :=
  hf a

/-- If a topological space $X$ admits a real-valued lower semianalytic function, then the full
space `Set.univ : Set X` is an analytic subset of $X$. -/
lemma IsLowerSemianalytic.analyticSet_univ {f : X → ℝ} (hf : IsLowerSemianalytic f) :
    AnalyticSet (Set.univ : Set X) := by
  have huniv : (Set.univ : Set X) = ⋃ n : ℕ, {x | f x < (n : ℝ)} := by
    ext x
    simpa using exists_nat_gt (f x)
  rw [huniv]
  exact AnalyticSet.iUnion fun n ↦ hf n

/-- Any Hausdorff space supporting a real-valued lower semianalytic function is a Suslin space. -/
lemma IsLowerSemianalytic.isSuslinSpace [T2Space X] {f : X → ℝ} (hf : IsLowerSemianalytic f) :
    IsSuslinSpace X :=
  ⟨hf.analyticSet_univ⟩

/-- In a Hausdorff space, every closed sublevel set $\{x \in X \mid f(x) \le a\}$ of a lower
semianalytic function $f$ is analytic. -/
lemma IsLowerSemianalytic.analyticSet_setOf_le [T2Space X] {f : X → ℝ}
    (hf : IsLowerSemianalytic f) (a : ℝ) :
    AnalyticSet {x | f x ≤ a} := by
  have hsub : {x | f x ≤ a} = ⋂ n : ℕ, {x | f x < a + 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hle n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hlt
      by_contra hgt
      push Not at hgt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      have hn' := hlt n
      linarith
  rw [hsub]
  exact AnalyticSet.iInter fun n ↦ hf _

/-- On a Hausdorff space, $f : X \to \mathbb{R}$ is lower semianalytic if and only if every closed
sublevel set $\{x \in X \mid f(x) \le a\}$ ($a \in \mathbb{R}$) is analytic. -/
theorem isLowerSemianalytic_iff_forall_analyticSet_le [T2Space X] {f : X → ℝ} :
    IsLowerSemianalytic f ↔ ∀ a : ℝ, AnalyticSet {x | f x ≤ a} := by
  refine ⟨fun hf ↦ hf.analyticSet_setOf_le, fun h a ↦ ?_⟩
  have hlt : {x | f x < a} = ⋃ n : ℕ, {x | f x ≤ a - 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [hlt]
  exact AnalyticSet.iUnion fun n ↦ h _

/-- A function $f : X \to \mathbb{R}$ is lower semianalytic if and only if its strict sublevel
sets $\{x \in X \mid f(x) < q\}$ are analytic for all rational thresholds $q \in \mathbb{Q}$. -/
theorem isLowerSemianalytic_iff_rat {f : X → ℝ} :
    IsLowerSemianalytic f ↔ ∀ q : ℚ, AnalyticSet {x | f x < (q : ℝ)} := by
  refine ⟨fun hf q ↦ hf q, fun h a ↦ ?_⟩
  have hlt : {x | f x < a} = ⋃ q : {q : ℚ // (q : ℝ) < a}, {x | f x < (q : ℝ)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists]
    constructor
    · intro hx
      obtain ⟨q, hfxq, hqa⟩ := exists_rat_btwn hx
      exact ⟨q, hqa, hfxq⟩
    · rintro ⟨q, hqa, hfxq⟩
      exact hfxq.trans hqa
  rw [hlt]
  exact AnalyticSet.iUnion fun q ↦ h q.val

end Definition

/-! ### Constructors, Borel Inclusion, and Universal Measurability -/

section ConstructorsAndMeasurability

variable {X : Type*} [TopologicalSpace X]

/-- If `Set.univ : Set X` is analytic, then every constant real-valued function on $X$ is lower
semianalytic. -/
lemma isLowerSemianalytic_const_of_analyticSet_univ (hX : AnalyticSet (Set.univ : Set X))
    (c : ℝ) : IsLowerSemianalytic (fun _ : X ↦ c) := by
  intro a
  by_cases hca : c < a
  · have huniv : {x : X | c < a} = Set.univ := eq_univ_of_forall fun _ ↦ hca
    rwa [huniv]
  · have hempty : {x : X | c < a} = ∅ := eq_empty_of_forall_notMem fun _ ↦ hca
    rw [hempty]
    exact analyticSet_empty

/-- Every constant real-valued function on a Suslin space (in particular on any Polish space) is
lower semianalytic. -/
lemma isLowerSemianalytic_const [IsSuslinSpace X] (c : ℝ) :
    IsLowerSemianalytic (fun _ : X ↦ c) :=
  isLowerSemianalytic_const_of_analyticSet_univ IsSuslinSpace.analyticSet_univ c

/-- Every Borel-measurable real-valued function on a Suslin Borel space (in particular on any
Polish Borel space) is lower semianalytic. -/
theorem Measurable.isLowerSemianalytic [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → ℝ} (hf : Measurable f) :
    IsLowerSemianalytic f := fun a ↦
  (hf (measurableSet_Iio (a := a))).isSuslinSpace.analyticSet _

/-- Every lower semicontinuous real-valued function on a Suslin space is lower semianalytic. -/
theorem _root_.LowerSemicontinuous.isLowerSemianalytic [IsSuslinSpace X] {f : X → ℝ}
    (hf : LowerSemicontinuous f) :
    IsLowerSemianalytic f := by
  rw [isLowerSemianalytic_iff_forall_analyticSet_le]
  intro a
  exact (hf.isClosed_preimage a).isSuslinSpace.analyticSet _

/-- Every upper semicontinuous real-valued function on a Suslin space is lower semianalytic. -/
theorem _root_.UpperSemicontinuous.isLowerSemianalytic [IsSuslinSpace X] {f : X → ℝ}
    (hf : UpperSemicontinuous f) :
    IsLowerSemianalytic f := fun a ↦
  (hf.isOpen_preimage a).isSuslinSpace.analyticSet _

/-- Every continuous real-valued function on a Suslin space is lower semianalytic. -/
theorem _root_.Continuous.isLowerSemianalytic [IsSuslinSpace X] {f : X → ℝ}
    (hf : Continuous f) :
    IsLowerSemianalytic f :=
  hf.lowerSemicontinuous.isLowerSemianalytic

/-- On a Suslin space $X$, the negative indicator $-1_A = A.\mathrm{indicator}\,(\lambda\_.\,-1)$
of a subset $A \subseteq X$ is lower semianalytic if and only if $A$ is analytic. -/
theorem isLowerSemianalytic_neg_indicator_iff [IsSuslinSpace X] {A : Set X} :
    IsLowerSemianalytic (A.indicator fun _ ↦ (-1 : ℝ)) ↔ AnalyticSet A := by
  constructor
  · intro hf
    have heq : {x : X | A.indicator (fun _ ↦ (-1 : ℝ)) x < 0} = A := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx]
    simpa only [heq] using hf 0
  · intro hA a
    by_cases ha0 : 0 < a
    · have heq : {x : X | A.indicator (fun _ ↦ (-1 : ℝ)) x < a} = Set.univ := by
        ext x
        by_cases hx : x ∈ A <;> simp [hx, ha0, lt_trans (by norm_num : (-1 : ℝ) < 0) ha0]
      rw [heq]
      exact IsSuslinSpace.analyticSet_univ
    · by_cases ha1 : -1 < a
      · have heq : {x : X | A.indicator (fun _ ↦ (-1 : ℝ)) x < a} = A := by
          ext x
          by_cases hx : x ∈ A <;> simp [hx, ha0, ha1]
        rwa [heq]
      · have heq : {x : X | A.indicator (fun _ ↦ (-1 : ℝ)) x < a} = ∅ := by
          ext x
          by_cases hx : x ∈ A <;> simp [hx, ha0, ha1]
        rw [heq]
        exact analyticSet_empty

/-- On a Suslin space $X$, the negative indicator $-1_A$ of any analytic set $A \subseteq X$ is
lower semianalytic. -/
lemma isLowerSemianalytic_neg_indicator [IsSuslinSpace X] {A : Set X} (hA : AnalyticSet A) :
    IsLowerSemianalytic (A.indicator fun _ ↦ (-1 : ℝ)) :=
  isLowerSemianalytic_neg_indicator_iff.mpr hA

/-- On a Suslin space $X$, the positive indicator $1_A$ of a subset $A \subseteq X$ is lower
semianalytic if and only if $A^c$ is analytic (i.e. $A$ is coanalytic). -/
theorem isLowerSemianalytic_indicator_iff [IsSuslinSpace X] {A : Set X} :
    IsLowerSemianalytic (A.indicator fun _ ↦ (1 : ℝ)) ↔ AnalyticSet Aᶜ := by
  constructor
  · intro hf
    have heq : {x : X | A.indicator (fun _ ↦ (1 : ℝ)) x < 1 / 2} = Aᶜ := by
      ext x
      by_cases hx : x ∈ A
      · simp only [mem_ofPred_eq, indicator_of_mem hx, mem_compl_iff, hx, not_true_eq_false,
          iff_false, not_lt]
        norm_num
      · simp only [mem_ofPred_eq, indicator_of_notMem hx, mem_compl_iff, hx, not_false_eq_true,
          iff_true]
        norm_num
    simpa only [heq] using hf (1 / 2)
  · intro hAc a
    by_cases ha1 : 1 < a
    · have heq : {x : X | A.indicator (fun _ ↦ (1 : ℝ)) x < a} = Set.univ := by
        ext x
        by_cases hx : x ∈ A <;> simp [hx, ha1, lt_trans zero_lt_one ha1]
      rw [heq]
      exact IsSuslinSpace.analyticSet_univ
    · by_cases ha0 : 0 < a
      · have heq : {x : X | A.indicator (fun _ ↦ (1 : ℝ)) x < a} = Aᶜ := by
          ext x
          by_cases hx : x ∈ A <;> simp [hx, ha0, ha1]
        rwa [heq]
      · have heq : {x : X | A.indicator (fun _ ↦ (1 : ℝ)) x < a} = ∅ := by
          ext x
          by_cases hx : x ∈ A <;> simp [hx, ha0, ha1]
        rw [heq]
        exact analyticSet_empty

/-- **Universal measurability of lower semianalytic functions**: on a Hausdorff space $X$ whose
open sets are measurable, every lower semianalytic function $f : X \to \mathbb{R}$ is null
measurable with respect to every $s$-finite measure $\mu$ on $X$. -/
theorem IsLowerSemianalytic.nullMeasurable [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → ℝ} (hf : IsLowerSemianalytic f) (μ : Measure X)
    [SFinite μ] :
    NullMeasurable f μ :=
  nullMeasurable_of_Iio fun a ↦ (hf a).nullMeasurableSet μ

/-- Every lower semianalytic function on a Hausdorff space with measurable open sets is
almost-everywhere measurable with respect to every $s$-finite measure $\mu$. -/
theorem IsLowerSemianalytic.aemeasurable [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → ℝ} (hf : IsLowerSemianalytic f) (μ : Measure X)
    [SFinite μ] :
    AEMeasurable f μ :=
  (hf.nullMeasurable μ).aemeasurable

/-- Every lower semianalytic function on a Hausdorff space with measurable open sets is almost
everywhere strongly measurable with respect to every $s$-finite measure $\mu$. -/
theorem IsLowerSemianalytic.aestronglyMeasurable [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → ℝ} (hf : IsLowerSemianalytic f) (μ : Measure X)
    [SFinite μ] :
    AEStronglyMeasurable f μ :=
  (hf.aemeasurable μ).aestronglyMeasurable

/-- Every bounded lower semianalytic function on a Hausdorff space with measurable open sets is
Bochner integrable with respect to any finite measure $\mu$. -/
theorem IsLowerSemianalytic.integrable_of_bdd [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → ℝ} (hf : IsLowerSemianalytic f) (μ : Measure X)
    [IsFiniteMeasure μ] {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  .of_bound (hf.aestronglyMeasurable μ) C
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

end ConstructorsAndMeasurability

/-! ### Closure Operations -/

section ClosureOperations

variable {X Y : Type*} [TopologicalSpace X]

/-- Pulling back a lower semianalytic function into a Hausdorff space along a continuous map from a
Suslin space preserves lower semianalyticity. -/
lemma IsLowerSemianalytic.comp_continuous [IsSuslinSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : Y → ℝ} (hf : IsLowerSemianalytic f) {g : X → Y} (hg : Continuous g) :
    IsLowerSemianalytic (f ∘ g) := by
  intro a
  rcases isEmpty_or_nonempty X with _ | _
  · have hempty : {x : X | (f ∘ g) x < a} = ∅ := eq_empty_of_isEmpty _
    rw [hempty]
    exact analyticSet_empty
  · obtain ⟨π, hπ_cont, hπ_surj⟩ := IsSuslinSpace.exists_nat_nat_continuous_surjective X
    have hpre : AnalyticSet ((g ∘ π) ⁻¹' {y | f y < a}) := (hf a).preimage (hg.comp hπ_cont)
    have heq : (f ∘ g) ⁻¹' Set.Iio a = π '' ((g ∘ π) ⁻¹' {y | f y < a}) := by
      ext x
      simp only [mem_preimage, Function.comp_apply, mem_Iio, mem_image, mem_ofPred_eq]
      constructor
      · intro hx
        obtain ⟨α, rfl⟩ := hπ_surj x
        exact ⟨α, hx, rfl⟩
      · rintro ⟨α, hα, rfl⟩
        exact hα
    change AnalyticSet ((f ∘ g) ⁻¹' Set.Iio a)
    rw [heq]
    exact hpre.image_of_continuous hπ_cont

/-- Adding a constant on the right preserves lower semianalyticity. -/
lemma IsLowerSemianalytic.add_const {f : X → ℝ} (hf : IsLowerSemianalytic f) (c : ℝ) :
    IsLowerSemianalytic (fun x ↦ f x + c) := fun a ↦ by
  convert hf (a - c) using 1
  ext x
  simp [lt_sub_iff_add_lt]

/-- Adding a constant on the left preserves lower semianalyticity. -/
lemma IsLowerSemianalytic.const_add {f : X → ℝ} (hf : IsLowerSemianalytic f) (c : ℝ) :
    IsLowerSemianalytic (fun x ↦ c + f x) := by
  simpa only [add_comm] using hf.add_const c

/-- Subtracting a constant preserves lower semianalyticity. -/
lemma IsLowerSemianalytic.sub_const {f : X → ℝ} (hf : IsLowerSemianalytic f) (c : ℝ) :
    IsLowerSemianalytic (fun x ↦ f x - c) := by
  simpa only [sub_eq_add_neg] using hf.add_const (-c)

/-- Nonnegative scalar multiplication preserves lower semianalyticity. -/
lemma IsLowerSemianalytic.const_mul {f : X → ℝ} (hf : IsLowerSemianalytic f) {c : ℝ}
    (hc : 0 ≤ c) :
    IsLowerSemianalytic (fun x ↦ c * f x) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa only [zero_mul] using isLowerSemianalytic_const_of_analyticSet_univ hf.analyticSet_univ 0
  · intro a
    convert hf (a / c) using 1
    ext x
    simp [lt_div_iff₀' hc_pos]

/-- On a Hausdorff space, the pointwise sum of two lower semianalytic functions is lower
semianalytic. -/
theorem IsLowerSemianalytic.add [T2Space X] {f g : X → ℝ} (hf : IsLowerSemianalytic f)
    (hg : IsLowerSemianalytic g) :
    IsLowerSemianalytic (fun x ↦ f x + g x) := fun a ↦ by
  have heq : {x | f x + g x < a} = ⋃ q : ℚ, {x | f x < (q : ℝ)} ∩ {x | g x < a - q} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      obtain ⟨q, hfq, hqg⟩ := exists_rat_btwn (lt_sub_iff_add_lt.mpr h)
      exact ⟨q, hfq, by linarith⟩
    · rintro ⟨q, hfq, hgq⟩
      linarith
  rw [heq]
  exact AnalyticSet.iUnion fun q ↦ (hf q).inter (hg (a - q))

/-- On a Hausdorff space, a nonempty finite sum of lower semianalytic functions is lower
semianalytic. -/
lemma IsLowerSemianalytic.finset_sum_of_nonempty [T2Space X] {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, IsLowerSemianalytic (f i)) :
    IsLowerSemianalytic (fun x ↦ ∑ i ∈ s, f i x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    simpa only [Finset.sum_cons] using
      (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- On a Suslin space, any finite sum of lower semianalytic functions is lower semianalytic. -/
lemma IsLowerSemianalytic.finset_sum [IsSuslinSpace X] {ι : Type*} (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, IsLowerSemianalytic (f i)) :
    IsLowerSemianalytic (fun x ↦ ∑ i ∈ s, f i x) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using isLowerSemianalytic_const 0
  · exact IsLowerSemianalytic.finset_sum_of_nonempty s hs hf

/-- The pointwise minimum of two lower semianalytic functions is lower semianalytic. -/
lemma IsLowerSemianalytic.min {f g : X → ℝ} (hf : IsLowerSemianalytic f)
    (hg : IsLowerSemianalytic g) :
    IsLowerSemianalytic (fun x ↦ min (f x) (g x)) := fun a ↦ by
  have heq : {x | Min.min (f x) (g x) < a} = {x | f x < a} ∪ {x | g x < a} := by
    ext x
    simp
  rw [heq]
  exact (hf a).union (hg a)

/-- On a Hausdorff space, the pointwise maximum of two lower semianalytic functions is lower
semianalytic. -/
lemma IsLowerSemianalytic.max [T2Space X] {f g : X → ℝ} (hf : IsLowerSemianalytic f)
    (hg : IsLowerSemianalytic g) :
    IsLowerSemianalytic (fun x ↦ max (f x) (g x)) := fun a ↦ by
  have heq : {x | Max.max (f x) (g x) < a} = {x | f x < a} ∩ {x | g x < a} := by
    ext x
    simp
  rw [heq]
  exact (hf a).inter (hg a)

/-- A nonempty countable pointwise infimum of lower semianalytic functions (bounded below at every
point) is lower semianalytic. -/
theorem IsLowerSemianalytic.iInf {ι : Type*} [Countable ι] [Nonempty ι] {f : ι → X → ℝ}
    (hf : ∀ i, IsLowerSemianalytic (f i))
    (hbdd : ∀ x, BddBelow (Set.range fun i ↦ f i x)) :
    IsLowerSemianalytic (fun x ↦ ⨅ i, f i x) := fun a ↦ by
  have heq : {x | (⨅ i, f i x) < a} = ⋃ i, {x | f i x < a} := by
    ext x
    simp [ciInf_lt_iff (hbdd x)]
  rw [heq]
  exact AnalyticSet.iUnion fun i ↦ hf i a

/-- On a Hausdorff space, a nonempty countable pointwise supremum of lower semianalytic functions
(bounded above at every point) is lower semianalytic. -/
theorem IsLowerSemianalytic.iSup [T2Space X] {ι : Type*} [Countable ι] [Nonempty ι] {f : ι → X → ℝ}
    (hf : ∀ i, IsLowerSemianalytic (f i))
    (hbdd : ∀ x, BddAbove (Set.range fun i ↦ f i x)) :
    IsLowerSemianalytic (fun x ↦ ⨆ i, f i x) := fun a ↦ by
  have heq : {x | (⨆ i, f i x) < a} =
      ⋃ k : ℕ, ⋂ i : ι, {x | f i x < a - 1 / ((k : ℝ) + 1)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      refine ⟨k, fun i ↦ ?_⟩
      exact (le_ciSup (hbdd x) i).trans_lt (by linarith)
    · rintro ⟨k, hk⟩
      have hle : ⨆ i, f i x ≤ a - 1 / ((k : ℝ) + 1) := ciSup_le fun i ↦ (hk i).le
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  rw [heq]
  exact AnalyticSet.iUnion fun k ↦ AnalyticSet.iInter fun i ↦ hf i _

/-- On a Hausdorff space, the pointwise limit of any sequence of lower semianalytic functions is
lower semianalytic. -/
theorem IsLowerSemianalytic.of_tendsto [T2Space X] {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, IsLowerSemianalytic (f n))
    (htend : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    IsLowerSemianalytic g := fun a ↦ by
  have heq : {x | g x < a} =
      ⋃ k : ℕ, ⋃ m : ℕ, ⋂ n : ℕ, {x | f (n + m) x < a - 1 / ((k : ℝ) + 1)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      have hev : ∀ᶠ n in atTop, f n x < a - 1 / ((k : ℝ) + 1) :=
        (tendsto_order.1 (htend x)).2 _ (by linarith)
      obtain ⟨m, hm⟩ := eventually_atTop.1 hev
      exact ⟨k, m, fun n ↦ hm (n + m) (Nat.le_add_left m n)⟩
    · rintro ⟨k, m, hm⟩
      have hev : ∀ᶠ n in atTop, f n x ≤ a - 1 / ((k : ℝ) + 1) := by
        refine eventually_atTop.2 ⟨m, fun n hmn ↦ ?_⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hmn
        exact (hm d).le
      have hle : g x ≤ a - 1 / ((k : ℝ) + 1) := le_of_tendsto (htend x) hev
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  rw [heq]
  exact AnalyticSet.iUnion fun k ↦ AnalyticSet.iUnion fun m ↦ AnalyticSet.iInter fun n ↦ hf _ _

end ClosureOperations

/-! ### Infimal Projections -/

section InfimalProjection

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Unconstrained infimal projection: if $f : X \times Y \to \mathbb{R}$ is lower semianalytic,
$Y$ is nonempty, and $y \mapsto f(x, y)$ is bounded below for each $x \in X$, then
$x \mapsto \inf_{y \in Y} f(x, y)$ is lower semianalytic. -/
theorem isLowerSemianalytic_iInf_snd [Nonempty Y] {f : X × Y → ℝ}
    (hf : IsLowerSemianalytic f) (hbdd : ∀ x, BddBelow (Set.range fun y ↦ f (x, y))) :
    IsLowerSemianalytic (fun x ↦ ⨅ y, f (x, y)) := fun a ↦ by
  have heq : {x | (⨅ y, f (x, y)) < a} = Prod.fst '' {p : X × Y | f p < a} := by
    ext x
    simp [ciInf_lt_iff (hbdd x)]
  rw [heq]
  exact (hf a).image_fst

/-- **Infimal projection of lower semianalytic functions**: let $X, Y$ be Hausdorff spaces, let
$\Phi : X \to \mathcal{P}(Y)$ be a nonempty-valued correspondence with analytic graph, and let
$f : X \times Y \to \mathbb{R}$ be lower semianalytic such that $y \mapsto f(x, y)$ is bounded
below on $\Phi(x)$ for each $x \in X$. Then $x \mapsto \inf_{y \in \Phi(x)} f(x, y)$ is lower
semianalytic. -/
theorem isLowerSemianalytic_sInf_image_of_analyticSet_graph [T2Space X] [T2Space Y]
    {Φ : X → Set Y} (hΦ_an : AnalyticSet (SetValuedMap.graph Φ))
    (hΦ_ne : ∀ x, (Φ x).Nonempty) {f : X × Y → ℝ} (hf : IsLowerSemianalytic f)
    (hbdd : ∀ x, BddBelow ((fun y ↦ f (x, y)) '' Φ x)) :
    IsLowerSemianalytic (fun x ↦ sInf ((fun y ↦ f (x, y)) '' Φ x)) := fun a ↦ by
  have heq : {x | sInf ((fun y ↦ f (x, y)) '' Φ x) < a} =
      Prod.fst '' (SetValuedMap.graph Φ ∩ {p : X × Y | f p < a}) := by
    ext x
    simp only [mem_ofPred_eq, csInf_lt_iff (hbdd x) ((hΦ_ne x).image _), mem_image,
      SetValuedMap.mem_graph_iff, Prod.exists, mem_inter_iff, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hfa⟩ ↦ ⟨y, hy, hfa⟩,
      fun ⟨y, hy, hfa⟩ ↦ ⟨f (x, y), ⟨y, hy, rfl⟩, hfa⟩⟩
  rw [heq]
  exact (hΦ_an.inter (hf a)).image_fst

/-- **Infimal projection for Borel correspondences on Polish spaces**: if $X, Y$ are Polish Borel
spaces, $\Phi : X \to \mathcal{P}(Y)$ is a nonempty-valued correspondence with Borel-measurable
graph, and $f : X \times Y \to \mathbb{R}$ is lower semianalytic and bounded below on each fiber
$\Phi(x)$, then $x \mapsto \inf_{y \in \Phi(x)} f(x, y)$ is lower semianalytic. -/
theorem isLowerSemianalytic_sInf_image [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {Φ : X → Set Y} (hΦ_meas : MeasurableSet (SetValuedMap.graph Φ))
    (hΦ_ne : ∀ x, (Φ x).Nonempty) {f : X × Y → ℝ} (hf : IsLowerSemianalytic f)
    (hbdd : ∀ x, BddBelow ((fun y ↦ f (x, y)) '' Φ x)) :
    IsLowerSemianalytic (fun x ↦ sInf ((fun y ↦ f (x, y)) '' Φ x)) :=
  isLowerSemianalytic_sInf_image_of_analyticSet_graph hΦ_meas.analyticSet hΦ_ne hf hbdd

end InfimalProjection

/-! ### Analytic Set Kernel Measure and Kernel Integration -/

section KernelIntegration

/-- Capacity inner approximation of the range of a continuous map from Baire space by compact
images `g '' Iic N`. -/
private lemma exists_Iic_image_measure_le
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {μ : Measure Z} [IsFiniteMeasure μ] {g : (ℕ → ℕ) → Z} (hg : Continuous g)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ N : ℕ → ℕ, μ (range g) ≤ μ (g '' Iic N) + ε := by
  -- Step 1: Budget `ε` across coordinates and bound one coordinate at a time.
  obtain ⟨δ, hδ_pos, hδ_sum⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
  have hstep : ∀ (n : ℕ) (T : Set (ℕ → ℕ)),
      ∃ M : ℕ, μ (g '' T) ≤ μ (g '' (T ∩ {β | β n ≤ M})) + δ n := by
    intro n T
    have hmono : Monotone fun M : ℕ ↦ g '' (T ∩ {β | β n ≤ M}) := fun M M' hMM' ↦
      image_mono (inter_subset_inter_right _ fun _ hβ ↦ hβ.trans hMM')
    have hunion : ⋃ M : ℕ, g '' (T ∩ {β | β n ≤ M}) = g '' T := by
      rw [← image_iUnion, ← inter_iUnion, iUnion_eq_univ_iff.2 fun β ↦ ⟨β n, le_refl (β n)⟩,
        inter_univ]
    have hsup : μ (g '' T) + δ n = ⨆ M : ℕ, μ (g '' (T ∩ {β | β n ≤ M})) + δ n := by
      rw [← ENNReal.iSup_add, ← hmono.measure_iUnion, hunion]
    obtain ⟨M, hM⟩ := lt_iSup_iff.1 <|
      (ENNReal.lt_add_right (measure_ne_top μ (g '' T)) (hδ_pos n).ne').trans_eq hsup
    exact ⟨M, hM.le⟩
  -- Step 2: Inductively build nested prefix-bounded sets `F n` and coordinate bounds `N n`.
  choose Mof hMof using hstep
  let F : ℕ → Set (ℕ → ℕ) :=
    fun n ↦ Nat.rec univ (fun n Fn ↦ Fn ∩ {β | β n ≤ Mof n Fn}) n
  let N : ℕ → ℕ := fun n ↦ Mof n (F n)
  have hF_succ : ∀ n, F (n + 1) = F n ∩ {β | β n ≤ N n} := fun _ ↦ rfl
  have hF_eq : ∀ n, F n = {β | ∀ k < n, β k ≤ N k} := by
    intro n
    induction n with
    | zero => simp [F]
    | succ n ih =>
      ext β
      simp [hF_succ, ih, Nat.le_iff_lt_or_eq, or_imp, forall_and]
  have hinv : ∀ n, μ (range g) ≤ μ (g '' F n) + ∑ k ∈ Finset.range n, δ k := by
    intro n
    induction n with
    | zero => simp [F]
    | succ n ih =>
      calc
        μ (range g) ≤ μ (g '' F n) + ∑ k ∈ Finset.range n, δ k := ih
        _ ≤ μ (g '' F (n + 1)) + δ n + ∑ k ∈ Finset.range n, δ k := by
          gcongr
          exact hMof n (F n)
        _ = μ (g '' F (n + 1)) + ∑ k ∈ Finset.range (n + 1), δ k := by
          rw [Finset.sum_range_succ, add_right_comm, add_assoc]
  -- Step 3: Pass to the decreasing closure intersection and apply the ultrafilter lemma.
  have hD_anti : Antitone fun n ↦ closure (g '' F n) :=
    antitone_nat_of_succ_le fun n ↦
      closure_mono (image_mono (by rw [hF_succ]; exact inter_subset_left))
  have hsubset : ⋂ n, closure (g '' F n) ⊆ g '' Iic N := by
    simpa only [← hF_eq] using TauCeti.iInter_closure_image_subset_image_Iic hg N
  refine ⟨N, ?_⟩
  calc
    μ (range g) ≤ (⨅ n, μ (closure (g '' F n))) + ε := by
      rw [ENNReal.iInf_add]
      refine le_iInf fun n ↦ (hinv n).trans ?_
      gcongr
      · exact subset_closure
      · exact (_root_.sum_le_tsum _).trans hδ_sum.le
    _ = μ (⋂ n, closure (g '' F n)) + ε := by
      rw [hD_anti.measure_iInter (fun _ ↦ isClosed_closure.measurableSet.nullMeasurableSet)
        ⟨0, measure_ne_top μ _⟩]
    _ ≤ μ (g '' Iic N) + ε := by gcongr

private lemma lt_measure_range_iff_exists_Iic
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {μ : Measure Z} [IsFiniteMeasure μ] {g : (ℕ → ℕ) → Z} (hg : Continuous g)
    (r : ℝ≥0∞) :
    r < μ (range g) ↔ ∃ N : ℕ → ℕ, r < μ (g '' Iic N) := by
  refine ⟨fun hr ↦ ?_, fun ⟨N, hN⟩ ↦ hN.trans_le (measure_mono (image_subset_range _ _))⟩
  have hfin : μ (range g) ≠ ⊤ := measure_ne_top μ _
  have hdiff_pos : 0 < μ (range g) - r := tsub_pos_of_lt hr
  let ε : ℝ≥0∞ := (μ (range g) - r) / 2
  have hε_ne : ε ≠ 0 := (ENNReal.half_pos hdiff_pos.ne').ne'
  have hε_lt : ε < μ (range g) - r := ENNReal.half_lt_self hdiff_pos.ne' (ENNReal.sub_ne_top hfin)
  have hε_top : ε ≠ ⊤ := (hε_lt.trans_le le_top).ne
  obtain ⟨N, hN⟩ := exists_Iic_image_measure_le (μ := μ) hg hε_ne
  have hlt : r + ε < μ (range g) := by
    calc
      r + ε < r + (μ (range g) - r) := ENNReal.add_lt_add_left hr.ne_top hε_lt
      _ = μ (range g) := add_tsub_cancel_of_le hr.le
  exact ⟨N, (ENNReal.add_lt_add_iff_right hε_top).1 (hlt.trans_le hN)⟩

private lemma measure_image_Iic_eq_iInf
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] {g : (ℕ → ℕ) → Z} (hg : Continuous g)
    (N : ℕ → ℕ) :
    μ (g '' Iic N) = ⨅ n : ℕ, μ (closure (g '' {β | ∀ k < n, β k ≤ N k})) := by
  have hD_anti : Antitone fun n ↦ closure (g '' {β | ∀ k < n, β k ≤ N k}) :=
    antitone_nat_of_succ_le fun n ↦
      closure_mono <| image_mono fun β hβ k hk ↦ hβ k (hk.trans_le (Nat.le_succ n))
  have h_eq : g '' Iic N = ⋂ n : ℕ, closure (g '' {β | ∀ k < n, β k ≤ N k}) := by
    refine Subset.antisymm ?_ (TauCeti.iInter_closure_image_subset_image_Iic hg N)
    rintro _ ⟨β, hβ, rfl⟩
    exact mem_iInter.2 fun n ↦ subset_closure ⟨β, fun k _ ↦ hβ k, rfl⟩
  rw [h_eq, hD_anti.measure_iInter (fun _ ↦ isClosed_closure.measurableSet.nullMeasurableSet)
    ⟨0, measure_ne_top μ _⟩]

/-- Stage-`n` prefix-closure kernel evaluation is jointly measurable on `Y × (ℕ → ℕ)`. -/
private lemma measurable_kernel_closure_prefix
    {Y Z : Type*} [MeasurableSpace Y] [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (κ : ProbabilityTheory.Kernel Y Z) (g : (ℕ → ℕ) → Z) (n : ℕ) :
    Measurable (fun p : Y × (ℕ → ℕ) ↦
      κ p.1 (closure (g '' {β | ∀ k < n, β k ≤ p.2 k}))) := by
  let K : (Fin n → ℕ) → Set Z :=
    fun w ↦ closure (g '' {β : ℕ → ℕ | ∀ i : Fin n, β i ≤ w i})
  have hK_eq : ∀ N : ℕ → ℕ,
      closure (g '' {β | ∀ k < n, β k ≤ N k}) = K (fun i : Fin n ↦ N i) := fun N ↦ by
    congr 2
    ext β
    exact ⟨fun h i ↦ h i.val i.isLt, fun h k hk ↦ h ⟨k, hk⟩⟩
  intro s hs
  have hpre : (fun p : Y × (ℕ → ℕ) ↦
      κ p.1 (closure (g '' {β | ∀ k < n, β k ≤ p.2 k}))) ⁻¹' s =
      ⋃ w : Fin n → ℕ,
        ((fun y : Y ↦ κ y (K w)) ⁻¹' s) ×ˢ {N : ℕ → ℕ | ∀ i : Fin n, N i = w i} := by
    ext ⟨y, N⟩
    simp only [mem_preimage, mem_iUnion, mem_prod, mem_ofPred_eq]
    constructor
    · intro hmem
      refine ⟨fun i : Fin n ↦ N i, ?_, fun _ ↦ rfl⟩
      simpa only [hK_eq N] using hmem
    · rintro ⟨w, hw, hNw⟩
      have hfun : (fun i : Fin n ↦ N i) = w := funext hNw
      simpa only [hK_eq N, hfun] using hw
  rw [hpre]
  refine MeasurableSet.iUnion fun w ↦ ?_
  refine (κ.measurable_coe isClosed_closure.measurableSet hs).prod ?_
  have hcyl : {N : ℕ → ℕ | ∀ i : Fin n, N i = w i} =
      ⋂ i : Fin n, (fun N : ℕ → ℕ ↦ N i) ⁻¹' {w i} := by
    ext N
    simp
  rw [hcyl]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply (i : ℕ)) (measurableSet_singleton _)

/-- **Analytic set kernel evaluation** (Bertsekas–Shreve Proposition 7.46, set form): let $Y$ be a
Suslin Borel space (in particular any Polish Borel space), let $Z$ be a Hausdorff space with
measurable open sets, let $\kappa : \mathrm{Kernel}\, Y\, Z$ be a finite kernel (in particular any
Markov kernel), and let $A \subseteq Z$ be analytic. Then for every $r \in [0, \infty]$,
$\{y \in Y \mid r < \kappa(y)(A)\}$ is an analytic subset of $Y$. -/
theorem analyticSet_lt_kernel_apply
    {Y Z : Type*} [TopologicalSpace Y] [IsSuslinSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {A : Set Z} (hA : AnalyticSet A) (κ : ProbabilityTheory.Kernel Y Z)
    [ProbabilityTheory.IsFiniteKernel κ] (r : ℝ≥0∞) :
    AnalyticSet {y : Y | r < κ y A} := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · have hempty : {y : Y | r < κ y ∅} = ∅ := by
      ext y
      simp
    rw [hempty]
    exact analyticSet_empty
  · -- Step 1: Parameterize nonempty analytic `A` as the range of a continuous map from `ℕ → ℕ`.
    obtain ⟨P, tP, hPol, f, hf_cont, hfrange⟩ := analyticSet_iff_exists_polishSpace_range.1 hA
    let _ : TopologicalSpace P := tP
    have hPne : Nonempty P := by
      obtain ⟨z, hz⟩ := hAne
      rw [← hfrange] at hz
      exact ⟨hz.choose⟩
    obtain ⟨h, hh_cont, hh_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective P
    let g : (ℕ → ℕ) → Z := f ∘ h
    have hg_cont : Continuous g := hf_cont.comp hh_cont
    have hgrange : range g = A := (hh_surj.range_comp f).trans hfrange
    -- Step 2: Show `(y, N) ↦ κ y (g '' Iic N)` is jointly Borel measurable via prefix closures.
    have heq_Iic : (fun p : Y × (ℕ → ℕ) ↦ κ p.1 (g '' Iic p.2)) =
        fun p ↦ ⨅ n : ℕ, κ p.1 (closure (g '' {β | ∀ k < n, β k ≤ p.2 k})) :=
      funext fun p ↦ measure_image_Iic_eq_iInf (κ p.1) hg_cont p.2
    have hmeas_Iic : Measurable (fun p : Y × (ℕ → ℕ) ↦ κ p.1 (g '' Iic p.2)) := by
      rw [heq_Iic]
      exact Measurable.iInf (measurable_kernel_closure_prefix κ g)
    -- Step 3: Project the Borel (hence analytic) strict superlevel set from `Y × (ℕ → ℕ)` to `Y`.
    have hset_meas : MeasurableSet {p : Y × (ℕ → ℕ) | r < κ p.1 (g '' Iic p.2)} :=
      hmeas_Iic measurableSet_Ioi
    have hset_an : AnalyticSet {p : Y × (ℕ → ℕ) | r < κ p.1 (g '' Iic p.2)} :=
      hset_meas.isSuslinSpace.analyticSet _
    have hproj : {y : Y | r < κ y A} =
        Prod.fst '' {p : Y × (ℕ → ℕ) | r < κ p.1 (g '' Iic p.2)} := by
      ext y
      simp only [mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
      rw [← hgrange]
      exact lt_measure_range_iff_exists_Iic hg_cont r
    rw [hproj]
    exact hset_an.image_fst

/-- For any finite kernel $\kappa : \mathrm{Kernel}\, Y\, Z$ from a Suslin Borel space $Y$ to a
Hausdorff space $Z$ with measurable open sets and any analytic set $A \subseteq Z$, the negated
real-valued kernel measure $y \mapsto -(\kappa(y)(A))_{\mathrm{real}}$ is lower semianalytic. -/
theorem isLowerSemianalytic_neg_kernel_toReal_apply
    {Y Z : Type*} [TopologicalSpace Y] [IsSuslinSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {A : Set Z} (hA : AnalyticSet A) (κ : ProbabilityTheory.Kernel Y Z)
    [ProbabilityTheory.IsFiniteKernel κ] :
    IsLowerSemianalytic (fun y ↦ -((κ y A).toReal)) := by
  intro a
  by_cases ha : 0 < a
  · have huniv : {y : Y | -((κ y A).toReal) < a} = Set.univ := by
      ext y
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      linarith [ENNReal.toReal_nonneg (a := κ y A)]
    rw [huniv]
    exact IsSuslinSpace.analyticSet_univ
  · have hna : 0 ≤ -a := by linarith
    have heq : {y : Y | -((κ y A).toReal) < a} = {y : Y | ENNReal.ofReal (-a) < κ y A} := by
      ext y
      simp only [mem_ofPred_eq]
      rw [neg_lt, ENNReal.ofReal_lt_iff_lt_toReal hna (measure_ne_top (κ y) A)]
    rw [heq]
    exact analyticSet_lt_kernel_apply hA κ (ENNReal.ofReal (-a))

/-- The `k`-th dyadic strict sublevel set of `f` on `[-C, C]` at mesh `2 * C / 2 ^ n`. -/
private noncomputable def dyadicSublevel {Z : Type*} (f : Z → ℝ) (C : ℝ) (n : ℕ)
    (k : Fin (2 ^ n)) : Set Z :=
  {z | f z < -C + ((k : ℕ) + 1 : ℝ) * (2 * C / ((2 ^ n : ℕ) : ℝ))}

/-- Lower semianalytic simple dyadic approximation to `f : Z → ℝ` on `[-C, C]`. -/
private noncomputable def dyadicApprox {Z : Type*} (f : Z → ℝ) (C : ℝ) (n : ℕ) (z : Z) : ℝ :=
  let δ := 2 * C / ((2 ^ n : ℕ) : ℝ)
  C + ∑ k : Fin (2 ^ n), δ * (-(dyadicSublevel f C n k).indicator (fun _ ↦ (1 : ℝ)) z)

private lemma abs_dyadicApprox_sub_le {Z : Type*} (f : Z → ℝ) {C : ℝ} (hC_pos : 0 < C)
    (hf_bdd : ∀ z, |f z| ≤ C) (n : ℕ) (z : Z) :
    |dyadicApprox f C n z - f z| ≤ 2 * C / ((2 ^ n : ℕ) : ℝ) := by
  classical
  -- Step 1: Rewrite `dyadicApprox f C n z` via the count `S.card` of triggered sublevel steps.
  let N : ℕ := 2 ^ n
  let δ : ℝ := 2 * C / (N : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ, N]; positivity
  have hfz_bdd : -C ≤ f z ∧ f z ≤ C := abs_le.mp (hf_bdd z)
  have hNδ : (N : ℝ) * δ = 2 * C := by
    dsimp only [δ, N]
    have hpos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
    field_simp [hpos.ne']
  let S : Finset (Fin N) := Finset.univ.filter fun k ↦ z ∈ dyadicSublevel f C n k
  have hsum_eq : ∑ k : Fin N, δ * (-(dyadicSublevel f C n k).indicator (fun _ ↦ (1 : ℝ)) z) =
      -(S.card : ℝ) * δ := by
    have hind_sum :
        ∑ k : Fin N, (dyadicSublevel f C n k).indicator (fun _ ↦ (1 : ℝ)) z = (S.card : ℝ) := by
      simp_rw [Set.indicator_apply]
      rw [Finset.sum_boole]
    calc
      ∑ k : Fin N, δ * (-(dyadicSublevel f C n k).indicator (fun _ ↦ (1 : ℝ)) z)
        = δ * ∑ k : Fin N, -(dyadicSublevel f C n k).indicator (fun _ ↦ (1 : ℝ)) z :=
          (Finset.mul_sum _ _ _).symm
      _ = δ * -(∑ k : Fin N, (dyadicSublevel f C n k).indicator (fun _ ↦ (1 : ℝ)) z) := by
          rw [Finset.sum_neg_distrib]
      _ = δ * -((S.card : ℝ)) := by rw [hind_sum]
      _ = -(S.card : ℝ) * δ := by ring
  have hfn_eq : dyadicApprox f C n z = C - (S.card : ℝ) * δ := by
    dsimp only [dyadicApprox]
    change C + ∑ k : Fin N, δ * (-(dyadicSublevel f C n k).indicator (fun _ ↦ (1 : ℝ)) z) =
      C - (S.card : ℝ) * δ
    rw [hsum_eq]
    ring
  -- Step 2: Handle the top boundary case `f z = C`.
  by_cases htop : f z = C
  · have hS_empty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      have hkmem : f z < -C + ((k : ℕ) + 1 : ℝ) * δ := (Finset.mem_filter.mp hk).2
      have hkle : ((k : ℕ) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.isLt
      have hmul : ((k : ℕ) + 1 : ℝ) * δ ≤ (N : ℝ) * δ :=
        mul_le_mul_of_nonneg_right hkle hδ_pos.le
      linarith
    rw [hfn_eq, hS_empty, Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, htop, sub_self,
      abs_zero]
    exact hδ_pos.le
  · -- Step 3: For `f z < C`, identify the minimum triggered index `k₀` and bracket `f z`.
    have hltC : f z < C := lt_of_le_of_ne hfz_bdd.2 htop
    have hS_ne : S.Nonempty := by
      have hlast : (⟨N - 1, Nat.sub_lt (by positivity) Nat.zero_lt_one⟩ : Fin N) ∈ S := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 : ((N - 1 : ℕ) + 1 : ℝ) = (N : ℝ) := by
          have hpos : 1 ≤ N := Nat.one_le_two_pow
          exact_mod_cast Nat.sub_add_cancel hpos
        change f z < -C + ((N - 1 : ℕ) + 1 : ℝ) * δ
        rw [h1, hNδ]
        linarith
      exact ⟨_, hlast⟩
    let k₀ := S.min' hS_ne
    have hk₀_lt : f z < -C + ((k₀ : ℕ) + 1 : ℝ) * δ :=
      (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    have hS_eq_Ici : S = Finset.Ici k₀ := by
      ext k
      rw [Finset.mem_Ici]
      refine ⟨Finset.min'_le S k, fun hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hle1 : ((k₀ : ℕ) + 1 : ℝ) ≤ ((k : ℕ) + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
      have hle2 : ((k₀ : ℕ) + 1 : ℝ) * δ ≤ ((k : ℕ) + 1 : ℝ) * δ :=
        mul_le_mul_of_nonneg_right hle1 hδ_pos.le
      change f z < -C + ((k : ℕ) + 1 : ℝ) * δ
      linarith
    have hS_card : S.card = N - (k₀ : ℕ) := by
      have hmap : S.map ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico (k₀ : ℕ) N := by
        ext m
        simp only [Finset.mem_map, Finset.mem_Ico, hS_eq_Ici, Finset.mem_Ici]
        exact ⟨fun ⟨k, hk, hkm⟩ ↦ hkm ▸ ⟨hk, k.isLt⟩, fun ⟨hm1, hm2⟩ ↦ ⟨⟨m, hm2⟩, hm1, rfl⟩⟩
      rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, Nat.card_Ico]
    have hcard_real : (S.card : ℝ) = (N : ℝ) - ((k₀ : ℕ) : ℝ) := by
      have hle : (k₀ : ℕ) ≤ N := k₀.isLt.le
      have hsum : S.card + (k₀ : ℕ) = N := by omega
      have hsumR : (S.card : ℝ) + ((k₀ : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hsum
      linarith
    have hfn_j : dyadicApprox f C n z = -C + ((k₀ : ℕ) : ℝ) * δ := by
      rw [hfn_eq, hcard_real]
      linarith [hNδ]
    have hS_lower : -C + ((k₀ : ℕ) : ℝ) * δ ≤ f z := by
      by_cases hk₀0 : (k₀ : ℕ) = 0
      · rw [hk₀0, Nat.cast_zero, zero_mul, add_zero]
        exact hfz_bdd.1
      · have hk₁_lt : (k₀ : ℕ) - 1 < N := lt_of_le_of_lt (Nat.sub_le _ _) k₀.isLt
        let k₁ : Fin N := ⟨(k₀ : ℕ) - 1, hk₁_lt⟩
        have hk₁_lt_k₀ : k₁ < k₀ := Nat.sub_lt (Nat.pos_of_ne_zero hk₀0) Nat.zero_lt_one
        have hk₁_not : k₁ ∉ S := fun hk₁_mem ↦
          not_lt.mpr (Finset.min'_le S k₁ hk₁_mem) hk₁_lt_k₀
        have h1 : ((k₁ : ℕ) + 1 : ℝ) = ((k₀ : ℕ) : ℝ) := by
          have hpos : 1 ≤ (k₀ : ℕ) := Nat.one_le_iff_ne_zero.mpr hk₀0
          exact_mod_cast Nat.sub_add_cancel hpos
        have hnot_lt : ¬ (f z < -C + ((k₁ : ℕ) + 1 : ℝ) * δ) := fun hlt ↦
          hk₁_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        rw [h1] at hnot_lt
        exact not_lt.mp hnot_lt
    rw [hfn_j, abs_sub_le_iff]
    constructor <;> linarith

private lemma integrable_dyadicApprox_term
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] {f : Z → ℝ} (hf : IsLowerSemianalytic f) (C : ℝ) (n : ℕ)
    (k : Fin (2 ^ n)) :
    Integrable (fun z ↦ (2 * C / ((2 ^ n : ℕ) : ℝ)) *
      (-(dyadicSublevel f C n k).indicator (fun _ ↦ (1 : ℝ)) z)) μ :=
  ((integrable_const (1 : ℝ)).indicator₀ ((hf _).nullMeasurableSet μ)).neg.const_mul _

private lemma integrable_dyadicApprox
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] {f : Z → ℝ} (hf : IsLowerSemianalytic f) (C : ℝ) (n : ℕ) :
    Integrable (dyadicApprox f C n) μ :=
  (integrable_const C).add (integrable_finsetSum _ fun k _ ↦
    integrable_dyadicApprox_term μ hf C n k)

private lemma integral_dyadicApprox
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] {f : Z → ℝ} (hf : IsLowerSemianalytic f) (C : ℝ) (n : ℕ) :
    ∫ z, dyadicApprox f C n z ∂μ =
      C * (μ Set.univ).toReal +
        ∑ k : Fin (2 ^ n), (2 * C / ((2 ^ n : ℕ) : ℝ)) *
          (-((μ (dyadicSublevel f C n k)).toReal)) := by
  have hint_term : ∀ k : Fin (2 ^ n),
      Integrable (fun z ↦ (2 * C / ((2 ^ n : ℕ) : ℝ)) *
        (-(dyadicSublevel f C n k).indicator (fun _ ↦ (1 : ℝ)) z)) μ :=
    integrable_dyadicApprox_term μ hf C n
  dsimp only [dyadicApprox]
  rw [integral_add (integrable_const C) (integrable_finsetSum _ fun k _ ↦ hint_term k),
    integral_const, smul_eq_mul, mul_comm _ C, Measure.real_def,
    integral_finsetSum _ fun k _ ↦ hint_term k]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnull : NullMeasurableSet (dyadicSublevel f C n k) μ := (hf _).nullMeasurableSet μ
  rw [integral_const_mul, integral_neg, integral_indicator₀ hnull, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real_def]

/-- **Bounded lower semianalytic kernel integration** (Bertsekas–Shreve Proposition 7.46): let $Y$
be a Suslin Borel space, let $Z$ be a Hausdorff space with measurable open sets, let
$\kappa : \mathrm{Kernel}\, Y\, Z$ be a finite kernel, and let $f : Z \to \mathbb{R}$ be a bounded
lower semianalytic function. Then $y \mapsto \int_Z f(z) \, d\kappa(y)(z)$ is lower semianalytic on
$Y$. -/
theorem isLowerSemianalytic_integral_kernel_of_bdd
    {Y Z : Type*} [TopologicalSpace Y] [IsSuslinSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (κ : ProbabilityTheory.Kernel Y Z) [ProbabilityTheory.IsFiniteKernel κ]
    {f : Z → ℝ} (hf : IsLowerSemianalytic f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    IsLowerSemianalytic (fun y ↦ ∫ z, f z ∂(κ y)) := by
  -- Step 1: Discharge the degenerate cases `IsEmpty Z` and `C = 0`.
  by_cases hZ : Nonempty Z
  swap
  · rw [not_nonempty_iff] at hZ
    have hint0 : (fun y ↦ ∫ z, f z ∂(κ y)) = fun _ ↦ 0 := by
      ext y
      simp [integral_of_isEmpty]
    rw [hint0]
    exact isLowerSemianalytic_const 0
  obtain ⟨z₀⟩ := hZ
  have hC_nonneg : 0 ≤ C := (abs_nonneg (f z₀)).trans (hC z₀)
  rcases eq_or_lt_of_le hC_nonneg with hC0 | hC_pos
  · have hf0 : f = 0 := by
      ext z
      have hz := hC z
      rw [← hC0, abs_nonpos_iff] at hz
      exact hz
    have hint0 : (fun y ↦ ∫ z, f z ∂(κ y)) = fun _ ↦ 0 := by
      ext y
      simp [hf0]
    rw [hint0]
    exact isLowerSemianalytic_const 0
  · -- Step 2: Each dyadic approximation integrates to a lower semianalytic function of `y`.
    have hfn_lsa : ∀ n, IsLowerSemianalytic (fun y ↦ ∫ z, dyadicApprox f C n z ∂(κ y)) := by
      intro n
      have heq_fn : (fun y ↦ ∫ z, dyadicApprox f C n z ∂(κ y)) = fun y ↦
          C * (κ y Set.univ).toReal +
            ∑ k : Fin (2 ^ n), (2 * C / ((2 ^ n : ℕ) : ℝ)) *
              (-((κ y (dyadicSublevel f C n k)).toReal)) :=
        funext fun y ↦ integral_dyadicApprox (κ y) hf C n
      rw [heq_fn]
      refine IsLowerSemianalytic.add ?_ (IsLowerSemianalytic.finset_sum _ fun k _ ↦ ?_)
      · exact Measurable.isLowerSemianalytic
          ((κ.measurable_coe MeasurableSet.univ).ennreal_toReal.const_mul C)
      · exact (isLowerSemianalytic_neg_kernel_toReal_apply (hf _) κ).const_mul (by positivity)
    -- Step 3: Pass to the pointwise limit as the dyadic mesh `2 * C / 2 ^ n → 0`.
    have htend_y : ∀ y,
        Tendsto (fun n ↦ ∫ z, dyadicApprox f C n z ∂(κ y)) atTop (𝓝 (∫ z, f z ∂(κ y))) := by
      intro y
      have hf_int : Integrable f (κ y) := hf.integrable_of_bdd (κ y) hC
      have hfn_int : ∀ n, Integrable (dyadicApprox f C n) (κ y) :=
        fun n ↦ integrable_dyadicApprox (κ y) hf C n
      have hbound : ∀ n, |∫ z, dyadicApprox f C n z ∂(κ y) - ∫ z, f z ∂(κ y)| ≤
          (2 * C / ((2 ^ n : ℕ) : ℝ)) * (κ y Set.univ).toReal := fun n ↦ by
        rw [← integral_sub (hfn_int n) hf_int]
        calc
          |∫ z, dyadicApprox f C n z - f z ∂(κ y)|
            = ‖∫ z, dyadicApprox f C n z - f z ∂(κ y)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ z, ‖dyadicApprox f C n z - f z‖ ∂(κ y) := norm_integral_le_integral_norm _
          _ = ∫ z, |dyadicApprox f C n z - f z| ∂(κ y) := by simp only [Real.norm_eq_abs]
          _ ≤ ∫ _ : Z, (2 * C / ((2 ^ n : ℕ) : ℝ)) ∂(κ y) :=
            integral_mono ((hfn_int n).sub hf_int).norm (integrable_const _)
              (abs_dyadicApprox_sub_le f hC_pos hC n)
          _ = (2 * C / ((2 ^ n : ℕ) : ℝ)) * (κ y Set.univ).toReal := by
            rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def]
      have hδ_tend : Tendsto
          (fun n ↦ (2 * C / ((2 ^ n : ℕ) : ℝ)) * (κ y Set.univ).toReal) atTop (𝓝 0) := by
        have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have heq_δ : (fun n : ℕ ↦ (2 * C / ((2 ^ n : ℕ) : ℝ)) * (κ y Set.univ).toReal) =
            fun n ↦ (2 * C * (κ y Set.univ).toReal) * (1 / 2 : ℝ) ^ n := by
          ext n
          rw [one_div, inv_pow, div_eq_mul_inv]
          push_cast
          ring
        rw [heq_δ]
        simpa only [mul_zero] using hpow.const_mul (2 * C * (κ y Set.univ).toReal)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa only [Real.norm_eq_abs] using hbound n) hδ_tend
    exact IsLowerSemianalytic.of_tendsto hfn_lsa htend_y

/-- **Kernel integration of integrable lower semianalytic functions**: if $Y$ is a Suslin Borel
space, $Z$ is a Hausdorff space with measurable open sets, $\kappa : \mathrm{Kernel}\, Y\, Z$ is a
finite kernel, and $f : Z \to \mathbb{R}$ is lower semianalytic and $\kappa(y)$-integrable for
every $y \in Y$, then $y \mapsto \int_Z f(z)\, d\kappa(y)(z)$ is lower semianalytic on $Y$. -/
theorem isLowerSemianalytic_integral_kernel
    {Y Z : Type*} [TopologicalSpace Y] [IsSuslinSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (κ : ProbabilityTheory.Kernel Y Z) [ProbabilityTheory.IsFiniteKernel κ]
    {f : Z → ℝ} (hf : IsLowerSemianalytic f) (hf_int : ∀ y, Integrable f (κ y)) :
    IsLowerSemianalytic (fun y ↦ ∫ z, f z ∂(κ y)) := by
  -- Step 1: Truncate `f` symmetrically to `[-m, m]` so each truncation is bounded and LSA.
  have _ : IsSuslinSpace Z := hf.isSuslinSpace
  let fm : ℕ → Z → ℝ := fun m z ↦ max (-(m : ℝ)) (min (f z) (m : ℝ))
  have hfm_lsa : ∀ m, IsLowerSemianalytic (fm m) := fun m ↦
    IsLowerSemianalytic.max (isLowerSemianalytic_const (-(m : ℝ)))
      (hf.min (isLowerSemianalytic_const (m : ℝ)))
  have hfm_bdd : ∀ m z, |fm m z| ≤ (m : ℝ) := fun m z ↦ by
    dsimp only [fm]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hfm_int_lsa : ∀ m, IsLowerSemianalytic (fun y ↦ ∫ z, fm m z ∂(κ y)) := fun m ↦
    isLowerSemianalytic_integral_kernel_of_bdd κ (hfm_lsa m) (hfm_bdd m)
  -- Step 2: Apply dominated convergence for each `y` and close under pointwise limits.
  have hfm_le_norm : ∀ m z, ‖fm m z‖ ≤ ‖f z‖ := fun m z ↦ by
    dsimp only [fm]
    simp only [Real.norm_eq_abs]
    rcases le_total (f z) (-(m : ℝ)) with h1 | h1
    · rw [min_eq_left (h1.trans (by linarith)), max_eq_left h1, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonpos (h1.trans (by linarith))]
      linarith
    · rcases le_total (f z) (m : ℝ) with h2 | h2
      · rw [min_eq_left h2, max_eq_right h1]
      · rw [min_eq_right h2, max_eq_right (by linarith), abs_of_nonneg (Nat.cast_nonneg m),
          abs_of_nonneg (h2.trans' (Nat.cast_nonneg m))]
        exact h2
  have hfm_tend : ∀ z, Tendsto (fun m ↦ fm m z) atTop (𝓝 (f z)) := fun z ↦ by
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈|f z|⌉₊) fun m hm ↦ ?_
    have hle : |f z| ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
    have hmem := abs_le.mp hle
    dsimp only [fm]
    rw [min_eq_left hmem.2, max_eq_right hmem.1]
  have htend_y : ∀ y, Tendsto (fun m ↦ ∫ z, fm m z ∂(κ y)) atTop (𝓝 (∫ z, f z ∂(κ y))) := by
    intro y
    exact tendsto_integral_of_dominated_convergence (fun z ↦ ‖f z‖)
      (fun m ↦ (hfm_lsa m).aestronglyMeasurable (κ y)) (hf_int y).norm
      (fun m ↦ .of_forall fun z ↦ hfm_le_norm m z) (.of_forall hfm_tend)
  exact IsLowerSemianalytic.of_tendsto hfm_int_lsa htend_y

end KernelIntegration

/-! ### Separating Examples on `ℝ` and `{0, 1} ^ (ℕ → ℕ)` -/

section Witnesses

private lemma preimage_neg_indicator_Ioi_neg_half {X : Type*} (A : Set X) :
    ((A.indicator fun _ ↦ (-1 : ℝ)) ⁻¹' Set.Ioi (-(1 / 2) : ℝ)) = Aᶜ := by
  ext x
  by_cases hx : x ∈ A
  · simp only [mem_preimage, indicator_of_mem hx, mem_Ioi, mem_compl_iff, hx, not_true_eq_false,
      iff_false, not_lt]
    norm_num
  · simp only [mem_preimage, indicator_of_notMem hx, mem_Ioi, mem_compl_iff, hx, not_false_eq_true,
      iff_true]
    norm_num

private lemma preimage_neg_indicator_Iio_neg_half {X : Type*} (A : Set X) :
    ((A.indicator fun _ ↦ (-1 : ℝ)) ⁻¹' Set.Iio (-(1 / 2) : ℝ)) = A := by
  ext x
  by_cases hx : x ∈ A
  · simp only [mem_preimage, indicator_of_mem hx, mem_Iio, hx, iff_true]
    norm_num
  · simp only [mem_preimage, indicator_of_notMem hx, mem_Iio, hx, iff_false, not_lt]
    norm_num

/-- Concrete Borel lower semianalytic witness on `ℝ`: the negative open-interval indicator
$-1_{(0, 1)}$ is lower semianalytic. -/
theorem isLowerSemianalytic_neg_indicator_Ioo :
    IsLowerSemianalytic ((Set.Ioo (0 : ℝ) 1).indicator fun _ ↦ (-1 : ℝ)) :=
  isLowerSemianalytic_neg_indicator isOpen_Ioo.measurableSet.analyticSet

/-- The negative open-interval indicator $-1_{(0, 1)}$ is not continuous on `ℝ`. -/
theorem not_continuous_neg_indicator_Ioo :
    ¬ Continuous ((Set.Ioo (0 : ℝ) 1).indicator fun _ ↦ (-1 : ℝ)) := by
  intro hcont
  have hopen : IsOpen
      (((Set.Ioo (0 : ℝ) 1).indicator fun _ ↦ (-1 : ℝ)) ⁻¹' Set.Ioi (-(1 / 2) : ℝ)) :=
    isOpen_Ioi.preimage hcont
  rw [preimage_neg_indicator_Ioi_neg_half, isOpen_compl_iff] at hopen
  have hmem : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← hopen.closure_eq, closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  exact lt_irrefl (0 : ℝ) hmem.1

/-- Concrete Borel lower semianalytic witness on `ℝ` that is neither lower semicontinuous nor
upper semicontinuous: $-1_{[0, 1)}$. -/
theorem isLowerSemianalytic_neg_indicator_Ico :
    IsLowerSemianalytic ((Set.Ico (0 : ℝ) 1).indicator fun _ ↦ (-1 : ℝ)) ∧
      ¬ LowerSemicontinuous ((Set.Ico (0 : ℝ) 1).indicator fun _ ↦ (-1 : ℝ)) ∧
      ¬ UpperSemicontinuous ((Set.Ico (0 : ℝ) 1).indicator fun _ ↦ (-1 : ℝ)) := by
  refine ⟨isLowerSemianalytic_neg_indicator measurableSet_Ico.analyticSet, ?_, ?_⟩
  · intro hlsc
    have hopen : IsOpen
        (((Set.Ico (0 : ℝ) 1).indicator fun _ ↦ (-1 : ℝ)) ⁻¹' Set.Ioi (-(1 / 2) : ℝ)) :=
      LowerSemicontinuous.isOpen_preimage hlsc (-(1 / 2) : ℝ)
    rw [preimage_neg_indicator_Ioi_neg_half, isOpen_compl_iff] at hopen
    have hmem : (1 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
      rw [← hopen.closure_eq, closure_Ico zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩
    exact lt_irrefl (1 : ℝ) hmem.2
  · intro husc
    have hopen : IsOpen
        (((Set.Ico (0 : ℝ) 1).indicator fun _ ↦ (-1 : ℝ)) ⁻¹' Set.Iio (-(1 / 2) : ℝ)) :=
      UpperSemicontinuous.isOpen_preimage husc (-(1 / 2) : ℝ)
    rw [preimage_neg_indicator_Iio_neg_half] at hopen
    have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
    have hneg : -(ε / 2) ∈ Set.Ico (0 : ℝ) 1 := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
      linarith)
    linarith [hneg.1]

private lemma exists_analyticSet_not_measurableSet_real :
    ∃ A : Set ℝ, AnalyticSet A ∧ ¬ MeasurableSet A := by
  obtain ⟨A, hAsig, hAnotpi⟩ :=
    Descriptive.exists_isProjectiveSigma_not_isProjectivePi_of_polish Cardinal.not_countable_real 1
  have hA_not_meas : ¬ MeasurableSet A := fun hAm ↦
    hAnotpi hAm.isProjectiveDelta_one.isProjectivePi
  exact ⟨A, Descriptive.isProjectiveSigma_one_iff_analyticSet.mp hAsig, hA_not_meas⟩

/-- Existence of a bounded lower semianalytic function on `ℝ` that is not Borel measurable. -/
theorem exists_isLowerSemianalytic_not_measurable_real :
    ∃ f : ℝ → ℝ, IsLowerSemianalytic f ∧ (∀ x, |f x| ≤ 1) ∧ ¬ Measurable f := by
  obtain ⟨A, hA_an, hA_not_meas⟩ := exists_analyticSet_not_measurableSet_real
  refine ⟨A.indicator fun _ ↦ (-1 : ℝ), isLowerSemianalytic_neg_indicator hA_an, fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ A <;> simp [hx]
  · intro hmeas
    apply hA_not_meas
    have heq : (A.indicator fun _ ↦ (-1 : ℝ)) ⁻¹' Set.Iio 0 = A := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx]
    simpa only [heq] using hmeas (measurableSet_Iio (a := (0 : ℝ)))

/-- Multiplication by `-1` does not preserve lower semianalyticity on `ℝ`: there exists a bounded
lower semianalytic function $f : \mathbb{R} \to \mathbb{R}$ whose negation $-f$ is not lower
semianalytic. -/
theorem exists_isLowerSemianalytic_not_neg_real :
    ∃ f : ℝ → ℝ, IsLowerSemianalytic f ∧ ¬ IsLowerSemianalytic (-f) := by
  obtain ⟨A, hA_an, hA_not_meas⟩ := exists_analyticSet_not_measurableSet_real
  refine ⟨A.indicator fun _ ↦ (-1 : ℝ), isLowerSemianalytic_neg_indicator hA_an, fun hneg ↦ ?_⟩
  have hneg_eq : -(A.indicator fun _ ↦ (-1 : ℝ)) = A.indicator fun _ ↦ (1 : ℝ) := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hneg_eq, isLowerSemianalytic_indicator_iff] at hneg
  exact hA_not_meas (hA_an.measurableSet_of_compl hneg)

/-- Non-Suslin counterexample showing the necessity of `IsSuslinSpace` in
`isLowerSemianalytic_const`: on the compact Hausdorff space $(\mathbb{N} \to \mathbb{N}) \to
\mathrm{Bool}$, the constant zero function is not lower semianalytic. -/
theorem not_isLowerSemianalytic_const_cantor_baire :
    ¬ IsLowerSemianalytic (fun _ : ((ℕ → ℕ) → Bool) ↦ (0 : ℝ)) := by
  intro h0
  have hsus : IsSuslinSpace ((ℕ → ℕ) → Bool) := h0.isSuslinSpace
  exact not_isSuslinSpace_cantor_baire.2.2.2 hsus

end Witnesses

end MeasureTheory
