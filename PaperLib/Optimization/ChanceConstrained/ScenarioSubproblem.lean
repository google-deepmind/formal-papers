module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Convex.Radon

/-!
# Scenario Optimization Subproblems, Radon Support Bound, and Non-Degeneracy

Reusable structural theory for convex scenario subproblems, support constraints, Radon's
theorem cardinality bound, and Campi–Garatti non-degeneracy:

1. **Scenario subproblems, unique minimizers, and support constraints**:
   `ChanceConstrained.scenarioFeasibleSet`, `ChanceConstrained.IsScenarioUniqueMinimizer`,
   `ChanceConstrained.scenarioSolution`, `ChanceConstrained.supportConstraints`,
   `ChanceConstrained.subsample`, and `ChanceConstrained.activeSupportEvent`, together with
   convexity, monotonicity, reindexing invariance, and active-constraint characterizations.
2. **Radon support-cardinality bound**: `ChanceConstrained.card_le_finrank_of_forall_erase_cost_lt`,
   `ChanceConstrained.card_supportConstraints_le_finrank`, and
   `ChanceConstrained.exists_subset_card_eq_finrank_isScenarioUniqueMinimizer`, proved on arbitrary
   finite-dimensional real vector spaces via Radon's theorem (`Convex.radon_partition`).
3. **Campi–Garatti non-degeneracy and support factorization**:
   `ChanceConstrained.IsScenarioNonDegenerate` and the exact support-set characterization
   `ChanceConstrained.supportConstraints_eq_iff_of_nonDegenerate`.

## Main declarations

- `ChanceConstrained.scenarioFeasibleSet`, `ChanceConstrained.convex_scenarioFeasibleSet`,
  `ChanceConstrained.IsScenarioUniqueMinimizer`, `ChanceConstrained.scenarioSolution`,
  `ChanceConstrained.supportConstraints`, `ChanceConstrained.subsample`,
  `ChanceConstrained.activeSupportEvent`,
  `ChanceConstrained.supportConstraints_eq_univ_iff_mem_activeSupportEvent`.
- `ChanceConstrained.card_le_finrank_of_forall_erase_cost_lt`,
  `ChanceConstrained.card_supportConstraints_le_finrank`,
  `ChanceConstrained.exists_subset_card_eq_finrank_isScenarioUniqueMinimizer`.
- `ChanceConstrained.IsScenarioNonDegenerate`,
  `ChanceConstrained.supportConstraints_eq_iff_of_nonDegenerate`.
-/

@[expose] public section

open MeasureTheory Set

namespace ChanceConstrained

/-! ### 1. Scenario subproblems, unique minimizers, and support constraints -/

section Subproblem

variable {X Ξ : Type*}

/-- Subproblem feasible set `{x ∈ Xset | ∀ i ∈ I, g x (D i) ≤ 0}` for sample `D : Fin m → Ξ`
restricted to index subset `I : Finset (Fin m)`. -/
def scenarioFeasibleSet (Xset : Set X) (g : X → Ξ → ℝ) {m : ℕ} (D : Fin m → Ξ)
    (I : Finset (Fin m)) : Set X :=
  {x ∈ Xset | ∀ i ∈ I, g x (D i) ≤ 0}

/-- Definitional unfolding of `scenarioFeasibleSet`. -/
theorem scenarioFeasibleSet_def (Xset : Set X) (g : X → Ξ → ℝ) {m : ℕ} (D : Fin m → Ξ)
    (I : Finset (Fin m)) :
    scenarioFeasibleSet Xset g D I = {x ∈ Xset | ∀ i ∈ I, g x (D i) ≤ 0} := rfl

@[simp, grind =]
theorem mem_scenarioFeasibleSet_iff {Xset : Set X} {g : X → Ξ → ℝ} {m : ℕ} {D : Fin m → Ξ}
    {I : Finset (Fin m)} {x : X} :
    x ∈ scenarioFeasibleSet Xset g D I ↔ x ∈ Xset ∧ ∀ i ∈ I, g x (D i) ≤ 0 := Iff.rfl

@[simp, grind =]
theorem scenarioFeasibleSet_empty (Xset : Set X) (g : X → Ξ → ℝ) {m : ℕ} (D : Fin m → Ξ) :
    scenarioFeasibleSet Xset g D ∅ = Xset := by
  ext x
  simp

/-- Antitonicity of `scenarioFeasibleSet` in the constraint index set `I`. -/
theorem scenarioFeasibleSet_antitone {Xset : Set X} {g : X → Ξ → ℝ} {m : ℕ} {D : Fin m → Ξ}
    {I K : Finset (Fin m)} (hIK : I ⊆ K) :
    scenarioFeasibleSet Xset g D K ⊆ scenarioFeasibleSet Xset g D I :=
  fun _ hx ↦ ⟨hx.1, fun i hi ↦ hx.2 i (hIK hi)⟩

/-- Convexity of `scenarioFeasibleSet` when `Xset` is convex and each `x ↦ g x δ` is convex on
`Xset`. -/
theorem convex_scenarioFeasibleSet [AddCommMonoid X] [Module ℝ X] {Xset : Set X}
    (hX : Convex ℝ Xset) {g : X → Ξ → ℝ} (hg : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ)) {m : ℕ}
    (D : Fin m → Ξ) (I : Finset (Fin m)) :
    Convex ℝ (scenarioFeasibleSet Xset g D I) := by
  have heq : scenarioFeasibleSet Xset g D I =
      Xset ∩ ⋂ i ∈ I, {x ∈ Xset | g x (D i) ≤ 0} := by
    ext x
    simp only [mem_scenarioFeasibleSet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨hx.1, fun i _ ↦ ⟨hx.1, hx.2 i ‹_›⟩⟩,
      fun hx ↦ ⟨hx.1, fun i hi ↦ (hx.2 i hi).2⟩⟩
  rw [heq]
  exact hX.inter (convex_iInter₂ fun i _ ↦ (hg (D i)).convex_le 0)

/-- Predicate stating that `xStar` is the unique minimizer of `J` over
`scenarioFeasibleSet Xset g D I`. -/
def IsScenarioUniqueMinimizer (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ) {m : ℕ}
    (D : Fin m → Ξ) (I : Finset (Fin m)) (xStar : X) : Prop :=
  xStar ∈ scenarioFeasibleSet Xset g D I ∧
    ∀ y ∈ scenarioFeasibleSet Xset g D I, y ≠ xStar → J xStar < J y

/-- Definitional unfolding of `IsScenarioUniqueMinimizer`. -/
theorem isScenarioUniqueMinimizer_def (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ) {m : ℕ}
    (D : Fin m → Ξ) (I : Finset (Fin m)) (xStar : X) :
    IsScenarioUniqueMinimizer Xset J g D I xStar ↔
      xStar ∈ scenarioFeasibleSet Xset g D I ∧
        ∀ y ∈ scenarioFeasibleSet Xset g D I, y ≠ xStar → J xStar < J y := Iff.rfl

@[simp, grind =]
theorem isScenarioUniqueMinimizer_iff {Xset : Set X} {J : X → ℝ} {g : X → Ξ → ℝ} {m : ℕ}
    {D : Fin m → Ξ} {I : Finset (Fin m)} {xStar : X} :
    IsScenarioUniqueMinimizer Xset J g D I xStar ↔
      xStar ∈ scenarioFeasibleSet Xset g D I ∧
        ∀ y ∈ scenarioFeasibleSet Xset g D I, y ≠ xStar → J xStar < J y := Iff.rfl

/-- Membership in `scenarioFeasibleSet` from `IsScenarioUniqueMinimizer`. -/
theorem IsScenarioUniqueMinimizer.mem_scenarioFeasibleSet {Xset : Set X} {J : X → ℝ}
    {g : X → Ξ → ℝ} {m : ℕ} {D : Fin m → Ξ} {I : Finset (Fin m)} {xStar : X}
    (hx : IsScenarioUniqueMinimizer Xset J g D I xStar) :
    xStar ∈ scenarioFeasibleSet Xset g D I :=
  hx.1

/-- Non-strict optimality `J xStar ≤ J y` over `scenarioFeasibleSet Xset g D I`. -/
theorem IsScenarioUniqueMinimizer.cost_le {Xset : Set X} {J : X → ℝ} {g : X → Ξ → ℝ} {m : ℕ}
    {D : Fin m → Ξ} {I : Finset (Fin m)} {xStar : X}
    (hx : IsScenarioUniqueMinimizer Xset J g D I xStar) {y : X}
    (hy : y ∈ scenarioFeasibleSet Xset g D I) :
    J xStar ≤ J y := by
  rcases eq_or_ne y xStar with rfl | hne
  · exact le_rfl
  · exact (hx.2 y hy hne).le

/-- Uniqueness of a point satisfying `IsScenarioUniqueMinimizer`. -/
theorem IsScenarioUniqueMinimizer.eq_of_isScenarioUniqueMinimizer {Xset : Set X} {J : X → ℝ}
    {g : X → Ξ → ℝ} {m : ℕ} {D : Fin m → Ξ} {I : Finset (Fin m)} {x₁ x₂ : X}
    (hx₁ : IsScenarioUniqueMinimizer Xset J g D I x₁)
    (hx₂ : IsScenarioUniqueMinimizer Xset J g D I x₂) :
    x₁ = x₂ := by
  by_contra hne
  exact (hx₁.2 x₂ hx₂.1 (Ne.symm hne)).not_gt (hx₂.2 x₁ hx₁.1 hne)

/-- Adding satisfied constraints preserves the unique minimizer. -/
theorem IsScenarioUniqueMinimizer.mono_of_mem {Xset : Set X} {J : X → ℝ} {g : X → Ξ → ℝ}
    {m : ℕ} {D : Fin m → Ξ} {I K : Finset (Fin m)} (hIK : I ⊆ K) {xStar : X}
    (hxI : IsScenarioUniqueMinimizer Xset J g D I xStar)
    (hxK : xStar ∈ scenarioFeasibleSet Xset g D K) :
    IsScenarioUniqueMinimizer Xset J g D K xStar :=
  ⟨hxK, fun y hy hne ↦ hxI.2 y (scenarioFeasibleSet_antitone hIK hy) hne⟩

/-- Selected unique minimizer of `J` over `scenarioFeasibleSet Xset g D I` when one exists, and an
arbitrary element of `X` otherwise. -/
noncomputable def scenarioSolution [Nonempty X] (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ)
    {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) : X :=
  @dite _ (∃ x, IsScenarioUniqueMinimizer Xset J g D I x) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ Classical.arbitrary X)

/-- Definitional unfolding of `scenarioSolution`. -/
theorem scenarioSolution_def [Nonempty X] (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ) {m : ℕ}
    (D : Fin m → Ξ) (I : Finset (Fin m)) :
    scenarioSolution Xset J g D I =
      @dite _ (∃ x, IsScenarioUniqueMinimizer Xset J g D I x) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ Classical.arbitrary X) := rfl

/-- Specification of `scenarioSolution` when a unique minimizer exists. -/
theorem scenarioSolution_spec [Nonempty X] {Xset : Set X} {J : X → ℝ} {g : X → Ξ → ℝ} {m : ℕ}
    {D : Fin m → Ξ} {I : Finset (Fin m)}
    (h : ∃ x, IsScenarioUniqueMinimizer Xset J g D I x) :
    IsScenarioUniqueMinimizer Xset J g D I (scenarioSolution Xset J g D I) := by
  rw [scenarioSolution_def]
  split_ifs
  exact h.choose_spec

/-- Characterization `scenarioSolution Xset J g D I = xStar` from `IsScenarioUniqueMinimizer`. -/
theorem scenarioSolution_eq_of_isScenarioUniqueMinimizer [Nonempty X] {Xset : Set X} {J : X → ℝ}
    {g : X → Ξ → ℝ} {m : ℕ} {D : Fin m → Ξ} {I : Finset (Fin m)} {xStar : X}
    (hx : IsScenarioUniqueMinimizer Xset J g D I xStar) :
    scenarioSolution Xset J g D I = xStar :=
  (scenarioSolution_spec ⟨xStar, hx⟩).eq_of_isScenarioUniqueMinimizer hx

/-- Strict cost decrease when passing to a subcollection `I ⊆ K` changes `scenarioSolution`. -/
theorem cost_scenarioSolution_lt_of_ne [Nonempty X] {Xset : Set X} {J : X → ℝ} {g : X → Ξ → ℝ}
    {m : ℕ} {D : Fin m → Ξ} {I K : Finset (Fin m)} (hIK : I ⊆ K)
    (hI : ∃ x, IsScenarioUniqueMinimizer Xset J g D I x)
    (hK : ∃ x, IsScenarioUniqueMinimizer Xset J g D K x)
    (hne : scenarioSolution Xset J g D I ≠ scenarioSolution Xset J g D K) :
    J (scenarioSolution Xset J g D I) < J (scenarioSolution Xset J g D K) :=
  (scenarioSolution_spec hI).2 _
    (scenarioFeasibleSet_antitone hIK (scenarioSolution_spec hK).1) hne.symm

/-- Support constraint indices of sample `D : Fin m → Ξ`: indices `i` whose removal invalidates
`scenarioSolution Xset J g D Finset.univ` as unique minimizer on `Finset.univ.erase i`. -/
noncomputable def supportConstraints [Nonempty X] (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ)
    {m : ℕ} (D : Fin m → Ξ) : Finset (Fin m) :=
  @Finset.filter (Fin m)
    (fun i ↦ ¬ IsScenarioUniqueMinimizer Xset J g D (Finset.univ.erase i)
      (scenarioSolution Xset J g D Finset.univ))
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional unfolding of `supportConstraints`. -/
theorem supportConstraints_def [Nonempty X] (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ) {m : ℕ}
    (D : Fin m → Ξ) :
    supportConstraints Xset J g D =
      @Finset.filter (Fin m)
        (fun i ↦ ¬ IsScenarioUniqueMinimizer Xset J g D (Finset.univ.erase i)
          (scenarioSolution Xset J g D Finset.univ))
        (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl

@[simp, grind =]
theorem mem_supportConstraints_iff [Nonempty X] {Xset : Set X} {J : X → ℝ} {g : X → Ξ → ℝ}
    {m : ℕ} {D : Fin m → Ξ} {i : Fin m} :
    i ∈ supportConstraints Xset J g D ↔
      ¬ IsScenarioUniqueMinimizer Xset J g D (Finset.univ.erase i)
        (scenarioSolution Xset J g D Finset.univ) := by
  simp [supportConstraints_def]

/-- Order-preserving restriction of sample `D : Fin m → Ξ` to subset `I : Finset (Fin m)`,
indexed by `Fin I.card` via `I.orderIsoOfFin rfl`. -/
def subsample {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) : Fin I.card → Ξ :=
  fun j ↦ D (I.orderIsoOfFin rfl j)

/-- Definitional unfolding of `subsample`. -/
theorem subsample_def {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) :
    subsample D I = fun j ↦ D (I.orderIsoOfFin rfl j) := rfl

@[simp, grind =]
theorem subsample_apply {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) (j : Fin I.card) :
    subsample D I j = D (I.orderIsoOfFin rfl j) := rfl

/-- Image of `Finset.univ` under `I.orderIsoOfFin rfl` equals `I`. -/
theorem image_univ_orderIsoOfFin {m : ℕ} (I : Finset (Fin m)) :
    Finset.univ.image (fun j : Fin I.card ↦ (I.orderIsoOfFin rfl j : Fin m)) = I := by
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (I.orderIsoOfFin rfl j).property, fun hi ↦ ?_⟩
  exact ⟨(I.orderIsoOfFin rfl).symm ⟨i, hi⟩, by simp⟩

/-- Reindexing invariance of `scenarioFeasibleSet` along any index map `e : Fin k → Fin m`. -/
theorem scenarioFeasibleSet_comp_eq (Xset : Set X) (g : X → Ξ → ℝ) {k m : ℕ} (D : Fin m → Ξ)
    (e : Fin k → Fin m) (S : Finset (Fin k)) :
    scenarioFeasibleSet Xset g (D ∘ e) S = scenarioFeasibleSet Xset g D (S.image e) := by
  ext x
  simp

/-- Reindexing invariance of `IsScenarioUniqueMinimizer` along `e : Fin k → Fin m`. -/
theorem isScenarioUniqueMinimizer_comp_iff (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ) {k m : ℕ}
    (D : Fin m → Ξ) (e : Fin k → Fin m) (S : Finset (Fin k)) (xStar : X) :
    IsScenarioUniqueMinimizer Xset J g (D ∘ e) S xStar ↔
      IsScenarioUniqueMinimizer Xset J g D (S.image e) xStar := by
  simp only [isScenarioUniqueMinimizer_iff, scenarioFeasibleSet_comp_eq]

/-- Reindexing invariance of `scenarioSolution` along `e : Fin k → Fin m`. -/
theorem scenarioSolution_comp_eq [Nonempty X] (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ)
    {k m : ℕ} (D : Fin m → Ξ) (e : Fin k → Fin m) (S : Finset (Fin k)) :
    scenarioSolution Xset J g (D ∘ e) S = scenarioSolution Xset J g D (S.image e) := by
  by_cases h : ∃ x, IsScenarioUniqueMinimizer Xset J g (D ∘ e) S x
  · have h' : ∃ x, IsScenarioUniqueMinimizer Xset J g D (S.image e) x := by
      simpa only [isScenarioUniqueMinimizer_comp_iff] using h
    exact ((scenarioSolution_spec h').eq_of_isScenarioUniqueMinimizer
      ((isScenarioUniqueMinimizer_comp_iff Xset J g D e S _).mp
        (scenarioSolution_spec h))).symm
  · have h' : ¬ ∃ x, IsScenarioUniqueMinimizer Xset J g D (S.image e) x := by
      simpa only [isScenarioUniqueMinimizer_comp_iff] using h
    rw [scenarioSolution_def, scenarioSolution_def]
    split_ifs
    rfl

/-- Full-set feasible region of `subsample D I` equals `scenarioFeasibleSet Xset g D I`. -/
@[simp, grind =]
theorem scenarioFeasibleSet_subsample_univ (Xset : Set X) (g : X → Ξ → ℝ) {m : ℕ}
    (D : Fin m → Ξ) (I : Finset (Fin m)) :
    scenarioFeasibleSet Xset g (subsample D I) Finset.univ = scenarioFeasibleSet Xset g D I :=
  (scenarioFeasibleSet_comp_eq Xset g D _ Finset.univ).trans (by rw [image_univ_orderIsoOfFin])

/-- Full-sample `scenarioSolution` of `subsample D I` equals `scenarioSolution Xset J g D I`. -/
@[simp, grind =]
theorem scenarioSolution_subsample_univ [Nonempty X] (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ)
    {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) :
    scenarioSolution Xset J g (subsample D I) Finset.univ = scenarioSolution Xset J g D I :=
  (scenarioSolution_comp_eq Xset J g D _ Finset.univ).trans (by rw [image_univ_orderIsoOfFin])

/-- Event of `k`-samples whose every constraint is strictly violated by the corresponding
leave-one-out solution. -/
def activeSupportEvent [Nonempty X] (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ) (k : ℕ) :
    Set (Fin k → Ξ) :=
  {D' : Fin k → Ξ | ∀ i : Fin k,
    0 < g (scenarioSolution Xset J g D' (Finset.univ.erase i)) (D' i)}

/-- Definitional unfolding of `activeSupportEvent`. -/
theorem activeSupportEvent_def [Nonempty X] (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ) (k : ℕ) :
    activeSupportEvent Xset J g k =
      {D' : Fin k → Ξ | ∀ i : Fin k,
        0 < g (scenarioSolution Xset J g D' (Finset.univ.erase i)) (D' i)} := rfl

@[simp, grind =]
theorem mem_activeSupportEvent_iff [Nonempty X] {Xset : Set X} {J : X → ℝ} {g : X → Ξ → ℝ}
    {k : ℕ} {D' : Fin k → Ξ} :
    D' ∈ activeSupportEvent Xset J g k ↔
      ∀ i : Fin k, 0 < g (scenarioSolution Xset J g D' (Finset.univ.erase i)) (D' i) := Iff.rfl

/-- When `D'` and all its single-element removals admit unique minimizers, every constraint is a
support constraint if and only if `D' ∈ activeSupportEvent Xset J g k`. -/
theorem supportConstraints_eq_univ_iff_mem_activeSupportEvent [Nonempty X] {Xset : Set X}
    {J : X → ℝ} {g : X → Ξ → ℝ} {k : ℕ} {D' : Fin k → Ξ}
    (huniv : ∃ x, IsScenarioUniqueMinimizer Xset J g D' Finset.univ x)
    (herase : ∀ i : Fin k, ∃ x, IsScenarioUniqueMinimizer Xset J g D' (Finset.univ.erase i) x) :
    supportConstraints Xset J g D' = Finset.univ ↔ D' ∈ activeSupportEvent Xset J g k := by
  rw [Finset.eq_univ_iff_forall, mem_activeSupportEvent_iff]
  refine forall_congr' fun i ↦ ?_
  rw [mem_supportConstraints_iff]
  have hx_univ := scenarioSolution_spec huniv
  have hx_erase := scenarioSolution_spec (herase i)
  constructor
  · intro hnot
    by_contra hle
    push Not at hle
    have hmem : scenarioSolution Xset J g D' (Finset.univ.erase i) ∈
        scenarioFeasibleSet Xset g D' Finset.univ := by
      refine ⟨hx_erase.1.1, fun j _ ↦ ?_⟩
      rcases eq_or_ne j i with rfl | hne
      · exact hle
      · exact hx_erase.1.2 j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
    have hmin : IsScenarioUniqueMinimizer Xset J g D' Finset.univ
        (scenarioSolution Xset J g D' (Finset.univ.erase i)) :=
      hx_erase.mono_of_mem (Finset.erase_subset i Finset.univ) hmem
    have heq : scenarioSolution Xset J g D' (Finset.univ.erase i) =
        scenarioSolution Xset J g D' Finset.univ :=
      hmin.eq_of_isScenarioUniqueMinimizer hx_univ
    exact hnot (heq ▸ hx_erase)
  · intro hpos hmin
    have heq : scenarioSolution Xset J g D' (Finset.univ.erase i) =
        scenarioSolution Xset J g D' Finset.univ :=
      hx_erase.eq_of_isScenarioUniqueMinimizer hmin
    have hle : g (scenarioSolution Xset J g D' Finset.univ) (D' i) ≤ 0 :=
      hx_univ.1.2 i (Finset.mem_univ i)
    rw [heq] at hpos
    exact hpos.not_ge hle

end Subproblem

/-! ### 2. Radon support-cardinality bound -/

section RadonBound

variable {X Ξ : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

/-- **Calafiore–Campi / Radon active-support bound**: in a finite-dimensional real vector space
`X`, if `Xset` is convex, `J` and each `x ↦ g x δ` are convex on `Xset`, `xStar` minimizes `J`
over `scenarioFeasibleSet Xset g D K`, and for every `i ∈ T` (`T ⊆ K`) there exists a point in
`scenarioFeasibleSet Xset g D (K.erase i)` with strictly smaller cost than `J xStar`, then
`T.card ≤ Module.finrank ℝ X`. -/
theorem card_le_finrank_of_forall_erase_cost_lt {Xset : Set X} (hX : Convex ℝ Xset)
    {J : X → ℝ} (hJ : ConvexOn ℝ Xset J) {g : X → Ξ → ℝ}
    (hg : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ)) {m : ℕ} {D : Fin m → Ξ}
    {K T : Finset (Fin m)} (_hTK : T ⊆ K) {xStar : X}
    (hx_mem : xStar ∈ scenarioFeasibleSet Xset g D K)
    (hx_opt : ∀ y ∈ scenarioFeasibleSet Xset g D K, J xStar ≤ J y)
    (herase : ∀ i ∈ T, ∃ y ∈ scenarioFeasibleSet Xset g D (K.erase i), J y < J xStar) :
    T.card ≤ Module.finrank ℝ X := by
  have _ := hX
  by_contra hgt
  push Not at hgt
  obtain ⟨T₀, hT₀T, hT₀_card⟩ := Finset.exists_subset_card_eq hgt
  let p : Option T₀ → X := fun q ↦
    match q with
    | none => xStar
    | some i => (herase i.val (hT₀T i.property)).choose
  have hp_spec : ∀ i : T₀,
      p (some i) ∈ scenarioFeasibleSet Xset g D (K.erase i.val) ∧ J (p (some i)) < J xStar :=
    fun i ↦ (herase i.val (hT₀T i.property)).choose_spec
  have hcard : Fintype.card (Option T₀) = Module.finrank ℝ X + 2 := by
    rw [Fintype.card_option, Fintype.card_coe, hT₀_card]
  have hnot_ind : ¬ AffineIndependent ℝ p := by
    rw [← finrank_vectorSpan_le_iff_not_affineIndependent ℝ p hcard]
    exact Submodule.finrank_le (vectorSpan ℝ (Set.range p))
  obtain ⟨A, z, hzA, hzAc⟩ := Convex.radon_partition hnot_ind
  classical
  let B : Set (Option T₀) := if none ∈ A then Aᶜ else A
  let B' : Set (Option T₀) := if none ∈ A then A else Aᶜ
  have hnone_B : none ∉ B := by
    dsimp only [B]
    split_ifs with h <;> simp [h]
  have hzB : z ∈ convexHull ℝ (p '' B) := by
    dsimp only [B]
    split_ifs <;> assumption
  have hzB' : z ∈ convexHull ℝ (p '' B') := by
    dsimp only [B']
    split_ifs <;> assumption
  have hBB' : ∀ q : Option T₀, q ∈ B → q ∉ B' := by
    intro q hq
    dsimp only [B, B'] at hq ⊢
    split_ifs at hq ⊢ <;> simp_all
  have hz_lt_set : z ∈ {x ∈ Xset | J x < J xStar} := by
    refine convexHull_min ?_ (hJ.convex_lt (J xStar)) hzB
    rintro _ ⟨q, hq, rfl⟩
    cases q with
    | none => exact absurd hq hnone_B
    | some i => exact ⟨(hp_spec i).1.1, (hp_spec i).2⟩
  have hz_feas : z ∈ scenarioFeasibleSet Xset g D K := by
    refine ⟨hz_lt_set.1, fun k hk ↦ ?_⟩
    have hCk : Convex ℝ {x ∈ Xset | g x (D k) ≤ 0} := (hg (D k)).convex_le 0
    by_cases hkT : k ∈ T₀
    · let qk : Option T₀ := some ⟨k, hkT⟩
      by_cases hqkB : qk ∈ B
      · have hmem : z ∈ {x ∈ Xset | g x (D k) ≤ 0} := by
          refine convexHull_min ?_ hCk hzB'
          rintro _ ⟨q, hq, rfl⟩
          cases q with
          | none => exact ⟨hx_mem.1, hx_mem.2 k hk⟩
          | some i =>
            have hne : i.val ≠ k := by
              intro heq
              have hqi : (some i : Option T₀) = qk := by
                simp only [qk, Option.some.injEq]
                exact Subtype.ext heq
              exact hBB' qk hqkB (hqi ▸ hq)
            exact ⟨(hp_spec i).1.1, (hp_spec i).1.2 k (Finset.mem_erase.mpr ⟨hne.symm, hk⟩)⟩
        exact hmem.2
      · have hmem : z ∈ {x ∈ Xset | g x (D k) ≤ 0} := by
          refine convexHull_min ?_ hCk hzB
          rintro _ ⟨q, hq, rfl⟩
          cases q with
          | none => exact absurd hq hnone_B
          | some i =>
            have hne : i.val ≠ k := by
              intro heq
              have hqi : (some i : Option T₀) = qk := by
                simp only [qk, Option.some.injEq]
                exact Subtype.ext heq
              exact hqkB (hqi ▸ hq)
            exact ⟨(hp_spec i).1.1, (hp_spec i).1.2 k (Finset.mem_erase.mpr ⟨hne.symm, hk⟩)⟩
        exact hmem.2
    · have hmem : z ∈ {x ∈ Xset | g x (D k) ≤ 0} := by
        refine convexHull_min ?_ hCk hzB
        rintro _ ⟨q, hq, rfl⟩
        cases q with
        | none => exact absurd hq hnone_B
        | some i =>
          have hne : k ≠ i.val := fun heq ↦ hkT (heq ▸ i.property)
          exact ⟨(hp_spec i).1.1, (hp_spec i).1.2 k (Finset.mem_erase.mpr ⟨hne, hk⟩)⟩
      exact hmem.2
  exact hz_lt_set.2.not_ge (hx_opt z hz_feas)

/-- **Support-constraint cardinality bound**: in a finite-dimensional real vector space `X`, under
convexity of `Xset`, `J`, and `g · δ`, if the full-sample problem and all single-constraint
removals admit unique minimizers, then `(supportConstraints Xset J g D).card ≤ Module.finrank ℝ X`.
-/
theorem card_supportConstraints_le_finrank {Xset : Set X} (hX : Convex ℝ Xset) {J : X → ℝ}
    (hJ : ConvexOn ℝ Xset J) {g : X → Ξ → ℝ} (hg : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    {m : ℕ} {D : Fin m → Ξ}
    (huniv : ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x)
    (herase : ∀ i : Fin m, ∃ x, IsScenarioUniqueMinimizer Xset J g D (Finset.univ.erase i) x) :
    (supportConstraints Xset J g D).card ≤ Module.finrank ℝ X := by
  have hx := scenarioSolution_spec huniv
  refine card_le_finrank_of_forall_erase_cost_lt hX hJ hg (Finset.subset_univ _) hx.1
    (fun _ hy ↦ hx.cost_le hy) fun i hi ↦ ?_
  rw [mem_supportConstraints_iff] at hi
  have hx_er := scenarioSolution_spec (herase i)
  have hne : scenarioSolution Xset J g D (Finset.univ.erase i) ≠
      scenarioSolution Xset J g D Finset.univ := fun heq ↦ hi (heq ▸ hx_er)
  exact ⟨scenarioSolution Xset J g D (Finset.univ.erase i), hx_er.1,
    cost_scenarioSolution_lt_of_ne (Finset.erase_subset i Finset.univ) (herase i) huniv hne⟩

/-- **Existence of an exact `finrank`-sized support subsample**: when `Module.finrank ℝ X ≤ m` and
every subsample of size at least `Module.finrank ℝ X` admits a unique minimizer, there exists a
subset `I : Finset (Fin m)` of cardinality `Module.finrank ℝ X` whose unique minimizer coincides
with the full-sample solution. -/
theorem exists_subset_card_eq_finrank_isScenarioUniqueMinimizer {Xset : Set X}
    (hX : Convex ℝ Xset) {J : X → ℝ} (hJ : ConvexOn ℝ Xset J) {g : X → Ξ → ℝ}
    (hg : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ)) {m : ℕ} (hm : Module.finrank ℝ X ≤ m)
    {D : Fin m → Ξ}
    (huniq : ∀ I : Finset (Fin m), Module.finrank ℝ X ≤ I.card →
      ∃ x, IsScenarioUniqueMinimizer Xset J g D I x) :
    ∃ I : Finset (Fin m), I.card = Module.finrank ℝ X ∧
      IsScenarioUniqueMinimizer Xset J g D I (scenarioSolution Xset J g D Finset.univ) := by
  classical
  let xStar := scenarioSolution Xset J g D Finset.univ
  have hx_univ : IsScenarioUniqueMinimizer Xset J g D Finset.univ xStar :=
    scenarioSolution_spec (huniq Finset.univ (by simpa using hm))
  let Cands : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun I ↦
      Module.finrank ℝ X ≤ I.card ∧ IsScenarioUniqueMinimizer Xset J g D I xStar
  have hne : Cands.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hm, hx_univ⟩⟩
  obtain ⟨I, hI_mem, hI_min⟩ := Finset.exists_min_image Cands Finset.card hne
  obtain ⟨_, hI_ge, hI_opt⟩ := Finset.mem_filter.mp hI_mem
  refine ⟨I, le_antisymm ?_ hI_ge, hI_opt⟩
  by_contra hgt
  push Not at hgt
  have hle := card_le_finrank_of_forall_erase_cost_lt hX hJ hg Finset.Subset.rfl hI_opt.1
    (fun _ hy ↦ hI_opt.cost_le hy) fun i hi ↦ ?_
  · exact hgt.not_ge hle
  · have hcard_er : Module.finrank ℝ X ≤ (I.erase i).card := by
      rw [Finset.card_erase_of_mem hi]
      omega
    obtain ⟨y, hy⟩ := huniq (I.erase i) hcard_er
    have hy_ne : y ≠ xStar := by
      intro heq
      have hmem_er : I.erase i ∈ Cands :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_er, heq ▸ hy⟩
      have hmin_le := hI_min (I.erase i) hmem_er
      rw [Finset.card_erase_of_mem hi] at hmin_le
      omega
    exact ⟨y, hy.1, hy.2 xStar (scenarioFeasibleSet_antitone (Finset.erase_subset i I) hI_opt.1)
      hy_ne.symm⟩

end RadonBound

/-! ### 3. Campi–Garatti non-degeneracy and support factorization -/

section NonDegenerate

variable {X Ξ : Type*}

/-- Campi–Garatti non-degeneracy condition at support bound `d`: for every sample size `m ≥ d`,
for `Phat^m`-almost every multisample `D : Fin m → Ξ`, keeping only `supportConstraints Xset J g D`
retains `scenarioSolution Xset J g D Finset.univ` as unique minimizer. -/
def IsScenarioNonDegenerate [Nonempty X] [MeasurableSpace Ξ] (Xset : Set X) (J : X → ℝ)
    (g : X → Ξ → ℝ) (Phat : Measure Ξ) (d : ℕ) : Prop :=
  ∀ m ≥ d, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
    IsScenarioUniqueMinimizer Xset J g D (supportConstraints Xset J g D)
      (scenarioSolution Xset J g D Finset.univ)

/-- Definitional unfolding of `IsScenarioNonDegenerate`. -/
theorem isScenarioNonDegenerate_def [Nonempty X] [MeasurableSpace Ξ] (Xset : Set X) (J : X → ℝ)
    (g : X → Ξ → ℝ) (Phat : Measure Ξ) (d : ℕ) :
    IsScenarioNonDegenerate Xset J g Phat d ↔
      ∀ m ≥ d, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
        IsScenarioUniqueMinimizer Xset J g D (supportConstraints Xset J g D)
          (scenarioSolution Xset J g D Finset.univ) := Iff.rfl

@[simp, grind =]
theorem isScenarioNonDegenerate_iff [Nonempty X] [MeasurableSpace Ξ] {Xset : Set X} {J : X → ℝ}
    {g : X → Ξ → ℝ} {Phat : Measure Ξ} {d : ℕ} :
    IsScenarioNonDegenerate Xset J g Phat d ↔
      ∀ m ≥ d, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
        IsScenarioUniqueMinimizer Xset J g D (supportConstraints Xset J g D)
          (scenarioSolution Xset J g D Finset.univ) := Iff.rfl

/-- **Exact support-set factorization**: for a non-degenerate sample `D` admitting unique
minimizers on `Finset.univ` and `I`, `supportConstraints Xset J g D = I` holds if and only if
every constraint of `subsample D I` is a support constraint and `scenarioSolution Xset J g D I`
satisfies all remaining constraints `j ∉ I`. -/
theorem supportConstraints_eq_iff_of_nonDegenerate [Nonempty X] {Xset : Set X} {J : X → ℝ}
    {g : X → Ξ → ℝ} {m : ℕ} {D : Fin m → Ξ} {I : Finset (Fin m)}
    (huniv : ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x)
    (hI : ∃ x, IsScenarioUniqueMinimizer Xset J g D I x)
    (hnd : IsScenarioUniqueMinimizer Xset J g D (supportConstraints Xset J g D)
      (scenarioSolution Xset J g D Finset.univ)) :
    supportConstraints Xset J g D = I ↔
      supportConstraints Xset J g (subsample D I) = Finset.univ ∧
        ∀ j ∉ I, g (scenarioSolution Xset J g D I) (D j) ≤ 0 := by
  let e : Fin I.card → Fin m := fun j ↦ I.orderIsoOfFin rfl j
  have he_inj : Function.Injective e :=
    (Subtype.val_injective).comp (I.orderIsoOfFin rfl).injective
  have himg_erase : ∀ j : Fin I.card, (Finset.univ.erase j).image e = I.erase (e j) := by
    intro j
    ext k
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨q, hqj, rfl⟩
      exact ⟨fun heq ↦ hqj (he_inj heq), (I.orderIsoOfFin rfl q).property⟩
    · rintro ⟨hk_ne, hkI⟩
      refine ⟨(I.orderIsoOfFin rfl).symm ⟨k, hkI⟩, fun hq ↦ ?_, ?_⟩
      · apply hk_ne
        have heq : (⟨k, hkI⟩ : I) = I.orderIsoOfFin rfl j :=
          (I.orderIsoOfFin rfl).symm_apply_eq.mp hq
        exact congrArg Subtype.val heq
      · change (I.orderIsoOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨k, hkI⟩) : Fin m) = k
        simp
  have hx_univ := scenarioSolution_spec huniv
  have hxI := scenarioSolution_spec hI
  constructor
  · rintro rfl
    have hsol_eq : scenarioSolution Xset J g D (supportConstraints Xset J g D) =
        scenarioSolution Xset J g D Finset.univ :=
      hxI.eq_of_isScenarioUniqueMinimizer hnd
    refine ⟨Finset.eq_univ_iff_forall.mpr fun j ↦ ?_, fun k _ ↦ ?_⟩
    · rw [mem_supportConstraints_iff, scenarioSolution_subsample_univ, hsol_eq]
      change ¬ IsScenarioUniqueMinimizer Xset J g (D ∘ e) (Finset.univ.erase j)
        (scenarioSolution Xset J g D Finset.univ)
      rw [isScenarioUniqueMinimizer_comp_iff, himg_erase]
      intro hmin_er
      have hj_mem : e j ∈ supportConstraints Xset J g D := (Finset.orderIsoOfFin _ rfl j).property
      have hsub : (supportConstraints Xset J g D).erase (e j) ⊆ Finset.univ.erase (e j) :=
        Finset.erase_subset_erase (e j) (Finset.subset_univ _)
      have hfeas_er : scenarioSolution Xset J g D Finset.univ ∈
          scenarioFeasibleSet Xset g D (Finset.univ.erase (e j)) :=
        scenarioFeasibleSet_antitone (Finset.erase_subset _ _) hx_univ.1
      exact (mem_supportConstraints_iff.mp hj_mem) (hmin_er.mono_of_mem hsub hfeas_er)
    · rw [hsol_eq]
      exact hx_univ.1.2 k (Finset.mem_univ k)
  · rintro ⟨hsub_univ, hrem⟩
    have hfeas_all : scenarioSolution Xset J g D I ∈ scenarioFeasibleSet Xset g D Finset.univ := by
      refine ⟨hxI.1.1, fun k _ ↦ ?_⟩
      by_cases hk : k ∈ I
      · exact hxI.1.2 k hk
      · exact hrem k hk
    have hmin_all : IsScenarioUniqueMinimizer Xset J g D Finset.univ
        (scenarioSolution Xset J g D I) :=
      hxI.mono_of_mem (Finset.subset_univ I) hfeas_all
    have hsol_eq : scenarioSolution Xset J g D Finset.univ = scenarioSolution Xset J g D I :=
      hx_univ.eq_of_isScenarioUniqueMinimizer hmin_all
    have hsupp_sub : supportConstraints Xset J g D ⊆ I := by
      intro k hk
      by_contra hkI
      have hIJ : I ⊆ Finset.univ.erase k :=
        fun q hq ↦ Finset.mem_erase.mpr ⟨fun hqk ↦ hkI (hqk ▸ hq), Finset.mem_univ q⟩
      have hmin_er : IsScenarioUniqueMinimizer Xset J g D (Finset.univ.erase k)
          (scenarioSolution Xset J g D Finset.univ) := by
        rw [hsol_eq]
        exact hxI.mono_of_mem hIJ
          (scenarioFeasibleSet_antitone (Finset.erase_subset k Finset.univ) hfeas_all)
      exact (mem_supportConstraints_iff.mp hk) hmin_er
    refine Finset.Subset.antisymm hsupp_sub fun k hkI ↦ ?_
    by_contra hk_not
    let j : Fin I.card := (I.orderIsoOfFin rfl).symm ⟨k, hkI⟩
    have hej : e j = k := by
      change (I.orderIsoOfFin rfl j : Fin m) = k
      simp [j]
    have hsub_er : supportConstraints Xset J g D ⊆ I.erase k :=
      fun q hq ↦ Finset.mem_erase.mpr ⟨fun hqk ↦ hk_not (hqk ▸ hq), hsupp_sub hq⟩
    have hmin_er : IsScenarioUniqueMinimizer Xset J g D (I.erase k)
        (scenarioSolution Xset J g D I) := by
      rw [← hsol_eq]
      exact hnd.mono_of_mem hsub_er
        (scenarioFeasibleSet_antitone (Finset.erase_subset k I) (hsol_eq ▸ hxI.1))
    have hj_mem : j ∈ supportConstraints Xset J g (subsample D I) :=
      hsub_univ ▸ Finset.mem_univ j
    rw [mem_supportConstraints_iff, scenarioSolution_subsample_univ] at hj_mem
    apply hj_mem
    change IsScenarioUniqueMinimizer Xset J g (D ∘ e) (Finset.univ.erase j)
      (scenarioSolution Xset J g D I)
    rwa [isScenarioUniqueMinimizer_comp_iff, himg_erase, hej]

end NonDegenerate

end ChanceConstrained
