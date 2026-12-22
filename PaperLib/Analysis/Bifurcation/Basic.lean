module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Analysis.Calculus.ParametricFDeriv
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import TauCeti.Analysis.Calculus.JointImplicitFunction
import TauCeti.Analysis.Fredholm.CompactPerturbation

/-!
# Foundations of Bifurcation Theory and Spectral Necessary Conditions

This module develops topological, differential, and spectral foundations of local bifurcation
theory for parameter-dependent equations $F(\mu, x) = 0$ on topological, metric, and Banach spaces:
1. Solution loci, reference branches $\gamma : \Lambda \to E$, bifurcation predicates
   (`IsBifurcationPointAlong`, `IsBifurcationPoint`), and parametric curve constructors
   (`IsBifurcationPoint.of_curve`, `IsBifurcationPoint.of_real_curve`);
2. Metric, sequential, closedness, branch-translation, germ, and homeomorphism characterizations;
3. Implicit function theorem obstruction, Fredholm index-zero and equal-dimension kernel
   conditions, and Krasnosel'skii's compact-operator characteristic-value theorem;
4. Planar witnesses (`planarPitchfork`, `planarCubicObstruction`) on
   $\mathbb{R} \times \mathbb{R}^2$ certifying bifurcation, regular non-bifurcation, and
   non-sufficiency of a nontrivial spatial kernel without transversality.

## Main declarations

- `Bifurcation.solutionSet`, `Bifurcation.IsSolutionBranchOn`, `Bifurcation.IsSolutionBranch`,
  `Bifurcation.nontrivialSolutionSetAlong`, `Bifurcation.IsTrivialBranchOn`,
  `Bifurcation.IsTrivialBranch`, `Bifurcation.nontrivialSolutionSet`: solution loci and branches.
- `Bifurcation.IsBifurcationPointAlong`, `Bifurcation.bifurcationSetAlong`,
  `Bifurcation.IsBifurcationPoint`, `Bifurcation.bifurcationSet`,
  `Bifurcation.IsBifurcationPoint.of_curve`, `Bifurcation.IsBifurcationPoint.of_real_curve`:
  bifurcation predicates, loci, and curve constructors.
- `HasStrictFDerivAt.not_isInvertible_comp_inr_of_isBifurcationPointAlong`,
  `ContDiffAt.not_isInvertible_spatialFDeriv_of_isBifurcationPointAlong`,
  `HasStrictFDerivAt.exists_ne_zero_ker_of_isBifurcationPointAlong_of_isFredholm`,
  `Bifurcation.exists_characteristic_value_of_isBifurcationPoint_compact`,
  `Bifurcation.planarPitchfork`, `Bifurcation.planarCubicObstruction`: necessary conditions and
  planar witnesses.

## References

* Alessio Franci, Anastasia Bizyaeva, Shinkyu Park, Naomi Ehrich Leonard, *Analysis and control
  of agreement and disagreement opinion cascades*, arXiv:2103.12223 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff

namespace Bifurcation

/-! ### 1. Solution Sets, Solution Branches, and Off-Branch Loci -/

section AlgebraicFoundations
variable {Λ E Y : Type*} [Zero Y]

/-- The zero-locus solution set $\{(\mu, x) \in \Lambda \times E \mid F(\mu, x) = 0\}$. -/
def solutionSet (F : Λ × E → Y) : Set (Λ × E) := {p | F p = 0}

/-- Definitional unfolding of `Bifurcation.solutionSet`. -/
lemma solutionSet_def (F : Λ × E → Y) : solutionSet F = {p | F p = 0} := rfl

@[simp, grind =] lemma mem_solutionSet_iff {F : Λ × E → Y} {p : Λ × E} :
    p ∈ solutionSet F ↔ F p = 0 := Iff.rfl

/-- A curve $\gamma : \Lambda \to E$ is a *solution branch* of $F$ on $S \subseteq \Lambda$ if
$F(\mu, \gamma(\mu)) = 0$ for all $\mu \in S$. -/
def IsSolutionBranchOn (F : Λ × E → Y) (γ : Λ → E) (S : Set Λ) : Prop := ∀ μ ∈ S, F (μ, γ μ) = 0

/-- Definitional unfolding of `Bifurcation.IsSolutionBranchOn`. -/
lemma isSolutionBranchOn_def (F : Λ × E → Y) (γ : Λ → E) (S : Set Λ) :
    IsSolutionBranchOn F γ S = (∀ μ ∈ S, F (μ, γ μ) = 0) := rfl

@[simp, grind =] lemma isSolutionBranchOn_iff {F : Λ × E → Y} {γ : Λ → E} {S : Set Λ} :
    IsSolutionBranchOn F γ S ↔ ∀ μ ∈ S, F (μ, γ μ) = 0 := Iff.rfl

/-- A map $\gamma : \Lambda \to E$ is a global *solution branch* of $F$ if
$F(\mu, \gamma(\mu)) = 0$ for all $\mu \in \Lambda$. -/
def IsSolutionBranch (F : Λ × E → Y) (γ : Λ → E) : Prop := ∀ μ, F (μ, γ μ) = 0

/-- Definitional unfolding of `Bifurcation.IsSolutionBranch`. -/
lemma isSolutionBranch_def (F : Λ × E → Y) (γ : Λ → E) :
    IsSolutionBranch F γ = (∀ μ, F (μ, γ μ) = 0) := rfl

@[simp, grind =] lemma isSolutionBranch_iff {F : Λ × E → Y} {γ : Λ → E} :
    IsSolutionBranch F γ ↔ ∀ μ, F (μ, γ μ) = 0 := Iff.rfl

lemma IsSolutionBranch.isSolutionBranchOn {F : Λ × E → Y} {γ : Λ → E}
    (hγ : IsSolutionBranch F γ) (S : Set Λ) : IsSolutionBranchOn F γ S := fun μ _ ↦ hγ μ

lemma isSolutionBranchOn_univ_iff {F : Λ × E → Y} {γ : Λ → E} :
    IsSolutionBranchOn F γ univ ↔ IsSolutionBranch F γ := by simp

lemma isSolutionBranchOn_empty (F : Λ × E → Y) (γ : Λ → E) :
    IsSolutionBranchOn F γ ∅ := by simp

lemma IsSolutionBranchOn.mono {F : Λ × E → Y} {γ : Λ → E} {S T : Set Λ}
    (hS : IsSolutionBranchOn F γ S) (hTS : T ⊆ S) : IsSolutionBranchOn F γ T :=
  fun μ hμ ↦ hS μ (hTS hμ)

lemma isSolutionBranchOn_union_iff {F : Λ × E → Y} {γ : Λ → E} {S T : Set Λ} :
    IsSolutionBranchOn F γ (S ∪ T) ↔ IsSolutionBranchOn F γ S ∧ IsSolutionBranchOn F γ T :=
  ⟨fun h ↦ ⟨h.mono subset_union_left, h.mono subset_union_right⟩,
    fun ⟨hS, hT⟩ μ hμ ↦ hμ.elim (hS μ) (hT μ)⟩

lemma IsSolutionBranchOn.inter_left {F : Λ × E → Y} {γ : Λ → E} {S : Set Λ}
    (hS : IsSolutionBranchOn F γ S) (T : Set Λ) : IsSolutionBranchOn F γ (S ∩ T) :=
  hS.mono inter_subset_left

lemma IsSolutionBranchOn.eventually_eq_zero [TopologicalSpace Λ] {F : Λ × E → Y} {γ : Λ → E}
    {S : Set Λ} {μ₀ : Λ} (hγ : IsSolutionBranchOn F γ S) (hS : S ∈ 𝓝 μ₀) :
    ∀ᶠ μ in 𝓝 μ₀, F (μ, γ μ) = 0 := eventually_of_mem hS hγ

lemma IsSolutionBranch.eventually_eq_zero [TopologicalSpace Λ] {F : Λ × E → Y} {γ : Λ → E}
    (hγ : IsSolutionBranch F γ) (μ₀ : Λ) : ∀ᶠ μ in 𝓝 μ₀, F (μ, γ μ) = 0 := Eventually.of_forall hγ

/-- Solutions of $F(\mu, x) = 0$ lying strictly off the reference curve $\gamma$:
$\{(\mu, x) \in \Lambda \times E \mid F(\mu, x) = 0 \land x \neq \gamma(\mu)\}$. -/
def nontrivialSolutionSetAlong (F : Λ × E → Y) (γ : Λ → E) : Set (Λ × E) :=
  {p | F p = 0 ∧ p.2 ≠ γ p.1}

/-- Definitional unfolding of `Bifurcation.nontrivialSolutionSetAlong`. -/
lemma nontrivialSolutionSetAlong_def (F : Λ × E → Y) (γ : Λ → E) :
    nontrivialSolutionSetAlong F γ = {p | F p = 0 ∧ p.2 ≠ γ p.1} := rfl

@[simp, grind =] lemma mem_nontrivialSolutionSetAlong_iff {F : Λ × E → Y} {γ : Λ → E} {p : Λ × E} :
    p ∈ nontrivialSolutionSetAlong F γ ↔ F p = 0 ∧ p.2 ≠ γ p.1 := Iff.rfl

lemma nontrivialSolutionSetAlong_subset_solutionSet (F : Λ × E → Y) (γ : Λ → E) :
    nontrivialSolutionSetAlong F γ ⊆ solutionSet F := fun _ hp ↦ hp.1

lemma graph_notMem_nontrivialSolutionSetAlong (F : Λ × E → Y) (γ : Λ → E) (μ : Λ) :
    (μ, γ μ) ∉ nontrivialSolutionSetAlong F γ := fun h ↦ h.2 rfl
end AlgebraicFoundations

section TrivialBranchFoundations
variable {Λ E Y : Type*} [Zero E] [Zero Y]

/-- The zero section $\mu \mapsto 0$ is a *trivial solution branch* of $F$ on $S \subseteq \Lambda$
if $F(\mu, 0) = 0$ for every $\mu \in S$. -/
def IsTrivialBranchOn (F : Λ × E → Y) (S : Set Λ) : Prop := ∀ μ ∈ S, F (μ, 0) = 0

/-- Definitional unfolding of `Bifurcation.IsTrivialBranchOn`. -/
lemma isTrivialBranchOn_def (F : Λ × E → Y) (S : Set Λ) :
    IsTrivialBranchOn F S = (∀ μ ∈ S, F (μ, 0) = 0) := rfl

@[simp, grind =] lemma isTrivialBranchOn_iff {F : Λ × E → Y} {S : Set Λ} :
    IsTrivialBranchOn F S ↔ ∀ μ ∈ S, F (μ, 0) = 0 := Iff.rfl

lemma isSolutionBranchOn_zero_iff {F : Λ × E → Y} {S : Set Λ} :
    IsSolutionBranchOn F (fun _ ↦ 0) S ↔ IsTrivialBranchOn F S := Iff.rfl

/-- The zero section $\mu \mapsto 0$ is a global *trivial solution branch* of $F$ if
$F(\mu, 0) = 0$ for all $\mu \in \Lambda$. -/
def IsTrivialBranch (F : Λ × E → Y) : Prop := ∀ μ, F (μ, 0) = 0

/-- Definitional unfolding of `Bifurcation.IsTrivialBranch`. -/
lemma isTrivialBranch_def (F : Λ × E → Y) : IsTrivialBranch F = (∀ μ, F (μ, 0) = 0) := rfl

@[simp, grind =] lemma isTrivialBranch_iff {F : Λ × E → Y} :
    IsTrivialBranch F ↔ ∀ μ, F (μ, 0) = 0 := Iff.rfl

lemma isSolutionBranch_zero_iff {F : Λ × E → Y} :
    IsSolutionBranch F (fun _ ↦ 0) ↔ IsTrivialBranch F := Iff.rfl

lemma IsTrivialBranch.isTrivialBranchOn {F : Λ × E → Y} (hF : IsTrivialBranch F) (S : Set Λ) :
    IsTrivialBranchOn F S := fun μ _ ↦ hF μ

lemma IsTrivialBranchOn.mono {F : Λ × E → Y} {S T : Set Λ}
    (hS : IsTrivialBranchOn F S) (hTS : T ⊆ S) : IsTrivialBranchOn F T := fun μ hμ ↦ hS μ (hTS hμ)

lemma IsTrivialBranchOn.eventually_eq_zero [TopologicalSpace Λ] {F : Λ × E → Y} {S : Set Λ}
    {μ₀ : Λ} (hF : IsTrivialBranchOn F S) (hS : S ∈ 𝓝 μ₀) : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0 :=
  eventually_of_mem hS hF

lemma IsTrivialBranch.eventually_eq_zero [TopologicalSpace Λ] {F : Λ × E → Y}
    (hF : IsTrivialBranch F) (μ₀ : Λ) : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0 := Eventually.of_forall hF

/-- The set of *nontrivial solutions* $\{(\mu, x) \in \Lambda \times E \mid F(\mu, x) = 0\}$ with
$x \neq 0$. -/
def nontrivialSolutionSet (F : Λ × E → Y) : Set (Λ × E) := {p | F p = 0 ∧ p.2 ≠ 0}

/-- Definitional unfolding of `Bifurcation.nontrivialSolutionSet`. -/
lemma nontrivialSolutionSet_def (F : Λ × E → Y) :
    nontrivialSolutionSet F = {p | F p = 0 ∧ p.2 ≠ 0} := rfl

@[simp, grind =] lemma mem_nontrivialSolutionSet_iff {F : Λ × E → Y} {p : Λ × E} :
    p ∈ nontrivialSolutionSet F ↔ F p = 0 ∧ p.2 ≠ 0 := Iff.rfl

@[simp] lemma nontrivialSolutionSetAlong_zero (F : Λ × E → Y) :
    nontrivialSolutionSetAlong F (fun _ ↦ 0) = nontrivialSolutionSet F := rfl

lemma nontrivialSolutionSet_subset_solutionSet (F : Λ × E → Y) :
    nontrivialSolutionSet F ⊆ solutionSet F := fun _ hp ↦ hp.1

lemma zero_notMem_nontrivialSolutionSet (F : Λ × E → Y) (μ : Λ) :
    (μ, (0 : E)) ∉ nontrivialSolutionSet F := fun h ↦ h.2 rfl
end TrivialBranchFoundations

/-! ### 2. Bifurcation Points and Parametric Curve Constructors -/

section TopologicalBifurcationAlong
variable {Λ E Y : Type*} [TopologicalSpace Λ] [TopologicalSpace E] [Zero Y]

/-- A parameter value $\mu_0 \in \Lambda$ is a *bifurcation point* of $F : \Lambda \times E \to Y$
along $\gamma : \Lambda \to E$ if $F(\mu_0, \gamma(\mu_0)) = 0$ and $(\mu_0, \gamma(\mu_0))$ lies in
the closure of `nontrivialSolutionSetAlong F γ`. -/
def IsBifurcationPointAlong (F : Λ × E → Y) (γ : Λ → E) (μ₀ : Λ) : Prop :=
  F (μ₀, γ μ₀) = 0 ∧ (μ₀, γ μ₀) ∈ closure (nontrivialSolutionSetAlong F γ)

/-- Definitional unfolding of `Bifurcation.IsBifurcationPointAlong`. -/
lemma isBifurcationPointAlong_def (F : Λ × E → Y) (γ : Λ → E) (μ₀ : Λ) :
    IsBifurcationPointAlong F γ μ₀ =
      (F (μ₀, γ μ₀) = 0 ∧ (μ₀, γ μ₀) ∈ closure (nontrivialSolutionSetAlong F γ)) := rfl

@[grind =] lemma isBifurcationPointAlong_iff {F : Λ × E → Y} {γ : Λ → E} {μ₀ : Λ} :
    IsBifurcationPointAlong F γ μ₀ ↔
      F (μ₀, γ μ₀) = 0 ∧ (μ₀, γ μ₀) ∈ closure (nontrivialSolutionSetAlong F γ) := Iff.rfl

lemma IsBifurcationPointAlong.apply_eq_zero {F : Λ × E → Y} {γ : Λ → E} {μ₀ : Λ}
    (h : IsBifurcationPointAlong F γ μ₀) : F (μ₀, γ μ₀) = 0 := h.1

lemma IsBifurcationPointAlong.mem_closure {F : Λ × E → Y} {γ : Λ → E} {μ₀ : Λ}
    (h : IsBifurcationPointAlong F γ μ₀) :
    (μ₀, γ μ₀) ∈ closure (nontrivialSolutionSetAlong F γ) := h.2

/-- Neighborhood-filter characterization of `IsBifurcationPointAlong`. -/
theorem isBifurcationPointAlong_iff_forall_mem_nhds {F : Λ × E → Y} {γ : Λ → E} {μ₀ : Λ} :
    IsBifurcationPointAlong F γ μ₀ ↔
      F (μ₀, γ μ₀) = 0 ∧ ∀ U ∈ 𝓝 (μ₀, γ μ₀), ∃ p ∈ U, F p = 0 ∧ p.2 ≠ γ p.1 := by
  rw [isBifurcationPointAlong_def, mem_closure_iff_nhds]; rfl

/-- Separated product-neighborhood characterization of `IsBifurcationPointAlong`. -/
theorem isBifurcationPointAlong_iff_forall_prod_nhds {F : Λ × E → Y} {γ : Λ → E} {μ₀ : Λ} :
    IsBifurcationPointAlong F γ μ₀ ↔
      F (μ₀, γ μ₀) = 0 ∧
        ∀ U ∈ 𝓝 μ₀, ∀ V ∈ 𝓝 (γ μ₀), ∃ μ ∈ U, ∃ x ∈ V, F (μ, x) = 0 ∧ x ≠ γ μ := by
  rw [isBifurcationPointAlong_iff_forall_mem_nhds]
  refine and_congr_right fun _ ↦ ⟨fun h U hU V hV ↦ ?_, fun h W hW ↦ ?_⟩
  · obtain ⟨⟨μ, x⟩, ⟨hμ, hx⟩, hsol⟩ := h (U ×ˢ V) (prod_mem_nhds hU hV)
    exact ⟨μ, hμ, x, hx, hsol⟩
  · obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
    obtain ⟨μ, hμ, x, hx, hsol⟩ := h U hU V hV
    exact ⟨(μ, x), hUV ⟨hμ, hx⟩, hsol⟩

/-- Open-neighborhood characterization of `IsBifurcationPointAlong`. -/
theorem isBifurcationPointAlong_iff_forall_isOpen {F : Λ × E → Y} {γ : Λ → E} {μ₀ : Λ} :
    IsBifurcationPointAlong F γ μ₀ ↔
      F (μ₀, γ μ₀) = 0 ∧
        ∀ U : Set (Λ × E), IsOpen U → (μ₀, γ μ₀) ∈ U → ∃ p ∈ U, F p = 0 ∧ p.2 ≠ γ p.1 := by
  rw [isBifurcationPointAlong_def, _root_.mem_closure_iff]; rfl

/-- Parametric curve constructor for `IsBifurcationPointAlong`. -/
theorem IsBifurcationPointAlong.of_curve {S : Type*} [TopologicalSpace S] {s₀ : S}
    [NeBot (𝓝[≠] s₀)] {F : Λ × E → Y} {γ : Λ → E} {μ₀ : Λ} {μ : S → Λ} {x : S → E}
    (hF₀ : F (μ₀, γ μ₀) = 0) (hμc : ContinuousAt μ s₀) (hxc : ContinuousAt x s₀)
    (hμ₀ : μ s₀ = μ₀) (hx₀ : x s₀ = γ μ₀)
    (hsol : ∀ᶠ s in 𝓝[≠] s₀, F (μ s, x s) = 0 ∧ x s ≠ γ (μ s)) :
    IsBifurcationPointAlong F γ μ₀ := by
  refine ⟨hF₀, mem_closure_iff_nhds.mpr fun U hU ↦ ?_⟩
  have htend : Tendsto (fun s : S ↦ (μ s, x s)) (𝓝[≠] s₀) (𝓝 (μ₀, γ μ₀)) := by
    simpa [hμ₀, hx₀] using (hμc.prodMk hxc).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hsU, hssol⟩ := ((htend.eventually hU).and hsol).exists
  exact ⟨(μ s, x s), hsU, hssol⟩

/-- The set of all bifurcation parameter values of $F$ along $\gamma$. -/
def bifurcationSetAlong (F : Λ × E → Y) (γ : Λ → E) : Set Λ :=
  {μ | IsBifurcationPointAlong F γ μ}

/-- Definitional unfolding of `Bifurcation.bifurcationSetAlong`. -/
lemma bifurcationSetAlong_def (F : Λ × E → Y) (γ : Λ → E) :
    bifurcationSetAlong F γ = {μ | IsBifurcationPointAlong F γ μ} := rfl

@[simp, grind =] lemma mem_bifurcationSetAlong_iff {F : Λ × E → Y} {γ : Λ → E} {μ : Λ} :
    μ ∈ bifurcationSetAlong F γ ↔ IsBifurcationPointAlong F γ μ := Iff.rfl
end TopologicalBifurcationAlong

section TopologicalBifurcationTrivial
variable {Λ E Y : Type*} [TopologicalSpace Λ] [TopologicalSpace E] [Zero E] [Zero Y]

/-- A parameter value $\mu_0 \in \Lambda$ is a *bifurcation point* from the trivial branch $x = 0$
for $F : \Lambda \times E \to Y$ if $F(\mu_0, 0) = 0$ and $(\mu_0, 0)$ lies in the closure of
`nontrivialSolutionSet F`. -/
def IsBifurcationPoint (F : Λ × E → Y) (μ₀ : Λ) : Prop :=
  F (μ₀, 0) = 0 ∧ (μ₀, 0) ∈ closure (nontrivialSolutionSet F)

/-- Definitional unfolding of `Bifurcation.IsBifurcationPoint`. -/
lemma isBifurcationPoint_def (F : Λ × E → Y) (μ₀ : Λ) :
    IsBifurcationPoint F μ₀ = (F (μ₀, 0) = 0 ∧ (μ₀, 0) ∈ closure (nontrivialSolutionSet F)) := rfl

@[grind =] lemma isBifurcationPoint_iff {F : Λ × E → Y} {μ₀ : Λ} :
    IsBifurcationPoint F μ₀ ↔ F (μ₀, 0) = 0 ∧ (μ₀, 0) ∈ closure (nontrivialSolutionSet F) :=
  Iff.rfl

@[simp] lemma isBifurcationPointAlong_zero_iff {F : Λ × E → Y} {μ₀ : Λ} :
    IsBifurcationPointAlong F (fun _ ↦ 0) μ₀ ↔ IsBifurcationPoint F μ₀ := Iff.rfl

lemma IsBifurcationPoint.apply_eq_zero {F : Λ × E → Y} {μ₀ : Λ}
    (h : IsBifurcationPoint F μ₀) : F (μ₀, 0) = 0 := h.1

lemma IsBifurcationPoint.mem_closure {F : Λ × E → Y} {μ₀ : Λ}
    (h : IsBifurcationPoint F μ₀) : (μ₀, 0) ∈ closure (nontrivialSolutionSet F) := h.2

lemma not_isBifurcationPoint_of_nontrivialSolutionSet_eq_empty {F : Λ × E → Y}
    (hempty : nontrivialSolutionSet F = ∅) (μ₀ : Λ) : ¬ IsBifurcationPoint F μ₀ := by
  rw [isBifurcationPoint_iff, hempty, closure_empty]; exact fun ⟨_, h⟩ ↦ h

/-- Neighborhood-filter characterization of `IsBifurcationPoint`. -/
theorem isBifurcationPoint_iff_forall_mem_nhds {F : Λ × E → Y} {μ₀ : Λ} :
    IsBifurcationPoint F μ₀ ↔
      F (μ₀, 0) = 0 ∧ ∀ U ∈ 𝓝 (μ₀, (0 : E)), ∃ p ∈ U, F p = 0 ∧ p.2 ≠ 0 :=
  isBifurcationPointAlong_iff_forall_mem_nhds (γ := fun _ ↦ 0)

/-- Separated product-neighborhood characterization of `IsBifurcationPoint`. -/
theorem isBifurcationPoint_iff_forall_prod_nhds {F : Λ × E → Y} {μ₀ : Λ} :
    IsBifurcationPoint F μ₀ ↔
      F (μ₀, 0) = 0 ∧
        ∀ U ∈ 𝓝 μ₀, ∀ V ∈ 𝓝 (0 : E), ∃ μ ∈ U, ∃ x ∈ V, F (μ, x) = 0 ∧ x ≠ 0 :=
  isBifurcationPointAlong_iff_forall_prod_nhds (γ := fun _ ↦ 0)

/-- Open-neighborhood characterization of `IsBifurcationPoint`. -/
theorem isBifurcationPoint_iff_forall_isOpen {F : Λ × E → Y} {μ₀ : Λ} :
    IsBifurcationPoint F μ₀ ↔
      F (μ₀, 0) = 0 ∧
        ∀ U : Set (Λ × E), IsOpen U → (μ₀, (0 : E)) ∈ U → ∃ p ∈ U, F p = 0 ∧ p.2 ≠ 0 :=
  isBifurcationPointAlong_iff_forall_isOpen (γ := fun _ ↦ 0)

/-- General parametric curve constructor for `IsBifurcationPoint` over a punctured filter
$\mathcal{N}_{\neq}(s_0) \neq \bot$. -/
theorem IsBifurcationPoint.of_curve {S : Type*} [TopologicalSpace S] {s₀ : S}
    [NeBot (𝓝[≠] s₀)] {F : Λ × E → Y} {μ₀ : Λ} {μ : S → Λ} {x : S → E}
    (hF₀ : F (μ₀, 0) = 0) (hμc : ContinuousAt μ s₀) (hxc : ContinuousAt x s₀)
    (hμ₀ : μ s₀ = μ₀) (hx₀ : x s₀ = 0)
    (hsol : ∀ᶠ s in 𝓝[≠] s₀, F (μ s, x s) = 0 ∧ x s ≠ 0) :
    IsBifurcationPoint F μ₀ :=
  IsBifurcationPointAlong.of_curve (γ := fun _ ↦ 0) hF₀ hμc hxc hμ₀ hx₀ hsol

/-- Real-parameter curve constructor for `IsBifurcationPoint` centered at $s = 0 \in \mathbb{R}$,
applicable to Crandall--Rabinowitz and normal-form solution curves $s \mapsto (\mu(s), x(s))$. -/
theorem IsBifurcationPoint.of_real_curve {F : Λ × E → Y} {μ₀ : Λ} {μ : ℝ → Λ} {x : ℝ → E}
    (hF₀ : F (μ₀, 0) = 0) (hμc : ContinuousAt μ 0) (hxc : ContinuousAt x 0)
    (hμ₀ : μ 0 = μ₀) (hx₀ : x 0 = 0)
    (hsol : ∀ᶠ s in 𝓝[≠] (0 : ℝ), F (μ s, x s) = 0 ∧ x s ≠ 0) :
    IsBifurcationPoint F μ₀ :=
  IsBifurcationPoint.of_curve hF₀ hμc hxc hμ₀ hx₀ hsol

/-- The set of all bifurcation parameter values of $F$ from the trivial branch $x = 0$. -/
def bifurcationSet (F : Λ × E → Y) : Set Λ := {μ | IsBifurcationPoint F μ}

/-- Definitional unfolding of `Bifurcation.bifurcationSet`. -/
lemma bifurcationSet_def (F : Λ × E → Y) : bifurcationSet F = {μ | IsBifurcationPoint F μ} := rfl

@[simp, grind =] lemma mem_bifurcationSet_iff {F : Λ × E → Y} {μ : Λ} :
    μ ∈ bifurcationSet F ↔ IsBifurcationPoint F μ := Iff.rfl

@[simp] lemma bifurcationSetAlong_zero (F : Λ × E → Y) :
    bifurcationSetAlong F (fun _ ↦ 0) = bifurcationSet F := rfl
end TopologicalBifurcationTrivial

/-! ### 3. Metric, Sequential, Closure, Translation, and Gauge Characterizations -/

section MetricCharacterizations
variable {Λ E Y : Type*} [PseudoMetricSpace Λ] [PseudoMetricSpace E] [Zero Y]

/-- Metric-ball characterization of `IsBifurcationPointAlong` on pseudometric spaces. -/
theorem isBifurcationPointAlong_iff_forall_ball {F : Λ × E → Y} {γ : Λ → E} {μ₀ : Λ} :
    IsBifurcationPointAlong F γ μ₀ ↔
      F (μ₀, γ μ₀) = 0 ∧
        ∀ ε : ℝ, 0 < ε → ∃ μ ∈ ball μ₀ ε, ∃ x ∈ ball (γ μ₀) ε, F (μ, x) = 0 ∧ x ≠ γ μ := by
  rw [isBifurcationPointAlong_def, Metric.mem_closure_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨⟨μ, x⟩, ⟨hF, hne⟩, hdist⟩ := h ε hε
    rw [Prod.dist_eq, max_lt_iff] at hdist
    exact ⟨μ, mem_ball'.mpr hdist.1, x, mem_ball'.mpr hdist.2, hF, hne⟩
  · obtain ⟨μ, hμ, x, hx, hF, hne⟩ := h ε hε
    refine ⟨(μ, x), ⟨hF, hne⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]; exact ⟨mem_ball'.mp hμ, mem_ball'.mp hx⟩

/-- Metric-ball characterization of `IsBifurcationPoint` from the trivial branch. -/
theorem isBifurcationPoint_iff_forall_ball [Zero E] {F : Λ × E → Y} {μ₀ : Λ} :
    IsBifurcationPoint F μ₀ ↔
      F (μ₀, 0) = 0 ∧
        ∀ ε : ℝ, 0 < ε → ∃ μ ∈ ball μ₀ ε, ∃ x ∈ ball (0 : E) ε, F (μ, x) = 0 ∧ x ≠ 0 :=
  isBifurcationPointAlong_iff_forall_ball (γ := fun _ ↦ 0)
end MetricCharacterizations

section SequentialCharacterizations
variable {Λ E Y : Type*} [TopologicalSpace Λ] [TopologicalSpace E]
  [FirstCountableTopology Λ] [FirstCountableTopology E] [Zero Y]

/-- Sequential characterization of `IsBifurcationPointAlong` in first-countable spaces. -/
theorem isBifurcationPointAlong_iff_exists_seq {F : Λ × E → Y} {γ : Λ → E} {μ₀ : Λ} :
    IsBifurcationPointAlong F γ μ₀ ↔
      F (μ₀, γ μ₀) = 0 ∧
        ∃ (μ : ℕ → Λ) (x : ℕ → E),
          Tendsto μ atTop (𝓝 μ₀) ∧ Tendsto x atTop (𝓝 (γ μ₀)) ∧
            ∀ n, F (μ n, x n) = 0 ∧ x n ≠ γ (μ n) := by
  rw [isBifurcationPointAlong_def, mem_closure_iff_seq_limit]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨p, hp_mem, hp_tend⟩
    exact ⟨fun n ↦ (p n).1, fun n ↦ (p n).2, (continuous_fst.tendsto _).comp hp_tend,
      (continuous_snd.tendsto _).comp hp_tend, hp_mem⟩
  · rintro ⟨μ, x, hμ, hx, hsol⟩
    exact ⟨fun n ↦ (μ n, x n), hsol, hμ.prodMk_nhds hx⟩

/-- Sequential characterization of `IsBifurcationPoint` from the trivial branch. -/
theorem isBifurcationPoint_iff_exists_seq [Zero E] {F : Λ × E → Y} {μ₀ : Λ} :
    IsBifurcationPoint F μ₀ ↔
      F (μ₀, 0) = 0 ∧
        ∃ (μ : ℕ → Λ) (x : ℕ → E),
          Tendsto μ atTop (𝓝 μ₀) ∧ Tendsto x atTop (𝓝 0) ∧
            ∀ n, F (μ n, x n) = 0 ∧ x n ≠ 0 :=
  isBifurcationPointAlong_iff_exists_seq (γ := fun _ ↦ 0)
end SequentialCharacterizations

section ClosureAndInvariance
variable {Λ E Y : Type*} [TopologicalSpace Λ] [TopologicalSpace E] [Zero Y]

/-- Along any continuous global solution branch $\gamma$, `bifurcationSetAlong F γ` is closed. -/
theorem isClosed_bifurcationSetAlong {F : Λ × E → Y} {γ : Λ → E}
    (hγc : Continuous γ) (hγ : IsSolutionBranch F γ) :
    IsClosed (bifurcationSetAlong F γ) := by
  have heq : bifurcationSetAlong F γ =
      (fun μ : Λ ↦ (μ, γ μ)) ⁻¹' closure (nontrivialSolutionSetAlong F γ) := by
    ext μ; simp [isBifurcationPointAlong_iff, hγ μ]
  rw [heq]; exact isClosed_closure.preimage (continuous_id.prodMk hγc)

/-- When $F(\mu, 0) = 0$ for all $\mu \in \Lambda$, `bifurcationSet F` is closed in $\Lambda$. -/
theorem isClosed_bifurcationSet [Zero E] {F : Λ × E → Y} (hF : IsTrivialBranch F) :
    IsClosed (bifurcationSet F) :=
  isClosed_bifurcationSetAlong continuous_const hF

/-- Branch-translation reduction to the trivial branch: when $E$ is a topological additive group
and $\gamma$ is continuous at $\mu_0$, $\mu_0$ is a bifurcation point of $F$ along $\gamma$ iff
$\mu_0$ is a bifurcation point from $0$ for $(\mu, u) \mapsto F(\mu, \gamma(\mu) + u)$. -/
theorem isBifurcationPointAlong_iff_isBifurcationPoint_translate
    [AddGroup E] [IsTopologicalAddGroup E] {F : Λ × E → Y} {γ : Λ → E} {μ₀ : Λ}
    (hγc : ContinuousAt γ μ₀) :
    IsBifurcationPointAlong F γ μ₀ ↔
      IsBifurcationPoint (fun p : Λ × E ↦ F (p.1, γ p.1 + p.2)) μ₀ := by
  refine ⟨fun ⟨hF₀, hcl⟩ ↦ ⟨by simpa using hF₀, mem_closure_iff_nhds.mpr fun V hV ↦ ?_⟩,
    fun ⟨hF₀, hcl⟩ ↦ ⟨by simpa using hF₀, mem_closure_iff_nhds.mpr fun U hU ↦ ?_⟩⟩
  · have hcont : ContinuousAt (fun p : Λ × E ↦ (p.1, -(γ p.1) + p.2)) (μ₀, γ μ₀) :=
      continuous_fst.continuousAt.prodMk ((continuousAt_neg.comp
        (hγc.comp continuous_fst.continuousAt)).add continuous_snd.continuousAt)
    have htend : Tendsto (fun p : Λ × E ↦ (p.1, -(γ p.1) + p.2))
        (𝓝 (μ₀, γ μ₀)) (𝓝 (μ₀, 0)) := by simpa using hcont.tendsto
    obtain ⟨p, hpV, hpS⟩ := mem_closure_iff_nhds.mp hcl _ (htend.eventually hV)
    refine ⟨(p.1, -(γ p.1) + p.2), hpV, by simpa [add_neg_cancel_left] using hpS.1, fun hz ↦ ?_⟩
    exact hpS.2 (by rw [← add_neg_cancel_left (γ p.1) p.2, show -(γ p.1) + p.2 = 0 from hz]; simp)
  · have hcont : ContinuousAt (fun q : Λ × E ↦ (q.1, γ q.1 + q.2)) (μ₀, 0) :=
      continuous_fst.continuousAt.prodMk
        ((hγc.comp continuous_fst.continuousAt).add continuous_snd.continuousAt)
    have htend : Tendsto (fun q : Λ × E ↦ (q.1, γ q.1 + q.2))
        (𝓝 (μ₀, 0)) (𝓝 (μ₀, γ μ₀)) := by simpa using hcont.tendsto
    obtain ⟨q, hqU, hqS⟩ := mem_closure_iff_nhds.mp hcl _ (htend.eventually hU)
    exact ⟨(q.1, γ q.1 + q.2), hqU, hqS.1, fun heq ↦ hqS.2
      (add_left_cancel (heq.trans (add_zero (γ q.1)).symm))⟩

/-- Local germ invariance of `IsBifurcationPointAlong` under eventual equality near the base
point. -/
theorem IsBifurcationPointAlong.congr_nhds {F₁ F₂ : Λ × E → Y} {γ₁ γ₂ : Λ → E} {μ₀ : Λ}
    (h : IsBifurcationPointAlong F₁ γ₁ μ₀)
    (hF : F₁ =ᶠ[𝓝 (μ₀, γ₁ μ₀)] F₂) (hγ : γ₁ =ᶠ[𝓝 μ₀] γ₂) :
    IsBifurcationPointAlong F₂ γ₂ μ₀ := by
  have hγ₀ : γ₁ μ₀ = γ₂ μ₀ := hγ.self_of_nhds
  have hF₀ : F₂ (μ₀, γ₂ μ₀) = 0 := by rw [← hγ₀, ← hF.self_of_nhds]; exact h.1
  refine ⟨hF₀, mem_closure_iff_nhds.mpr fun U hU ↦ ?_⟩
  rw [← hγ₀] at hU
  have hγ_pull : ∀ᶠ p : Λ × E in 𝓝 (μ₀, γ₁ μ₀), γ₁ p.1 = γ₂ p.1 :=
    (continuous_fst.tendsto (μ₀, γ₁ μ₀)).eventually hγ
  obtain ⟨p, ⟨hpU, hpF, hpγ⟩, hpS⟩ :=
    mem_closure_iff_nhds.mp h.2 _ (inter_mem hU (inter_mem hF hγ_pull))
  exact ⟨p, hpU, hpF ▸ hpS.1, hpγ ▸ hpS.2⟩

/-- Local germ invariance of `IsBifurcationPoint` under eventual equality near $(\mu_0, 0)$. -/
theorem IsBifurcationPoint.congr_nhds [Zero E] {F₁ F₂ : Λ × E → Y} {μ₀ : Λ}
    (h : IsBifurcationPoint F₁ μ₀) (hF : F₁ =ᶠ[𝓝 (μ₀, (0 : E))] F₂) :
    IsBifurcationPoint F₂ μ₀ :=
  IsBifurcationPointAlong.congr_nhds (γ₁ := fun _ ↦ 0) (γ₂ := fun _ ↦ 0) h hF EventuallyEq.rfl

/-- Local germ equivalence of `IsBifurcationPointAlong` under eventual equality near the base
point. -/
theorem isBifurcationPointAlong_congr_nhds {F₁ F₂ : Λ × E → Y} {γ₁ γ₂ : Λ → E} {μ₀ : Λ}
    (hF : F₁ =ᶠ[𝓝 (μ₀, γ₁ μ₀)] F₂) (hγ : γ₁ =ᶠ[𝓝 μ₀] γ₂) :
    IsBifurcationPointAlong F₁ γ₁ μ₀ ↔ IsBifurcationPointAlong F₂ γ₂ μ₀ :=
  ⟨fun h ↦ h.congr_nhds hF hγ, fun h ↦ h.congr_nhds (hγ.self_of_nhds ▸ hF.symm) hγ.symm⟩

/-- Local germ equivalence of `IsBifurcationPoint` under eventual equality near $(\mu_0, 0)$. -/
theorem isBifurcationPoint_congr_nhds [Zero E] {F₁ F₂ : Λ × E → Y} {μ₀ : Λ}
    (hF : F₁ =ᶠ[𝓝 (μ₀, (0 : E))] F₂) :
    IsBifurcationPoint F₁ μ₀ ↔ IsBifurcationPoint F₂ μ₀ :=
  isBifurcationPointAlong_congr_nhds (γ₁ := fun _ ↦ 0) (γ₂ := fun _ ↦ 0) hF EventuallyEq.rfl

/-- Parameter-homeomorphism invariance of `IsBifurcationPointAlong`. -/
theorem isBifurcationPointAlong_comp_paramHomeomorph_iff {Λ' : Type*} [TopologicalSpace Λ']
    (e : Λ' ≃ₜ Λ) {F : Λ × E → Y} {γ : Λ → E} {μ₀ : Λ'} :
    IsBifurcationPointAlong (fun p : Λ' × E ↦ F (e p.1, p.2)) (γ ∘ e) μ₀ ↔
      IsBifurcationPointAlong F γ (e μ₀) := by
  let e' : Λ' × E ≃ₜ Λ × E := e.prodCongr (Homeomorph.refl E)
  have hset : nontrivialSolutionSetAlong (fun p : Λ' × E ↦ F (e p.1, p.2)) (γ ∘ e) =
      e' ⁻¹' nontrivialSolutionSetAlong F γ := by ext ⟨μ, x⟩; simp [e']
  rw [isBifurcationPointAlong_iff, isBifurcationPointAlong_iff, hset, ← e'.preimage_closure]
  simp [e']

/-- State-space homeomorphism invariance of `IsBifurcationPointAlong` under $e : E' \simeq_t E$. -/
theorem isBifurcationPointAlong_comp_stateHomeomorph_iff {E' : Type*} [TopologicalSpace E']
    (e : E' ≃ₜ E) {F : Λ × E → Y} {γ : Λ → E'} {μ₀ : Λ} :
    IsBifurcationPointAlong (fun p : Λ × E' ↦ F (p.1, e p.2)) γ μ₀ ↔
      IsBifurcationPointAlong F (e ∘ γ) μ₀ := by
  let e' : Λ × E' ≃ₜ Λ × E := (Homeomorph.refl Λ).prodCongr e
  have hset : nontrivialSolutionSetAlong (fun p : Λ × E' ↦ F (p.1, e p.2)) γ =
      e' ⁻¹' nontrivialSolutionSetAlong F (e ∘ γ) := by ext ⟨μ, x⟩; simp [e']
  rw [isBifurcationPointAlong_iff, isBifurcationPointAlong_iff, hset, ← e'.preimage_closure]
  simp [e']

/-- State-space homeomorphism invariance of `IsBifurcationPoint` under a zero-preserving
homeomorphism $e : E' \simeq_t E$. -/
lemma isBifurcationPoint_comp_stateHomeomorph_iff [Zero E] {E' : Type*}
    [TopologicalSpace E'] [Zero E'] (e : E' ≃ₜ E) (he₀ : e 0 = 0) {F : Λ × E → Y} {μ₀ : Λ} :
    IsBifurcationPoint (fun p : Λ × E' ↦ F (p.1, e p.2)) μ₀ ↔ IsBifurcationPoint F μ₀ := by
  have h := isBifurcationPointAlong_comp_stateHomeomorph_iff e (F := F) (γ := fun _ ↦ (0 : E'))
    (μ₀ := μ₀)
  have hcomp : (e ∘ fun _ : Λ ↦ (0 : E')) = fun _ : Λ ↦ (0 : E) := funext fun _ ↦ he₀
  simpa [hcomp] using h

/-- Continuous-linear-equivalence invariance of `IsBifurcationPoint` on the state space. -/
theorem isBifurcationPoint_comp_continuousLinearEquiv_iff {R E₁ E₂ : Type*} [Semiring R]
    [AddCommMonoid E₁] [TopologicalSpace E₁] [Module R E₁]
    [AddCommMonoid E₂] [TopologicalSpace E₂] [Module R E₂]
    (e : E₁ ≃L[R] E₂) {F : Λ × E₂ → Y} {μ₀ : Λ} :
    IsBifurcationPoint (fun p : Λ × E₁ ↦ F (p.1, e p.2)) μ₀ ↔ IsBifurcationPoint F μ₀ :=
  isBifurcationPoint_comp_stateHomeomorph_iff e.toHomeomorph (map_zero e)

/-- Invariance of `IsBifurcationPointAlong` under zero-reflecting maps on the codomain. -/
theorem isBifurcationPointAlong_map_codomain_iff {Y' : Type*} [Zero Y'] {g : Y → Y'}
    {F : Λ × E → Y} {γ : Λ → E} {μ₀ : Λ} (hg : ∀ y, g y = 0 ↔ y = 0) :
    IsBifurcationPointAlong (fun p ↦ g (F p)) γ μ₀ ↔ IsBifurcationPointAlong F γ μ₀ := by
  have hset : nontrivialSolutionSetAlong (fun p ↦ g (F p)) γ = nontrivialSolutionSetAlong F γ := by
    ext p; simp [hg]
  rw [isBifurcationPointAlong_def, isBifurcationPointAlong_def, hg, hset]

/-- Invariance of `IsBifurcationPoint` under zero-reflecting maps on the codomain. -/
theorem isBifurcationPoint_map_codomain_iff [Zero E] {Y' : Type*} [Zero Y'] {g : Y → Y'}
    {F : Λ × E → Y} {μ₀ : Λ} (hg : ∀ y, g y = 0 ↔ y = 0) :
    IsBifurcationPoint (fun p ↦ g (F p)) μ₀ ↔ IsBifurcationPoint F μ₀ :=
  isBifurcationPointAlong_map_codomain_iff (γ := fun _ ↦ 0) hg

/-- Joint covariance of `IsBifurcationPointAlong` under parameter and state homeomorphisms and a
zero-reflecting map on the codomain. -/
theorem isBifurcationPointAlong_map_homeomorph_iff {Λ' E' Y' : Type*}
    [TopologicalSpace Λ'] [TopologicalSpace E'] [Zero Y']
    (α : Λ' ≃ₜ Λ) (β : E' ≃ₜ E) {ι : Y → Y'} (hι : ∀ y, ι y = 0 ↔ y = 0)
    {F : Λ × E → Y} {γ : Λ → E} {μ₀ : Λ'} :
    IsBifurcationPointAlong (fun p : Λ' × E' ↦ ι (F (α p.1, β p.2))) (β.symm ∘ γ ∘ α) μ₀ ↔
      IsBifurcationPointAlong F γ (α μ₀) := by
  rw [isBifurcationPointAlong_map_codomain_iff hι]
  refine (isBifurcationPointAlong_comp_stateHomeomorph_iff β (F := fun q ↦ F (α q.1, q.2))).trans ?_
  have hγ : β ∘ (β.symm ∘ γ ∘ α) = γ ∘ α := by ext μ; simp
  rw [hγ, isBifurcationPointAlong_comp_paramHomeomorph_iff α]
end ClosureAndInvariance

/-! ### 4. Implicit Function Theorem Obstruction and Spectral Necessary Conditions -/

end Bifurcation

section ImplicitFunctionObstruction
open Bifurcation
variable {𝕜 Λ E Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [CompleteSpace Λ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- **Implicit Function Theorem Obstruction to Bifurcation**: if $F : \Lambda \times E \to Y$ is
strictly Fréchet differentiable at $(\mu_0, \gamma(\mu_0))$ with derivative $f'$, and $\gamma$ is a
local solution branch ($F(\mu, \gamma(\mu)) = 0$ near $\mu_0$) continuous at $\mu_0$, then at any
bifurcation point $\mu_0$ along $\gamma$ the partial derivative
$f' \circ \mathrm{inr} : E \to_L Y$ cannot be invertible as a continuous linear map. -/
theorem HasStrictFDerivAt.not_isInvertible_comp_inr_of_isBifurcationPointAlong
    {F : Λ × E → Y} {f' : Λ × E →L[𝕜] Y} {γ : Λ → E} {μ₀ : Λ}
    (df : HasStrictFDerivAt F f' (μ₀, γ μ₀)) (hγ : ∀ᶠ μ in 𝓝 μ₀, F (μ, γ μ) = 0)
    (hγc : ContinuousAt γ μ₀) (hbif : IsBifurcationPointAlong F γ μ₀) :
    ¬ (f'.comp (.inr 𝕜 Λ E)).IsInvertible := by
  intro hinv
  have huniq : ∀ᶠ p : Λ × E in 𝓝 (μ₀, γ μ₀),
      F p = 0 ↔ df.jointImplicitFunctionOfProdDomain hinv (p.1, 0) = p.2 := by
    have htend : Tendsto (fun p : Λ × E ↦ (p, (0 : Y))) (𝓝 (μ₀, γ μ₀))
        (𝓝 ((μ₀, γ μ₀), F (μ₀, γ μ₀))) := by
      simpa [hbif.apply_eq_zero] using
        (continuous_id.continuousAt.prodMk continuousAt_const).tendsto
    exact htend.eventually (df.eventually_apply_eq_iff_jointImplicitFunctionOfProdDomain hinv)
  have hψ_eq : ∀ᶠ μ in 𝓝 μ₀, df.jointImplicitFunctionOfProdDomain hinv (μ, 0) = γ μ := by
    filter_upwards [((continuousAt_id.prodMk hγc).tendsto).eventually huniq, hγ] with μ hμ hFμ
    exact hμ.mp hFμ
  have hpull : ∀ᶠ p : Λ × E in 𝓝 (μ₀, γ μ₀),
      df.jointImplicitFunctionOfProdDomain hinv (p.1, 0) = γ p.1 :=
    (continuous_fst.tendsto (μ₀, γ μ₀)).eventually hψ_eq
  have hno : ∀ᶠ p : Λ × E in 𝓝 (μ₀, γ μ₀), p ∉ nontrivialSolutionSetAlong F γ := by
    filter_upwards [huniq, hpull] with p hp hγp hp_mem
    exact hp_mem.2 ((hp.mp hp_mem.1).symm.trans hγp)
  obtain ⟨U, hU_mem, hU_disj⟩ := eventually_iff_exists_mem.mp hno
  obtain ⟨p, hpU, hpS⟩ := mem_closure_iff_nhds.mp hbif.mem_closure U hU_mem
  exact hU_disj p hpU hpS

/-- **Implicit Function Theorem Obstruction on the Trivial Branch**: if $F(\mu, 0) = 0$ near
$\mu_0$ and $F$ has strict Fréchet derivative $f'$ at $(\mu_0, 0)$, then at any bifurcation point
$\mu_0$ of $F$ the spatial derivative $f' \circ \mathrm{inr} : E \to_L Y$ is not invertible. -/
theorem HasStrictFDerivAt.not_isInvertible_comp_inr_of_isBifurcationPoint
    {F : Λ × E → Y} {f' : Λ × E →L[𝕜] Y} {μ₀ : Λ}
    (df : HasStrictFDerivAt F f' (μ₀, 0)) (h₀ : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0)
    (hbif : IsBifurcationPoint F μ₀) :
    ¬ (f'.comp (.inr 𝕜 Λ E)).IsInvertible :=
  df.not_isInvertible_comp_inr_of_isBifurcationPointAlong h₀ continuousAt_const
    (isBifurcationPointAlong_zero_iff.mpr hbif)

/-- **Fredholm Index-Zero Kernel Condition**: if $F$ is strictly differentiable at
$(\mu_0, \gamma(\mu_0))$ with derivative $f'$, $\gamma$ is a local solution branch continuous at
$\mu_0$, $\mu_0$ is a bifurcation point along $\gamma$, and $f' \circ \mathrm{inr} : E \to_L Y$ is
Fredholm of index zero, then there exists $v \neq 0$ in $E$ with $f'(0, v) = 0$. -/
theorem HasStrictFDerivAt.exists_ne_zero_ker_of_isBifurcationPointAlong_of_isFredholm
    {F : Λ × E → Y} {f' : Λ × E →L[𝕜] Y} {γ : Λ → E} {μ₀ : Λ}
    (df : HasStrictFDerivAt F f' (μ₀, γ μ₀)) (hγ : ∀ᶠ μ in 𝓝 μ₀, F (μ, γ μ) = 0)
    (hγc : ContinuousAt γ μ₀) (hbif : IsBifurcationPointAlong F γ μ₀)
    (hfred : (f'.comp (.inr 𝕜 Λ E)).IsFredholm) (hind : (f'.comp (.inr 𝕜 Λ E)).index = 0) :
    ∃ v : E, v ≠ 0 ∧ f' (0, v) = 0 := by
  have hnotinv := df.not_isInvertible_comp_inr_of_isBifurcationPointAlong hγ hγc hbif
  by_contra! hall
  refine hnotinv (hfred.isInvertible_of_injective_of_index_eq_zero ?_ hind)
  refine (injective_iff_map_eq_zero (f'.comp (.inr 𝕜 Λ E))).mpr fun v hv ↦ ?_
  by_contra hv0
  exact hall v hv0 (by simpa using hv)

/-- Trivial-branch specialization of the Fredholm index-zero kernel necessary condition. -/
theorem HasStrictFDerivAt.exists_ne_zero_ker_of_isBifurcationPoint_of_isFredholm
    {F : Λ × E → Y} {f' : Λ × E →L[𝕜] Y} {μ₀ : Λ}
    (df : HasStrictFDerivAt F f' (μ₀, 0)) (h₀ : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0)
    (hbif : IsBifurcationPoint F μ₀) (hfred : (f'.comp (.inr 𝕜 Λ E)).IsFredholm)
    (hind : (f'.comp (.inr 𝕜 Λ E)).index = 0) :
    ∃ v : E, v ≠ 0 ∧ f' (0, v) = 0 :=
  df.exists_ne_zero_ker_of_isBifurcationPointAlong_of_isFredholm h₀ continuousAt_const
    (isBifurcationPointAlong_zero_iff.mpr hbif) hfred hind

/-- **Finite-Dimensional Equal-Dimension Kernel Condition Along a Branch**: over a complete
nontrivially normed field $\mathbb{k}$, when $E$ and $Y$ are finite-dimensional Banach spaces of
equal `finrank`, any bifurcation point along a local continuous solution branch forces a nonzero
vector in the spatial kernel of $f'$. -/
theorem HasStrictFDerivAt.exists_ne_zero_ker_of_isBifurcationPointAlong_of_finrank_eq
    [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 Y]
    {F : Λ × E → Y} {f' : Λ × E →L[𝕜] Y} {γ : Λ → E} {μ₀ : Λ}
    (df : HasStrictFDerivAt F f' (μ₀, γ μ₀)) (hγ : ∀ᶠ μ in 𝓝 μ₀, F (μ, γ μ) = 0)
    (hγc : ContinuousAt γ μ₀) (hbif : IsBifurcationPointAlong F γ μ₀)
    (hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 Y) :
    ∃ v : E, v ≠ 0 ∧ f' (0, v) = 0 := by
  have hfred := ContinuousLinearMap.isFredholm_of_finiteDimensional (f'.comp (.inr 𝕜 Λ E))
  have hind : (f'.comp (.inr 𝕜 Λ E)).index = 0 := by
    rw [ContinuousLinearMap.index_eq_of_finiteDimensional, hdim, sub_self]
  exact df.exists_ne_zero_ker_of_isBifurcationPointAlong_of_isFredholm hγ hγc hbif hfred hind

/-- **Finite-Dimensional Equal-Dimension Kernel Condition on the Trivial Branch**: when $E$ and $Y$
are finite-dimensional Banach spaces of equal `finrank` over a complete nontrivially normed field,
every bifurcation point from the trivial branch has a nontrivial spatial kernel. -/
theorem HasStrictFDerivAt.exists_ne_zero_ker_of_isBifurcationPoint_of_finrank_eq
    [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 Y]
    {F : Λ × E → Y} {f' : Λ × E →L[𝕜] Y} {μ₀ : Λ}
    (df : HasStrictFDerivAt F f' (μ₀, 0)) (h₀ : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0)
    (hbif : IsBifurcationPoint F μ₀) (hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 Y) :
    ∃ v : E, v ≠ 0 ∧ f' (0, v) = 0 :=
  df.exists_ne_zero_ker_of_isBifurcationPointAlong_of_finrank_eq h₀ continuousAt_const
    (isBifurcationPointAlong_zero_iff.mpr hbif) hdim
end ImplicitFunctionObstruction

section RCLikeSpectralConditions
open Bifurcation
variable {𝕜 Λ E Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [CompleteSpace Λ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- Over $\mathbb{R}$ or $\mathbb{C}$ (`RCLike 𝕜`), if $F$ is $C^n$ ($1 \le n$) at
$(\mu_0, \gamma(\mu_0))$ and $\gamma$ is a local solution branch continuous at $\mu_0$, then at any
bifurcation point $\mu_0$ along $\gamma$ the spatial Jacobian `spatialFDeriv F (γ μ₀) μ₀` is not
invertible. -/
theorem ContDiffAt.not_isInvertible_spatialFDeriv_of_isBifurcationPointAlong
    {F : Λ × E → Y} {γ : Λ → E} {μ₀ : Λ} {n : WithTop ℕ∞}
    (hF : ContDiffAt 𝕜 n F (μ₀, γ μ₀)) (hn : 1 ≤ n)
    (hγ : ∀ᶠ μ in 𝓝 μ₀, F (μ, γ μ) = 0) (hγc : ContinuousAt γ μ₀)
    (hbif : IsBifurcationPointAlong F γ μ₀) :
    ¬ (_root_.spatialFDeriv (𝕜 := 𝕜) F (γ μ₀) μ₀).IsInvertible := by
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hn)
  have hdf := hF.hasStrictFDerivAt (hF.differentiableAt hn0).hasFDerivAt hn0
  rw [spatialFDeriv_def]
  exact hdf.not_isInvertible_comp_inr_of_isBifurcationPointAlong hγ hγc hbif

/-- Over $\mathbb{R}$ or $\mathbb{C}$ (`RCLike 𝕜`), if $F$ is $C^n$ ($1 \le n$) at $(\mu_0, 0)$ and
$F(\mu, 0) = 0$ near $\mu_0$, then at any bifurcation point $\mu_0$ from the trivial branch the
spatial Jacobian `spatialFDeriv F 0 μ₀` is not invertible. -/
theorem ContDiffAt.not_isInvertible_spatialFDeriv_of_isBifurcationPoint
    {F : Λ × E → Y} {μ₀ : Λ} {n : WithTop ℕ∞}
    (hF : ContDiffAt 𝕜 n F (μ₀, 0)) (hn : 1 ≤ n)
    (h₀ : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0) (hbif : IsBifurcationPoint F μ₀) :
    ¬ (_root_.spatialFDeriv (𝕜 := 𝕜) F 0 μ₀).IsInvertible :=
  hF.not_isInvertible_spatialFDeriv_of_isBifurcationPointAlong hn h₀ continuousAt_const
    (isBifurcationPointAlong_zero_iff.mpr hbif)

/-- Over $\mathbb{R}$ or $\mathbb{C}$, if $F$ is $C^n$ ($1 \le n$) at $(\mu_0, 0)$, vanishes along
the trivial branch near $\mu_0$, and `spatialFDeriv F 0 μ₀` is Fredholm of index zero, then every
bifurcation point $\mu_0$ admits $v \neq 0$ in $E$ with `spatialFDeriv F 0 μ₀ v = 0`. -/
theorem ContDiffAt.exists_ne_zero_spatialFDeriv_of_isBifurcationPoint_of_isFredholm
    {F : Λ × E → Y} {μ₀ : Λ} {n : WithTop ℕ∞}
    (hF : ContDiffAt 𝕜 n F (μ₀, 0)) (hn : 1 ≤ n)
    (h₀ : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0) (hbif : IsBifurcationPoint F μ₀)
    (hfred : (_root_.spatialFDeriv (𝕜 := 𝕜) F 0 μ₀).IsFredholm)
    (hind : (_root_.spatialFDeriv (𝕜 := 𝕜) F 0 μ₀).index = 0) :
    ∃ v : E, v ≠ 0 ∧ _root_.spatialFDeriv (𝕜 := 𝕜) F 0 μ₀ v = 0 := by
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hn)
  have hdf := hF.hasStrictFDerivAt (hF.differentiableAt hn0).hasFDerivAt hn0
  rw [spatialFDeriv_def] at hfred hind
  obtain ⟨v, hv0, hv⟩ :=
    hdf.exists_ne_zero_ker_of_isBifurcationPoint_of_isFredholm h₀ hbif hfred hind
  exact ⟨v, hv0, by simpa [spatialFDeriv_apply] using hv⟩
end RCLikeSpectralConditions

namespace Bifurcation

section KrasnoselskiiCharacteristicValue
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- **Krasnosel'skii's Compact-Operator Necessary Condition**: let $T : E \to_L E$ be a compact
linear operator on a Banach space $E$ over $\mathbb{k}$ (`RCLike 𝕜`), and let
$R : \mathbb{k} \times E \to E$ satisfy $R(\mu, 0) = 0$ near $\mu_0$ with strict derivative $r'$ at
$(\mu_0, 0)$ whose spatial restriction $r' \circ \mathrm{inr}$ vanishes. If $\mu_0$ is a
bifurcation point from the trivial branch for $F(\mu, x) = x - \mu T x + R(\mu, x)$, then
$\mu_0 \neq 0$ and $\exists v \neq 0,\; T v = \mu_0^{-1} v$. -/
theorem exists_characteristic_value_of_isBifurcationPoint_compact
    {T : E →L[𝕜] E} {R : 𝕜 × E → E} {r' : 𝕜 × E →L[𝕜] E} {μ₀ : 𝕜}
    (hT : IsCompactOperator T)
    (hR₀ : ∀ᶠ μ in 𝓝 μ₀, R (μ, 0) = 0) (hdR : HasStrictFDerivAt R r' (μ₀, 0))
    (hr' : r'.comp (.inr 𝕜 𝕜 E) = 0)
    (hbif : IsBifurcationPoint (fun p : 𝕜 × E ↦ p.2 - p.1 • T p.2 + R p) μ₀) :
    μ₀ ≠ 0 ∧ ∃ v : E, v ≠ 0 ∧ T v = μ₀⁻¹ • v := by
  have hd_T := T.hasStrictFDerivAt.comp (μ₀, (0 : E)) hasStrictFDerivAt_snd
  have hd_smul := hasStrictFDerivAt_fst.smul hd_T
  let L : 𝕜 × E →L[𝕜] E :=
    ContinuousLinearMap.snd 𝕜 𝕜 E -
      (μ₀ • (T.comp (ContinuousLinearMap.snd 𝕜 𝕜 E)) +
        (ContinuousLinearMap.fst 𝕜 𝕜 E).smulRight (T 0)) + r'
  have hd_lin : HasStrictFDerivAt (fun p : 𝕜 × E ↦ p.2 - p.1 • T p.2 + R p) L (μ₀, 0) :=
    (hasStrictFDerivAt_snd.sub hd_smul).add hdR
  have hcomp : L.comp (ContinuousLinearMap.inr 𝕜 𝕜 E) = (1 - μ₀ • T : E →L[𝕜] E) := by
    ext v
    have hrv : r' (0, v) = 0 := by simpa using ContinuousLinearMap.ext_iff.mp hr' v
    simp [L, hrv]
  have h₀ : ∀ᶠ μ in 𝓝 μ₀, (fun p : 𝕜 × E ↦ p.2 - p.1 • T p.2 + R p) (μ, 0) = 0 := by
    filter_upwards [hR₀] with μ hμ; simp [hμ]
  have hμT : IsCompactOperator (μ₀ • T : E →L[𝕜] E) := hT.smul μ₀
  have hfred : (L.comp (ContinuousLinearMap.inr 𝕜 𝕜 E)).IsFredholm := by
    rw [hcomp]; exact TauCeti.isFredholm_one_sub hμT
  have hind : (L.comp (ContinuousLinearMap.inr 𝕜 𝕜 E)).index = 0 := by
    rw [hcomp]; exact ContinuousLinearMap.index_one_sub_eq_zero hμT
  obtain ⟨v, hv0, hfv⟩ :=
    hd_lin.exists_ne_zero_ker_of_isBifurcationPoint_of_isFredholm h₀ hbif hfred hind
  have h1 : (1 - μ₀ • T : E →L[𝕜] E) v = 0 := by
    simpa [hfv] using (ContinuousLinearMap.ext_iff.mp hcomp v).symm
  have hv_eq : v = μ₀ • T v := by simpa [sub_eq_zero] using h1
  have hμ0 : μ₀ ≠ 0 := by rintro rfl; simp [hv0] at hv_eq
  exact ⟨hμ0, v, hv0, by rw [← inv_smul_smul₀ hμ0 (T v), ← hv_eq]⟩

/-- Specialization of Krasnosel'skii's necessary characteristic-value theorem when $R$ has full
strict Fréchet derivative $0$ at $(\mu_0, 0)$. -/
theorem exists_characteristic_value_of_isBifurcationPoint_compact_zero_fderiv
    {T : E →L[𝕜] E} {R : 𝕜 × E → E} {μ₀ : 𝕜} (hT : IsCompactOperator T)
    (hR₀ : ∀ᶠ μ in 𝓝 μ₀, R (μ, 0) = 0)
    (hdR : HasStrictFDerivAt R (0 : 𝕜 × E →L[𝕜] E) (μ₀, 0))
    (hbif : IsBifurcationPoint (fun p : 𝕜 × E ↦ p.2 - p.1 • T p.2 + R p) μ₀) :
    μ₀ ≠ 0 ∧ ∃ v : E, v ≠ 0 ∧ T v = μ₀⁻¹ • v :=
  exists_characteristic_value_of_isBifurcationPoint_compact hT hR₀ hdR (by ext; simp) hbif
end KrasnoselskiiCharacteristicValue

/-! ### 5. Domain-Authentic Planar Witnesses and Non-Sufficiency of a Nontrivial Kernel -/

section PlanarWitnesses

private lemma contDiff_planarStateCoord (j : Fin 2) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 j) :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).contDiff).comp contDiff_snd

private lemma hasFDerivAt_planarCubicSlice :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 0 ^ 3, x 1])
      (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 := by
  let proj₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let L₀ := ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ proj₀ x) proj₀ 0 := proj₀.hasFDerivAt
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 0 ^ 3, x 1]) =
      fun x ↦ (proj₀ x * (proj₀ x * proj₀ x)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        L₀ x := by ext x i; fin_cases i <;> simp [proj₀, L₀, pow_three]
  rw [heq]
  exact (((h1.mul (h1.mul h1)).smul_const _).add L₀.hasFDerivAt).congr_fderiv
    (by ext w i; fin_cases i <;> simp [proj₀, L₀])

/-- The planar supercritical pitchfork map $F(\mu, (x_0, x_1)) = (x_0^3 - \mu x_0, x_1)$ on
$\mathbb{R} \times \mathbb{R}^2$. -/
noncomputable def planarPitchfork (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.2 0 ^ 3 - p.1 * p.2 0, p.2 1]

/-- Definitional unfolding of `Bifurcation.planarPitchfork`. -/
lemma planarPitchfork_def (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    planarPitchfork p =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.2 0 ^ 3 - p.1 * p.2 0, p.2 1] := rfl

@[simp, grind =] lemma planarPitchfork_apply_zero (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    planarPitchfork p 0 = p.2 0 ^ 3 - p.1 * p.2 0 := rfl

@[simp, grind =] lemma planarPitchfork_apply_one (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    planarPitchfork p 1 = p.2 1 := rfl

/-- `planarPitchfork` is $C^\infty$ on $\mathbb{R} \times \mathbb{R}^2$. -/
theorem contDiff_planarPitchfork : ContDiff ℝ ∞ planarPitchfork := by
  rw [funext planarPitchfork_def]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · simpa using ((contDiff_planarStateCoord 0).pow 3).sub
      (contDiff_fst.mul (contDiff_planarStateCoord 0))
  · simpa using contDiff_planarStateCoord 1

/-- `planarPitchfork` admits the global trivial branch $x = 0$. -/
theorem isTrivialBranch_planarPitchfork : IsTrivialBranch planarPitchfork := by
  intro μ; ext i; fin_cases i <;> simp

/-- Spatial linearization of `planarPitchfork` at $(\mu_0, x_0) = (0, 0)$: the coordinate
projection $(v_0, v_1) \mapsto (0, v_1)$. -/
theorem spatialFDeriv_planarPitchfork_zero :
    spatialFDeriv (𝕜 := ℝ) planarPitchfork 0 0 =
      ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  have hdiff : DifferentiableAt ℝ planarPitchfork (0, 0) :=
    contDiff_planarPitchfork.differentiable (by simp) (0, 0)
  have hslice : (fun x : EuclideanSpace ℝ (Fin 2) ↦ planarPitchfork (0, x)) =
      fun x ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 0 ^ 3, x 1] := by
    ext x i; fin_cases i <;> simp
  refine (hasFDerivAt_timeSlice hdiff).unique ?_
  rw [hslice]; exact hasFDerivAt_planarCubicSlice

/-- The spatial kernel of `planarPitchfork` at $(0, 0)$ is the line $\mathbb{R} \cdot e_0$. -/
theorem ker_spatialFDeriv_planarPitchfork_zero :
    (spatialFDeriv (𝕜 := ℝ) planarPitchfork 0 0).ker =
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} := by
  rw [spatialFDeriv_planarPitchfork_zero]
  ext v
  simp only [Fin.isValue, ContinuousLinearMap.coe_smulRight, LinearMap.mem_ker,
    LinearMap.coe_smulRight, ContinuousLinearMap.coe_coe, PiLp.proj_apply, smul_eq_zero,
    PiLp.single_eq_zero_iff, one_ne_zero, or_false, Submodule.mem_span_singleton]
  refine ⟨fun hv1 ↦ ⟨v 0, ?_⟩, ?_⟩
  · ext i; fin_cases i <;> simp [hv1]
  · rintro ⟨c, rfl⟩; simp

/-- The spatial kernel of `planarPitchfork` at $(0, 0)$ has real dimension $1$. -/
theorem finrank_ker_spatialFDeriv_planarPitchfork_zero :
    Module.finrank ℝ (spatialFDeriv (𝕜 := ℝ) planarPitchfork 0 0).ker = 1 := by
  rw [ker_spatialFDeriv_planarPitchfork_zero, finrank_span_singleton (by simp)]

/-- Positive domain-authentic witness: $\mu_0 = 0$ is a bifurcation point of `planarPitchfork` on
`EuclideanSpace ℝ (Fin 2)`, witnessed via `IsBifurcationPoint.of_real_curve` along
$s \mapsto (s^2, (s, 0))$. -/
theorem isBifurcationPoint_planarPitchfork_zero : IsBifurcationPoint planarPitchfork 0 := by
  refine IsBifurcationPoint.of_real_curve (μ := fun s : ℝ ↦ s ^ 2)
    (x := fun s : ℝ ↦ s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    (isTrivialBranch_planarPitchfork 0) (by fun_prop) (by fun_prop) (by norm_num) (by simp) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine ⟨?_, by simpa using hs⟩
  ext i; fin_cases i
  · simp; ring
  · simp

/-- No nonzero parameter $\mu \neq 0$ is a bifurcation point of `planarPitchfork` from the trivial
branch. -/
theorem not_isBifurcationPoint_planarPitchfork_of_ne_zero {μ : ℝ} (hμ : μ ≠ 0) :
    ¬ IsBifurcationPoint planarPitchfork μ := by
  rintro ⟨_, hcl⟩
  have hclosed : IsClosed {p : ℝ × EuclideanSpace ℝ (Fin 2) | p.2 0 ^ 2 - p.1 = 0} :=
    isClosed_eq ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      continuous_snd).pow 2).sub continuous_fst) continuous_const
  have hsub : nontrivialSolutionSet planarPitchfork ⊆
      {p : ℝ × EuclideanSpace ℝ (Fin 2) | p.2 0 ^ 2 - p.1 = 0} := by
    rintro p ⟨hpF, hpx⟩
    have hx1 : p.2 1 = 0 := by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpF
    have hx0_ne : p.2 0 ≠ 0 := fun hx0 ↦ hpx (by ext i; fin_cases i <;> simp [hx0, hx1])
    have hx0_eq : p.2 0 * (p.2 0 ^ 2 - p.1) = 0 := by
      have h' : p.2 0 ^ 3 - p.1 * p.2 0 = 0 := by
        simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpF
      linarith
    exact (mul_eq_zero.mp hx0_eq).resolve_left hx0_ne
  exact hμ (by simpa using closure_minimal hsub hclosed hcl)

/-- Negative domain-authentic witness at a regular parameter value: $\mu_0 = 1$ is *not* a
bifurcation point of `planarPitchfork` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isBifurcationPoint_planarPitchfork_one : ¬ IsBifurcationPoint planarPitchfork 1 :=
  not_isBifurcationPoint_planarPitchfork_of_ne_zero one_ne_zero

/-- The planar cubic obstruction map $G(\mu, (x_0, x_1)) = (x_0^3 + \mu^2 x_0, x_1)$ on
$\mathbb{R} \times \mathbb{R}^2$, whose spatial
linearization at $(0, 0)$ has a nontrivial kernel even though no nontrivial solutions exist. -/
noncomputable def planarCubicObstruction (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.2 0 ^ 3 + p.1 ^ 2 * p.2 0, p.2 1]

/-- Definitional unfolding of `Bifurcation.planarCubicObstruction`. -/
lemma planarCubicObstruction_def (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    planarCubicObstruction p =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.2 0 ^ 3 + p.1 ^ 2 * p.2 0, p.2 1] := rfl

@[simp, grind =] lemma planarCubicObstruction_apply_zero (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    planarCubicObstruction p 0 = p.2 0 ^ 3 + p.1 ^ 2 * p.2 0 := rfl

@[simp, grind =] lemma planarCubicObstruction_apply_one (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    planarCubicObstruction p 1 = p.2 1 := rfl

/-- `planarCubicObstruction` is $C^\infty$ on $\mathbb{R} \times \mathbb{R}^2$. -/
theorem contDiff_planarCubicObstruction : ContDiff ℝ ∞ planarCubicObstruction := by
  rw [funext planarCubicObstruction_def]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · simpa using ((contDiff_planarStateCoord 0).pow 3).add
      ((contDiff_fst.pow 2).mul (contDiff_planarStateCoord 0))
  · simpa using contDiff_planarStateCoord 1

/-- `planarCubicObstruction` admits the global trivial branch $x = 0$. -/
theorem isTrivialBranch_planarCubicObstruction : IsTrivialBranch planarCubicObstruction := by
  intro μ; ext i; fin_cases i <;> simp

/-- Spatial linearization of `planarCubicObstruction` at $(\mu_0, x_0) = (0, 0)$: the coordinate
projection $(v_0, v_1) \mapsto (0, v_1)$, matching `planarPitchfork` at $(0, 0)$. -/
theorem spatialFDeriv_planarCubicObstruction_zero :
    spatialFDeriv (𝕜 := ℝ) planarCubicObstruction 0 0 =
      ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  have hdiff : DifferentiableAt ℝ planarCubicObstruction (0, 0) :=
    contDiff_planarCubicObstruction.differentiable (by simp) (0, 0)
  have hslice : (fun x : EuclideanSpace ℝ (Fin 2) ↦ planarCubicObstruction (0, x)) =
      fun x ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 0 ^ 3, x 1] := by
    ext x i; fin_cases i <;> simp
  refine (hasFDerivAt_timeSlice hdiff).unique ?_
  rw [hslice]; exact hasFDerivAt_planarCubicSlice

/-- The spatial kernel of `planarCubicObstruction` at $(0, 0)$ is $\mathbb{R} \cdot e_0$. -/
theorem ker_spatialFDeriv_planarCubicObstruction_zero :
    (spatialFDeriv (𝕜 := ℝ) planarCubicObstruction 0 0).ker =
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} := by
  rw [spatialFDeriv_planarCubicObstruction_zero, ← spatialFDeriv_planarPitchfork_zero,
    ker_spatialFDeriv_planarPitchfork_zero]

/-- The spatial kernel of `planarCubicObstruction` at $(0, 0)$ has real dimension $1$. -/
theorem finrank_ker_spatialFDeriv_planarCubicObstruction_zero :
    Module.finrank ℝ (spatialFDeriv (𝕜 := ℝ) planarCubicObstruction 0 0).ker = 1 := by
  rw [ker_spatialFDeriv_planarCubicObstruction_zero, finrank_span_singleton (by simp)]

/-- `planarCubicObstruction` has *no* nontrivial real solutions anywhere in
$\mathbb{R} \times \mathbb{R}^2$. -/
theorem nontrivialSolutionSet_planarCubicObstruction_eq_empty :
    nontrivialSolutionSet planarCubicObstruction = ∅ := by
  ext p
  simp only [mem_nontrivialSolutionSet_iff, mem_empty_iff_false, iff_false, not_and]
  intro hpF hpx
  apply hpx
  have hx1 : p.2 1 = 0 := by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpF
  have hx0_eq : p.2 0 * (p.2 0 ^ 2 + p.1 ^ 2) = 0 := by
    have h' : p.2 0 ^ 3 + p.1 ^ 2 * p.2 0 = 0 := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpF
    linarith
  have hx0 : p.2 0 = 0 := by
    rcases mul_eq_zero.mp hx0_eq with h | h
    · exact h
    · nlinarith [sq_nonneg (p.2 0), sq_nonneg p.1]
  ext i; fin_cases i <;> simp [hx0, hx1]

/-- Despite having no nontrivial solutions, `spatialFDeriv planarCubicObstruction 0 0` has a
nonzero kernel vector $e_0 = (1, 0)$ at $\mu_0 = 0$. -/
theorem exists_ne_zero_spatialFDeriv_planarCubicObstruction_zero :
    ∃ v : EuclideanSpace ℝ (Fin 2),
      v ≠ 0 ∧ spatialFDeriv (𝕜 := ℝ) planarCubicObstruction 0 0 v = 0 :=
  ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), by simp, by
    rw [spatialFDeriv_planarCubicObstruction_zero]; simp⟩

/-- No real parameter $\mu \in \mathbb{R}$ is a bifurcation point of `planarCubicObstruction` from
the trivial branch. -/
theorem not_isBifurcationPoint_planarCubicObstruction (μ : ℝ) :
    ¬ IsBifurcationPoint planarCubicObstruction μ :=
  not_isBifurcationPoint_of_nontrivialSolutionSet_eq_empty
    nontrivialSolutionSet_planarCubicObstruction_eq_empty μ

/-- **Kernel Non-Sufficiency Counterexample**: $\mu_0 = 0$ is *not* a bifurcation point of
`planarCubicObstruction`, proving that $\ker D_x F(\mu_0, 0) \neq \{0\}$ is not sufficient for
bifurcation without transversality or odd-multiplicity eigenvalue crossing. -/
theorem not_isBifurcationPoint_planarCubicObstruction_zero :
    ¬ IsBifurcationPoint planarCubicObstruction 0 :=
  not_isBifurcationPoint_planarCubicObstruction 0
end PlanarWitnesses

end Bifurcation
