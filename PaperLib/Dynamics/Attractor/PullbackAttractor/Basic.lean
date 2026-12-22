module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Nonautonomous Processes and Pullback Attractors

Nonautonomous spatially continuous processes (`PaperLib.Dynamics.IsSpatialProcessOn`), invariant
families and entire solutions (`PaperLib.Dynamics.IsProcessInvariant`,
`PaperLib.Dynamics.IsEntireSolutionOn`), attractivity, absorbing sets, and contraction
(`PaperLib.Dynamics.IsForwardAttractingOn`, `PaperLib.Dynamics.IsPointwisePullbackAttractingOn`,
`PaperLib.Dynamics.IsPullbackSetAttractingOn`, `PaperLib.Dynamics.IsPullbackAttractorOn`,
`PaperLib.Dynamics.IsUniformlyAbsorbingOn`,
`PaperLib.Dynamics.IsUniformlyStrictlyContractingOn`, `PaperLib.Dynamics.IsContractingOnSet`), the
pullback image intersection attractor (`PaperLib.Dynamics.pullbackImageInter`,
`PaperLib.Dynamics.isPullbackAttractorOn_pullbackImageInter`), unique bounded entire attractors
(`PaperLib.Dynamics.exists_unique_entireSolution_of_isContractingOnSet`,
`PaperLib.Dynamics.exists_unique_entireSolution_of_isUniformlyStrictlyContractingOn`), and
$\mathbb{R}$ witnesses.

## Main declarations

- `PaperLib.Dynamics.IsSpatialProcessOn` (`isSpatialProcessOn_def`, `isSpatialProcessOn_iff`,
  `.map_self`, `.map_comp`, `.mapsTo`, `.continuousOn`).
- `PaperLib.Dynamics.IsProcessInvariant`, `PaperLib.Dynamics.IsProcessPosInvariant`,
  `PaperLib.Dynamics.IsProcessNegInvariant`, `PaperLib.Dynamics.isProcessInvariant_iff_pos_and_neg`,
  `PaperLib.Dynamics.IsEntireSolutionOn` (`.mem`, `.map_eq`).
- `PaperLib.Dynamics.IsForwardAttractingOn`, `PaperLib.Dynamics.IsPointwisePullbackAttractingOn`,
  `PaperLib.Dynamics.IsPullbackSetAttractingOn` (`.isPointwisePullbackAttractingOn`),
  `PaperLib.Dynamics.IsPullbackAttractorOn`, `PaperLib.Dynamics.IsUniformlyAbsorbingOn`,
  `PaperLib.Dynamics.IsUniformlyStrictlyContractingOn`, `PaperLib.Dynamics.IsContractingOnSet`
  (`.isContractingOnSet_of_isBounded`).
- `PaperLib.Dynamics.pullbackImageInter` (`pullbackImageInter_def`, `mem_pullbackImageInter_iff`,
  `pullbackImageInter_subset_self`), `PaperLib.Dynamics.isPullbackAttractorOn_pullbackImageInter`,
  `PaperLib.Dynamics.exists_unique_entireSolution_of_isContractingOnSet`,
  `PaperLib.Dynamics.exists_unique_entireSolution_of_isUniformlyStrictlyContractingOn`.
- Witnesses: `PaperLib.Dynamics.nonautonomousSineProcess`,
  `PaperLib.Dynamics.isSpatialProcessOn_nonautonomousSineProcess`,
  `PaperLib.Dynamics.isUniformlyAbsorbingOn_nonautonomousSineProcess`,
  `PaperLib.Dynamics.isUniformlyStrictlyContractingOn_nonautonomousSineProcess`,
  `PaperLib.Dynamics.pullbackImageInter_nonautonomousSineProcess`,
  `PaperLib.Dynamics.isPullbackAttractorOn_nonautonomousSineProcess`,
  `PaperLib.Dynamics.isSpatialProcessOn_id_Icc`,
  `PaperLib.Dynamics.isUniformlyAbsorbingOn_id_Icc`,
  `PaperLib.Dynamics.pullbackImageInter_id_Icc`,
  `PaperLib.Dynamics.isPullbackAttractorOn_id_Icc`,
  `PaperLib.Dynamics.not_subsingleton_pullbackImageInter_id_Icc`,
  `PaperLib.Dynamics.isEntireSolutionOn_id_Icc_zero`,
  `PaperLib.Dynamics.isEntireSolutionOn_id_Icc_one`.

## References

* Abdallah Alsammani, *Mathematical Analysis of Autonomous and Nonautonomous Hepatitis B Virus
  Transmission Models*, arXiv:2305.08210 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Dynamics

/-! ### Spatially continuous nonautonomous processes on a subset -/

section Process

variable {X : Type*} [TopologicalSpace X]

/-- A two-parameter map $\varphi : \mathbb{R} \to \mathbb{R} \to X \to X$ is a **spatially
continuous nonautonomous process on $S \subseteq X$** if $\varphi(t_0, t_0) = \mathrm{id}$ on $S$,
the forward cocycle identity holds for $t_0 \le t_1 \le t_2$ on $S$, and $\varphi(t, t_0)$ maps $S$
spatially continuously into $S$ for $t_0 \le t$. -/
def IsSpatialProcessOn (φ : ℝ → ℝ → X → X) (S : Set X) : Prop :=
  (∀ t₀, ∀ x ∈ S, φ t₀ t₀ x = x) ∧
    (∀ t₀ t₁ t₂, t₀ ≤ t₁ → t₁ ≤ t₂ → ∀ x ∈ S, φ t₂ t₀ x = φ t₂ t₁ (φ t₁ t₀ x)) ∧
    (∀ t₀ t, t₀ ≤ t → Set.MapsTo (φ t t₀) S S) ∧
    (∀ t₀ t, t₀ ≤ t → ContinuousOn (φ t t₀) S)

/-- Definitional equality for `PaperLib.Dynamics.IsSpatialProcessOn`. -/
lemma isSpatialProcessOn_def (φ : ℝ → ℝ → X → X) (S : Set X) :
    IsSpatialProcessOn φ S = ((∀ t₀, ∀ x ∈ S, φ t₀ t₀ x = x) ∧
      (∀ t₀ t₁ t₂, t₀ ≤ t₁ → t₁ ≤ t₂ → ∀ x ∈ S, φ t₂ t₀ x = φ t₂ t₁ (φ t₁ t₀ x)) ∧
      (∀ t₀ t, t₀ ≤ t → Set.MapsTo (φ t t₀) S S) ∧
      (∀ t₀ t, t₀ ≤ t → ContinuousOn (φ t t₀) S)) := by rfl

@[grind =]
lemma isSpatialProcessOn_iff {φ : ℝ → ℝ → X → X} {S : Set X} :
    IsSpatialProcessOn φ S ↔ (∀ t₀, ∀ x ∈ S, φ t₀ t₀ x = x) ∧
      (∀ t₀ t₁ t₂, t₀ ≤ t₁ → t₁ ≤ t₂ → ∀ x ∈ S, φ t₂ t₀ x = φ t₂ t₁ (φ t₁ t₀ x)) ∧
      (∀ t₀ t, t₀ ≤ t → Set.MapsTo (φ t t₀) S S) ∧
      (∀ t₀ t, t₀ ≤ t → ContinuousOn (φ t t₀) S) := Iff.rfl

lemma IsSpatialProcessOn.map_self {φ : ℝ → ℝ → X → X} {S : Set X} (hφ : IsSpatialProcessOn φ S)
    {t₀ : ℝ} {x : X} (hx : x ∈ S) : φ t₀ t₀ x = x := hφ.1 t₀ x hx

lemma IsSpatialProcessOn.map_comp {φ : ℝ → ℝ → X → X} {S : Set X} (hφ : IsSpatialProcessOn φ S)
    {t₀ t₁ t₂ : ℝ} (h₀₁ : t₀ ≤ t₁) (h₁₂ : t₁ ≤ t₂) {x : X} (hx : x ∈ S) :
    φ t₂ t₀ x = φ t₂ t₁ (φ t₁ t₀ x) := hφ.2.1 t₀ t₁ t₂ h₀₁ h₁₂ x hx

lemma IsSpatialProcessOn.mapsTo {φ : ℝ → ℝ → X → X} {S : Set X} (hφ : IsSpatialProcessOn φ S)
    {t₀ t : ℝ} (ht : t₀ ≤ t) : Set.MapsTo (φ t t₀) S S := hφ.2.2.1 t₀ t ht

lemma IsSpatialProcessOn.continuousOn {φ : ℝ → ℝ → X → X} {S : Set X}
    (hφ : IsSpatialProcessOn φ S) {t₀ t : ℝ} (ht : t₀ ≤ t) : ContinuousOn (φ t t₀) S :=
  hφ.2.2.2 t₀ t ht

end Process

/-! ### Invariant families and entire solutions -/

section Invariance

variable {X : Type*}

/-- A family $A : \mathbb{R} \to \mathcal{P}(X)$ is **process-invariant** under $\varphi$ if
$\varphi(t, t_0)(A(t_0)) = A(t)$ for all $t_0 \le t$. -/
def IsProcessInvariant (φ : ℝ → ℝ → X → X) (A : ℝ → Set X) : Prop :=
  ∀ t₀ t, t₀ ≤ t → φ t t₀ '' A t₀ = A t

lemma isProcessInvariant_def (φ : ℝ → ℝ → X → X) (A : ℝ → Set X) :
    IsProcessInvariant φ A = (∀ t₀ t, t₀ ≤ t → φ t t₀ '' A t₀ = A t) := by rfl

@[grind =]
lemma isProcessInvariant_iff {φ : ℝ → ℝ → X → X} {A : ℝ → Set X} :
    IsProcessInvariant φ A ↔ ∀ t₀ t, t₀ ≤ t → φ t t₀ '' A t₀ = A t := Iff.rfl

/-- A family $A : \mathbb{R} \to \mathcal{P}(X)$ is **positively invariant** under $\varphi$ if
$\varphi(t, t_0)(A(t_0)) \subseteq A(t)$ for all $t_0 \le t$. -/
def IsProcessPosInvariant (φ : ℝ → ℝ → X → X) (A : ℝ → Set X) : Prop :=
  ∀ t₀ t, t₀ ≤ t → φ t t₀ '' A t₀ ⊆ A t

lemma isProcessPosInvariant_def (φ : ℝ → ℝ → X → X) (A : ℝ → Set X) :
    IsProcessPosInvariant φ A = (∀ t₀ t, t₀ ≤ t → φ t t₀ '' A t₀ ⊆ A t) := by rfl

@[grind =]
lemma isProcessPosInvariant_iff {φ : ℝ → ℝ → X → X} {A : ℝ → Set X} :
    IsProcessPosInvariant φ A ↔ ∀ t₀ t, t₀ ≤ t → φ t t₀ '' A t₀ ⊆ A t := Iff.rfl

/-- A family $A : \mathbb{R} \to \mathcal{P}(X)$ is **negatively invariant** under $\varphi$ if
$A(t) \subseteq \varphi(t, t_0)(A(t_0))$ for all $t_0 \le t$. -/
def IsProcessNegInvariant (φ : ℝ → ℝ → X → X) (A : ℝ → Set X) : Prop :=
  ∀ t₀ t, t₀ ≤ t → A t ⊆ φ t t₀ '' A t₀

lemma isProcessNegInvariant_def (φ : ℝ → ℝ → X → X) (A : ℝ → Set X) :
    IsProcessNegInvariant φ A = (∀ t₀ t, t₀ ≤ t → A t ⊆ φ t t₀ '' A t₀) := by rfl

@[grind =]
lemma isProcessNegInvariant_iff {φ : ℝ → ℝ → X → X} {A : ℝ → Set X} :
    IsProcessNegInvariant φ A ↔ ∀ t₀ t, t₀ ≤ t → A t ⊆ φ t t₀ '' A t₀ := Iff.rfl

/-- Process invariance is equivalent to simultaneous positive and negative invariance. -/
theorem isProcessInvariant_iff_pos_and_neg {φ : ℝ → ℝ → X → X} {A : ℝ → Set X} :
    IsProcessInvariant φ A ↔ IsProcessPosInvariant φ A ∧ IsProcessNegInvariant φ A := by
  simp only [isProcessInvariant_iff, isProcessPosInvariant_iff, isProcessNegInvariant_iff,
    Set.Subset.antisymm_iff]
  exact ⟨fun h ↦ ⟨fun t₀ t ht ↦ (h t₀ t ht).1, fun t₀ t ht ↦ (h t₀ t ht).2⟩,
    fun ⟨hpos, hneg⟩ t₀ t ht ↦ ⟨hpos t₀ t ht, hneg t₀ t ht⟩⟩

/-- A trajectory $\xi : \mathbb{R} \to X$ is an **entire solution on $S$** for $\varphi$ if
$\xi(t) \in S$ for all $t$ and $\varphi(t, t_0, \xi(t_0)) = \xi(t)$ for all $t_0 \le t$. -/
def IsEntireSolutionOn (φ : ℝ → ℝ → X → X) (S : Set X) (ξ : ℝ → X) : Prop :=
  (∀ t, ξ t ∈ S) ∧ ∀ t₀ t, t₀ ≤ t → φ t t₀ (ξ t₀) = ξ t

lemma isEntireSolutionOn_def (φ : ℝ → ℝ → X → X) (S : Set X) (ξ : ℝ → X) :
    IsEntireSolutionOn φ S ξ =
      ((∀ t, ξ t ∈ S) ∧ ∀ t₀ t, t₀ ≤ t → φ t t₀ (ξ t₀) = ξ t) := by rfl

@[grind =]
lemma isEntireSolutionOn_iff {φ : ℝ → ℝ → X → X} {S : Set X} {ξ : ℝ → X} :
    IsEntireSolutionOn φ S ξ ↔ (∀ t, ξ t ∈ S) ∧ ∀ t₀ t, t₀ ≤ t → φ t t₀ (ξ t₀) = ξ t := Iff.rfl

lemma IsEntireSolutionOn.mem {φ : ℝ → ℝ → X → X} {S : Set X} {ξ : ℝ → X}
    (hξ : IsEntireSolutionOn φ S ξ) (t : ℝ) : ξ t ∈ S := hξ.1 t

lemma IsEntireSolutionOn.map_eq {φ : ℝ → ℝ → X → X} {S : Set X} {ξ : ℝ → X}
    (hξ : IsEntireSolutionOn φ S ξ) {t₀ t : ℝ} (ht : t₀ ≤ t) : φ t t₀ (ξ t₀) = ξ t :=
  hξ.2 t₀ t ht

end Invariance

/-! ### Attractivity, absorbing sets, and contracting property -/

section MetricAttractivity

variable {X : Type*} [MetricSpace X]

/-- A family $A$ is **forward attracting on $S$** for $\varphi$ if
$\mathrm{dist}(\varphi(t, t_0, x), A(t)) \to 0$ as $t \to +\infty$ for all $t_0 \in \mathbb{R}$ and
$x \in S$. -/
def IsForwardAttractingOn (φ : ℝ → ℝ → X → X) (S : Set X) (A : ℝ → Set X) : Prop :=
  ∀ t₀ : ℝ, ∀ x ∈ S, Filter.Tendsto (fun t ↦ Metric.infDist (φ t t₀ x) (A t)) Filter.atTop (𝓝 0)

lemma isForwardAttractingOn_def (φ : ℝ → ℝ → X → X) (S : Set X) (A : ℝ → Set X) :
    IsForwardAttractingOn φ S A = (∀ t₀ : ℝ, ∀ x ∈ S,
      Filter.Tendsto (fun t ↦ Metric.infDist (φ t t₀ x) (A t)) Filter.atTop (𝓝 0)) := by rfl

@[grind =]
lemma isForwardAttractingOn_iff {φ : ℝ → ℝ → X → X} {S : Set X} {A : ℝ → Set X} :
    IsForwardAttractingOn φ S A ↔ ∀ t₀ : ℝ, ∀ x ∈ S,
      Filter.Tendsto (fun t ↦ Metric.infDist (φ t t₀ x) (A t)) Filter.atTop (𝓝 0) := Iff.rfl

/-- A family $A$ is **pointwise pullback attracting on $S$** for $\varphi$ if
$\mathrm{dist}(\varphi(t, t_0, x), A(t)) \to 0$ as $t_0 \to -\infty$ for all $t \in \mathbb{R}$
and $x \in S$. -/
def IsPointwisePullbackAttractingOn (φ : ℝ → ℝ → X → X) (S : Set X) (A : ℝ → Set X) : Prop :=
  ∀ t : ℝ, ∀ x ∈ S, Filter.Tendsto (fun t₀ ↦ Metric.infDist (φ t t₀ x) (A t)) Filter.atBot (𝓝 0)

lemma isPointwisePullbackAttractingOn_def (φ : ℝ → ℝ → X → X) (S : Set X) (A : ℝ → Set X) :
    IsPointwisePullbackAttractingOn φ S A = (∀ t : ℝ, ∀ x ∈ S,
      Filter.Tendsto (fun t₀ ↦ Metric.infDist (φ t t₀ x) (A t)) Filter.atBot (𝓝 0)) := by rfl

@[grind =]
lemma isPointwisePullbackAttractingOn_iff {φ : ℝ → ℝ → X → X} {S : Set X} {A : ℝ → Set X} :
    IsPointwisePullbackAttractingOn φ S A ↔ ∀ t : ℝ, ∀ x ∈ S,
      Filter.Tendsto (fun t₀ ↦ Metric.infDist (φ t t₀ x) (A t)) Filter.atBot (𝓝 0) := Iff.rfl

/-- A family $A$ is **pullback set-attracting on $S$** for $\varphi$ if bounded subsets
$B \subseteq S$ are uniformly drawn into every $\varepsilon$-neighborhood of $A(t)$ as
$t_0 \to -\infty$. -/
def IsPullbackSetAttractingOn (φ : ℝ → ℝ → X → X) (S : Set X) (A : ℝ → Set X) : Prop :=
  ∀ t : ℝ, ∀ B ⊆ S, Bornology.IsBounded B → ∀ ε > 0,
    ∃ T₀ : ℝ, ∀ t₀ ≤ T₀, t₀ ≤ t → ∀ x ∈ B, Metric.infDist (φ t t₀ x) (A t) < ε

lemma isPullbackSetAttractingOn_def (φ : ℝ → ℝ → X → X) (S : Set X) (A : ℝ → Set X) :
    IsPullbackSetAttractingOn φ S A = (∀ t : ℝ, ∀ B ⊆ S, Bornology.IsBounded B → ∀ ε > 0,
      ∃ T₀ : ℝ, ∀ t₀ ≤ T₀, t₀ ≤ t → ∀ x ∈ B, Metric.infDist (φ t t₀ x) (A t) < ε) := by rfl

@[grind =]
lemma isPullbackSetAttractingOn_iff {φ : ℝ → ℝ → X → X} {S : Set X} {A : ℝ → Set X} :
    IsPullbackSetAttractingOn φ S A ↔ ∀ t : ℝ, ∀ B ⊆ S, Bornology.IsBounded B → ∀ ε > 0,
      ∃ T₀ : ℝ, ∀ t₀ ≤ T₀, t₀ ≤ t → ∀ x ∈ B, Metric.infDist (φ t t₀ x) (A t) < ε := Iff.rfl

/-- Pullback attraction of bounded subsets implies pointwise pullback attraction on $S$. -/
theorem IsPullbackSetAttractingOn.isPointwisePullbackAttractingOn {φ : ℝ → ℝ → X → X}
    {S : Set X} {A : ℝ → Set X} (h : IsPullbackSetAttractingOn φ S A) :
    IsPointwisePullbackAttractingOn φ S A := by
  intro t x hx; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨T₀, hT₀⟩ := h t {x} (Set.singleton_subset_iff.mpr hx) Bornology.isBounded_singleton ε hε
  refine eventually_atBot.mpr ⟨min T₀ t, fun t₀ ht₀ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact hT₀ t₀ (ht₀.trans (min_le_left _ _)) (ht₀.trans (min_le_right _ _)) x (mem_singleton x)

/-- A family $A$ is a **pullback attractor on $S$** for $\varphi$ if every fiber $A(t)$ is
nonempty, compact, and contained in $S$, $A$ is process-invariant, and $A$ is pullback
set-attracting on $S$. -/
def IsPullbackAttractorOn (φ : ℝ → ℝ → X → X) (S : Set X) (A : ℝ → Set X) : Prop :=
  (∀ t, (A t).Nonempty ∧ IsCompact (A t) ∧ A t ⊆ S) ∧
    IsProcessInvariant φ A ∧ IsPullbackSetAttractingOn φ S A

lemma isPullbackAttractorOn_def (φ : ℝ → ℝ → X → X) (S : Set X) (A : ℝ → Set X) :
    IsPullbackAttractorOn φ S A = ((∀ t, (A t).Nonempty ∧ IsCompact (A t) ∧ A t ⊆ S) ∧
      IsProcessInvariant φ A ∧ IsPullbackSetAttractingOn φ S A) := by rfl

@[grind =]
lemma isPullbackAttractorOn_iff {φ : ℝ → ℝ → X → X} {S : Set X} {A : ℝ → Set X} :
    IsPullbackAttractorOn φ S A ↔ (∀ t, (A t).Nonempty ∧ IsCompact (A t) ∧ A t ⊆ S) ∧
      IsProcessInvariant φ A ∧ IsPullbackSetAttractingOn φ S A := Iff.rfl

lemma IsPullbackAttractorOn.nonempty {φ : ℝ → ℝ → X → X} {S : Set X} {A : ℝ → Set X}
    (h : IsPullbackAttractorOn φ S A) (t : ℝ) : (A t).Nonempty := (h.1 t).1

lemma IsPullbackAttractorOn.isCompact {φ : ℝ → ℝ → X → X} {S : Set X} {A : ℝ → Set X}
    (h : IsPullbackAttractorOn φ S A) (t : ℝ) : IsCompact (A t) := (h.1 t).2.1

lemma IsPullbackAttractorOn.subset {φ : ℝ → ℝ → X → X} {S : Set X} {A : ℝ → Set X}
    (h : IsPullbackAttractorOn φ S A) (t : ℝ) : A t ⊆ S := (h.1 t).2.2

lemma IsPullbackAttractorOn.isProcessInvariant {φ : ℝ → ℝ → X → X} {S : Set X} {A : ℝ → Set X}
    (h : IsPullbackAttractorOn φ S A) : IsProcessInvariant φ A := h.2.1

lemma IsPullbackAttractorOn.isPullbackSetAttractingOn {φ : ℝ → ℝ → X → X} {S : Set X}
    {A : ℝ → Set X} (h : IsPullbackAttractorOn φ S A) : IsPullbackSetAttractingOn φ S A := h.2.2

/-- A subset $K \subseteq X$ is **uniformly absorbing on $S$** for $\varphi$ if $K \subseteq S$ and
every bounded subset $B \subseteq S$ enters $K$ after a uniform elapsed time $T \ge 0$. -/
def IsUniformlyAbsorbingOn (φ : ℝ → ℝ → X → X) (S K : Set X) : Prop :=
  K ⊆ S ∧ ∀ B ⊆ S, Bornology.IsBounded B → ∃ T ≥ 0, ∀ t₀ t, t₀ + T ≤ t → ∀ x ∈ B, φ t t₀ x ∈ K

lemma isUniformlyAbsorbingOn_def (φ : ℝ → ℝ → X → X) (S K : Set X) :
    IsUniformlyAbsorbingOn φ S K = (K ⊆ S ∧ ∀ B ⊆ S, Bornology.IsBounded B →
      ∃ T ≥ 0, ∀ t₀ t, t₀ + T ≤ t → ∀ x ∈ B, φ t t₀ x ∈ K) := by rfl

@[grind =]
lemma isUniformlyAbsorbingOn_iff {φ : ℝ → ℝ → X → X} {S K : Set X} :
    IsUniformlyAbsorbingOn φ S K ↔ K ⊆ S ∧ ∀ B ⊆ S, Bornology.IsBounded B →
      ∃ T ≥ 0, ∀ t₀ t, t₀ + T ≤ t → ∀ x ∈ B, φ t t₀ x ∈ K := Iff.rfl

lemma IsUniformlyAbsorbingOn.subset {φ : ℝ → ℝ → X → X} {S K : Set X}
    (h : IsUniformlyAbsorbingOn φ S K) : K ⊆ S := h.1

lemma IsUniformlyAbsorbingOn.absorb {φ : ℝ → ℝ → X → X} {S K : Set X}
    (h : IsUniformlyAbsorbingOn φ S K) {B : Set X} (hBS : B ⊆ S) (hBb : Bornology.IsBounded B) :
    ∃ T ≥ 0, ∀ t₀ t, t₀ + T ≤ t → ∀ x ∈ B, φ t t₀ x ∈ K := h.2 B hBS hBb

/-- A map $\varphi$ is **uniformly strictly contracting on $S$ relative to $x_0$** if on every
$S \cap \overline{B}(x_0, R)$ ($R > 0$) there exist $K > 0$ and $\alpha > 0$ with
$d(\varphi(t, t_0, x), \varphi(t, t_0, y))^2 \le K e^{-\alpha(t - t_0)} d(x, y)^2$ for
$t_0 \le t$. -/
def IsUniformlyStrictlyContractingOn (φ : ℝ → ℝ → X → X) (S : Set X) (x₀ : X) : Prop :=
  ∀ R > 0, ∃ K > 0, ∃ α > 0, ∀ t₀ t, t₀ ≤ t →
    ∀ x ∈ S ∩ Metric.closedBall x₀ R, ∀ y ∈ S ∩ Metric.closedBall x₀ R,
      dist (φ t t₀ x) (φ t t₀ y) ^ 2 ≤ K * Real.exp (-α * (t - t₀)) * dist x y ^ 2

lemma isUniformlyStrictlyContractingOn_def (φ : ℝ → ℝ → X → X) (S : Set X) (x₀ : X) :
    IsUniformlyStrictlyContractingOn φ S x₀ =
      (∀ R > 0, ∃ K > 0, ∃ α > 0, ∀ t₀ t, t₀ ≤ t →
        ∀ x ∈ S ∩ Metric.closedBall x₀ R, ∀ y ∈ S ∩ Metric.closedBall x₀ R,
          dist (φ t t₀ x) (φ t t₀ y) ^ 2 ≤ K * Real.exp (-α * (t - t₀)) * dist x y ^ 2) := by rfl

@[grind =]
lemma isUniformlyStrictlyContractingOn_iff {φ : ℝ → ℝ → X → X} {S : Set X} {x₀ : X} :
    IsUniformlyStrictlyContractingOn φ S x₀ ↔
      ∀ R > 0, ∃ K > 0, ∃ α > 0, ∀ t₀ t, t₀ ≤ t →
        ∀ x ∈ S ∩ Metric.closedBall x₀ R, ∀ y ∈ S ∩ Metric.closedBall x₀ R,
          dist (φ t t₀ x) (φ t t₀ y) ^ 2 ≤ K * Real.exp (-α * (t - t₀)) * dist x y ^ 2 := Iff.rfl

/-- A map $\varphi$ is **exponentially contracting on $K$** if there exist $C > 0$ and $\alpha > 0$
such that $d(\varphi(t, t_0, x), \varphi(t, t_0, y))^2 \le C e^{-\alpha(t - t_0)} d(x, y)^2$
for all $t_0 \le t$ and $x, y \in K$. -/
def IsContractingOnSet (φ : ℝ → ℝ → X → X) (K : Set X) : Prop :=
  ∃ C > 0, ∃ α > 0, ∀ t₀ t, t₀ ≤ t → ∀ x ∈ K, ∀ y ∈ K,
    dist (φ t t₀ x) (φ t t₀ y) ^ 2 ≤ C * Real.exp (-α * (t - t₀)) * dist x y ^ 2

lemma isContractingOnSet_def (φ : ℝ → ℝ → X → X) (K : Set X) :
    IsContractingOnSet φ K = (∃ C > 0, ∃ α > 0, ∀ t₀ t, t₀ ≤ t → ∀ x ∈ K, ∀ y ∈ K,
      dist (φ t t₀ x) (φ t t₀ y) ^ 2 ≤ C * Real.exp (-α * (t - t₀)) * dist x y ^ 2) := by rfl

@[grind =]
lemma isContractingOnSet_iff {φ : ℝ → ℝ → X → X} {K : Set X} :
    IsContractingOnSet φ K ↔ ∃ C > 0, ∃ α > 0, ∀ t₀ t, t₀ ≤ t → ∀ x ∈ K, ∀ y ∈ K,
      dist (φ t t₀ x) (φ t t₀ y) ^ 2 ≤ C * Real.exp (-α * (t - t₀)) * dist x y ^ 2 := Iff.rfl

/-- Uniform strict contraction on $S$ relative to $x_0$ implies exponential contraction on any
bounded subset $K \subseteq S$. -/
theorem IsUniformlyStrictlyContractingOn.isContractingOnSet_of_isBounded
    {φ : ℝ → ℝ → X → X} {S K : Set X} {x₀ : X}
    (h : IsUniformlyStrictlyContractingOn φ S x₀) (hKS : K ⊆ S) (hKb : Bornology.IsBounded K) :
    IsContractingOnSet φ K := by
  obtain ⟨R, hR, hKR⟩ := hKb.subset_closedBall_lt 0 x₀
  obtain ⟨C, hC, α, hα, hbound⟩ := h R hR
  exact ⟨C, hC, α, hα, fun t₀ t ht x hx y hy ↦
    hbound t₀ t ht x ⟨hKS hx, hKR hx⟩ y ⟨hKS hy, hKR hy⟩⟩

end MetricAttractivity

/-! ### Canonical pullback attractor construction and main theorems -/

section PullbackImageInter

/-- The **pullback image intersection** of $K \subseteq X$ under $\varphi$, defined at time
$t \in \mathbb{R}$ by $\bigcap_{s \le t} \varphi(t, s)(K)$. -/
def pullbackImageInter {X : Type*} (φ : ℝ → ℝ → X → X) (K : Set X) (t : ℝ) : Set X :=
  ⋂ s ∈ Set.Iic t, φ t s '' K

lemma pullbackImageInter_def {X : Type*} (φ : ℝ → ℝ → X → X) (K : Set X) (t : ℝ) :
    pullbackImageInter φ K t = ⋂ s ∈ Set.Iic t, φ t s '' K := by rfl

@[grind =]
lemma mem_pullbackImageInter_iff {X : Type*} {φ : ℝ → ℝ → X → X} {K : Set X} {t : ℝ} {x : X} :
    x ∈ pullbackImageInter φ K t ↔ ∀ s ≤ t, x ∈ φ t s '' K := by
  simp only [pullbackImageInter, mem_iInter, mem_Iic]

/-- For a spatially continuous process on $S$ and $K \subseteq S$, `pullbackImageInter φ K t`
is contained in $K$. -/
theorem pullbackImageInter_subset_self {X : Type*} [TopologicalSpace X] {φ : ℝ → ℝ → X → X}
    {S K : Set X} (hφ : IsSpatialProcessOn φ S) (hKS : K ⊆ S) (t : ℝ) :
    pullbackImageInter φ K t ⊆ K := by
  intro x hx; obtain ⟨y, hyK, rfl⟩ := (mem_pullbackImageInter_iff.mp hx) t le_rfl
  rwa [hφ.map_self (hKS hyK)]

section MetricOmegaLimit

variable {X : Type*} [MetricSpace X] {φ : ℝ → ℝ → X → X} {S K : Set X}

private lemma image_mono_past (hφ : IsSpatialProcessOn φ S) (hKS : K ⊆ S)
    (hK_inv : ∀ t₀ t, t₀ ≤ t → φ t t₀ '' K ⊆ K) {s₁ s₂ t : ℝ} (h₁₂ : s₁ ≤ s₂) (h₂t : s₂ ≤ t) :
    φ t s₁ '' K ⊆ φ t s₂ '' K := by
  rintro _ ⟨x, hxK, rfl⟩; rw [hφ.map_comp h₁₂ h₂t (hKS hxK)]
  exact ⟨φ s₂ s₁ x, hK_inv s₁ s₂ h₁₂ ⟨x, hxK, rfl⟩, rfl⟩

private lemma image_sub_antitone (hφ : IsSpatialProcessOn φ S) (hKS : K ⊆ S)
    (hK_inv : ∀ t₀ t, t₀ ≤ t → φ t t₀ '' K ⊆ K) (t : ℝ) (n : ℕ) :
    φ t (t - ((n + 1 : ℕ) : ℝ)) '' K ⊆ φ t (t - (n : ℝ)) '' K :=
  image_mono_past hφ hKS hK_inv (by push_cast; linarith) (by linarith)

private lemma image_sub_isCompact (hφ : IsSpatialProcessOn φ S) (hKS : K ⊆ S) (hK_cpt : IsCompact K)
    {s t : ℝ} (hst : s ≤ t) : IsCompact (φ t s '' K) :=
  hK_cpt.image_of_continuousOn ((hφ.continuousOn hst).mono hKS)

private lemma pullbackImageInter_eq_iInter_nat (hφ : IsSpatialProcessOn φ S) (hKS : K ⊆ S)
    (hK_inv : ∀ t₀ t, t₀ ≤ t → φ t t₀ '' K ⊆ K) (t : ℝ) :
    pullbackImageInter φ K t = ⋂ n : ℕ, φ t (t - (n : ℝ)) '' K := by
  ext x; simp only [mem_pullbackImageInter_iff, mem_iInter]
  refine ⟨fun hx n ↦ hx (t - (n : ℝ)) (by linarith), fun hx s hs ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (t - s)
  exact image_mono_past hφ hKS hK_inv (by linarith) hs (hx n)

private lemma pullbackImageInter_nonempty (hφ : IsSpatialProcessOn φ S) (hKS : K ⊆ S)
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_inv : ∀ t₀ t, t₀ ≤ t → φ t t₀ '' K ⊆ K) (t : ℝ) :
    (pullbackImageInter φ K t).Nonempty := by
  rw [pullbackImageInter_eq_iInter_nat hφ hKS hK_inv]
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ φ t (t - (n : ℝ)) '' K) (image_sub_antitone hφ hKS hK_inv t)
    (fun _ ↦ hK_ne.image _) (image_sub_isCompact hφ hKS hK_cpt (by simp))
    (fun n ↦ (image_sub_isCompact hφ hKS hK_cpt (by linarith)).isClosed)

private lemma pullbackImageInter_negInvariant (hφ : IsSpatialProcessOn φ S) (hKS : K ⊆ S)
    (hK_cpt : IsCompact K) (hK_inv : ∀ t₀ t, t₀ ≤ t → φ t t₀ '' K ⊆ K)
    {t₀ t : ℝ} (ht₀t : t₀ ≤ t) :
    pullbackImageInter φ K t ⊆ φ t t₀ '' pullbackImageInter φ K t₀ := by
  intro y hy
  let F : ℕ → Set X := fun n ↦ φ t₀ (t₀ - (n : ℝ)) '' K
  let E : ℕ → Set X := fun n ↦ F n ∩ φ t t₀ ⁻¹' {y}
  have hF_sub : ∀ n, F n ⊆ K := fun n ↦ hK_inv (t₀ - (n : ℝ)) t₀ (by linarith)
  have hE_ne : ∀ n, (E n).Nonempty := by
    intro n; obtain ⟨z, hzK, hzy⟩ := (mem_pullbackImageInter_iff.mp hy) (t₀ - (n : ℝ)) (by linarith)
    refine ⟨φ t₀ (t₀ - (n : ℝ)) z, ⟨z, hzK, rfl⟩, ?_⟩
    change φ t t₀ (φ t₀ (t₀ - (n : ℝ)) z) = y
    rw [← hφ.map_comp (by linarith) ht₀t (hKS hzK)]; exact hzy
  have hE_cl : ∀ n, IsClosed (E n) := fun n ↦
    ((hφ.continuousOn ht₀t).mono ((hF_sub n).trans hKS)).preimage_isClosed_of_isClosed
      (image_sub_isCompact hφ hKS hK_cpt (by linarith)).isClosed isClosed_singleton
  obtain ⟨x, hxE⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    E (fun n _ hx ↦ ⟨image_sub_antitone hφ hKS hK_inv t₀ n hx.1, hx.2⟩) hE_ne
    (hK_cpt.of_isClosed_subset (hE_cl 0) (inter_subset_left.trans (hF_sub 0))) hE_cl
  refine ⟨x, ?_, (mem_iInter.mp hxE 0).2⟩
  rw [pullbackImageInter_eq_iInter_nat hφ hKS hK_inv t₀]
  exact mem_iInter.mpr fun n ↦ (mem_iInter.mp hxE n).1

private lemma pullbackImageInter_setAttracting (hφ : IsSpatialProcessOn φ S)
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) (hK_inv : ∀ t₀ t, t₀ ≤ t → φ t t₀ '' K ⊆ K)
    (hK_abs : IsUniformlyAbsorbingOn φ S K) :
    IsPullbackSetAttractingOn φ S (pullbackImageInter φ K) := by
  intro t B hBS hBb ε hε
  let A := pullbackImageInter φ K t
  have hAne : A.Nonempty := pullbackImageInter_nonempty hφ hK_abs.1 hK_ne hK_cpt hK_inv t
  let U := Metric.thickening ε A
  have hN : ∃ N : ℕ, (φ t (t - (N : ℝ)) '' K) \ U = ∅ := by
    by_contra! hne
    have hcl : ∀ n : ℕ, IsClosed ((φ t (t - (n : ℝ)) '' K) \ U) := fun n ↦
      (image_sub_isCompact hφ hK_abs.1 hK_cpt (by linarith)).isClosed.sdiff
        Metric.isOpen_thickening
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ (φ t (t - (n : ℝ)) '' K) \ U)
      (fun n ↦ sdiff_subset_sdiff_left (image_sub_antitone hφ hK_abs.1 hK_inv t n)) hne
      ((image_sub_isCompact hφ hK_abs.1 hK_cpt (by simp)).of_isClosed_subset (hcl 0) sdiff_subset)
      hcl
    have hzA : z ∈ A := by
      change z ∈ pullbackImageInter φ K t
      rw [pullbackImageInter_eq_iInter_nat hφ hK_abs.1 hK_inv t]
      exact mem_iInter.mpr fun n ↦ (mem_iInter.mp hz n).1
    exact (mem_iInter.mp hz 0).2 (Metric.self_subset_thickening hε A hzA)
  obtain ⟨N, hN⟩ := hN; obtain ⟨T, _, habs⟩ := hK_abs.absorb hBS hBb
  refine ⟨t - (N : ℝ) - T, fun t₀ ht₀T _ x hxB ↦ ?_⟩
  let s₀ : ℝ := t - (N : ℝ)
  have hmemFN : φ t t₀ x ∈ φ t s₀ '' K := by
    rw [hφ.map_comp (by linarith : t₀ ≤ s₀) (by linarith : s₀ ≤ t) (hBS hxB)]
    exact ⟨φ s₀ t₀ x, habs t₀ s₀ (by linarith) x hxB, rfl⟩
  exact (Metric.mem_thickening_iff_infDist_lt hAne).mp (Set.sdiff_eq_empty.mp hN hmemFN)

/-- **Existence of the Pullback Attractor**: if $\varphi$ is a spatially continuous nonautonomous
process on $S$ and $K \subseteq S$ is nonempty, compact, positively invariant under $\varphi$, and
uniformly absorbing on $S$, then `pullbackImageInter φ K` is a pullback attractor on $S$. -/
theorem isPullbackAttractorOn_pullbackImageInter
    (hφ : IsSpatialProcessOn φ S) (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_inv : ∀ t₀ t, t₀ ≤ t → φ t t₀ '' K ⊆ K)
    (hK_abs : IsUniformlyAbsorbingOn φ S K) :
    IsPullbackAttractorOn φ S (pullbackImageInter φ K) := by
  have hcpt : ∀ t, IsCompact (pullbackImageInter φ K t) := fun t ↦ hK_cpt.of_isClosed_subset
    (isClosed_biInter fun _ hs ↦ (image_sub_isCompact hφ hK_abs.1 hK_cpt hs).isClosed)
    (pullbackImageInter_subset_self hφ hK_abs.1 t)
  refine ⟨fun t ↦ ⟨pullbackImageInter_nonempty hφ hK_abs.1 hK_ne hK_cpt hK_inv t, hcpt t,
    (pullbackImageInter_subset_self hφ hK_abs.1 t).trans hK_abs.1⟩, ?_,
    pullbackImageInter_setAttracting hφ hK_ne hK_cpt hK_inv hK_abs⟩
  rw [isProcessInvariant_iff_pos_and_neg]
  refine ⟨?_, fun t₀ t ht₀t ↦ pullbackImageInter_negInvariant hφ hK_abs.1 hK_cpt hK_inv ht₀t⟩
  rintro t₀ t ht₀t _ ⟨x, hx, rfl⟩; rw [mem_pullbackImageInter_iff]; intro s hst
  by_cases hs : s ≤ t₀
  · obtain ⟨z, hzK, hzx⟩ := (mem_pullbackImageInter_iff.mp hx) s hs
    rw [← hzx, ← hφ.map_comp hs ht₀t (hK_abs.1 hzK)]; exact ⟨z, hzK, rfl⟩
  · have hxK : x ∈ K := pullbackImageInter_subset_self hφ hK_abs.1 t₀ hx
    rw [hφ.map_comp (le_of_not_ge hs) hst (hK_abs.1 hxK)]
    exact ⟨φ s t₀ x, hK_inv t₀ s (le_of_not_ge hs) ⟨x, hxK, rfl⟩, rfl⟩

private lemma exists_pos_diam_bound {E : Set X} (hEb : Bornology.IsBounded E) :
    ∃ D > 0, ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D := by
  obtain ⟨D₀, hD₀⟩ := Metric.isBounded_iff.mp hEb
  exact ⟨max D₀ 1, by positivity, fun x hx y hy ↦ (hD₀ hx hy).trans (le_max_left _ _)⟩

private lemma tendsto_exp_neg_mul_atTop {C α : ℝ} (hα : 0 < α) (t₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ C * Real.exp (-α * (t - t₀))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ -α * (t - t₀)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hα)).mpr
      (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
  simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hlim).const_mul C

/-- **Singleton Pullback Attractor and Unique Entire Solution under Contraction**: under the
hypotheses of `isPullbackAttractorOn_pullbackImageInter`, if additionally $\varphi$ is
exponentially contracting on $K$, then `pullbackImageInter φ K t` collapses to a singleton
$\{\xi(t)\}$ defining an entire solution $\xi$ in $K$ that is both a pullback attractor and
exponentially forward attracting on $S$, and is the unique bounded entire solution on $S$. -/
theorem exists_unique_entireSolution_of_isContractingOnSet
    (hφ : IsSpatialProcessOn φ S) (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_inv : ∀ t₀ t, t₀ ≤ t → φ t t₀ '' K ⊆ K)
    (hK_abs : IsUniformlyAbsorbingOn φ S K)
    (hC : IsContractingOnSet φ K) :
    ∃ ξ : ℝ → X,
      (∀ t, ξ t ∈ K) ∧
      IsEntireSolutionOn φ S ξ ∧
      (∀ t, pullbackImageInter φ K t = {ξ t}) ∧
      IsPullbackAttractorOn φ S (fun t ↦ {ξ t}) ∧
      IsForwardAttractingOn φ S (fun t ↦ {ξ t}) ∧
      (∀ B ⊆ S, Bornology.IsBounded B → ∃ T ≥ 0, ∃ C > 0, ∃ α > 0,
        ∀ t₀ t, t₀ + T ≤ t → ∀ x ∈ B,
          dist (φ t t₀ x) (ξ t) ^ 2 ≤ C * Real.exp (-α * (t - t₀))) ∧
      (∀ η : ℝ → X, IsEntireSolutionOn φ S η → Bornology.IsBounded (Set.range η) → η = ξ) := by
  have hAtt := isPullbackAttractorOn_pullbackImageInter hφ hK_ne hK_cpt hK_inv hK_abs
  obtain ⟨C₀, hC₀, α, hα, hcontract⟩ := hC
  obtain ⟨D, hD, hD_bound⟩ := exists_pos_diam_bound hK_cpt.isBounded
  have hsubsing : ∀ t, (pullbackImageInter φ K t).Subsingleton := by
    intro t x hx y hy
    have hsq_le : ∀ n : ℕ, dist x y ^ 2 ≤ C₀ * D ^ 2 * Real.exp (-α * (n : ℝ)) := by
      intro n; have hst : t - (n : ℝ) ≤ t := by linarith
      obtain ⟨u, huK, rfl⟩ := (mem_pullbackImageInter_iff.mp hx) (t - (n : ℝ)) hst
      obtain ⟨v, hvK, rfl⟩ := (mem_pullbackImageInter_iff.mp hy) (t - (n : ℝ)) hst
      have h1 := hcontract (t - (n : ℝ)) t hst u huK v hvK
      have h2 : dist u v ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg (hD_bound u huK v hvK) 2
      rw [show -α * (t - (t - (n : ℝ))) = -α * (n : ℝ) by ring] at h1
      have : 0 ≤ C₀ * Real.exp (-α * (n : ℝ)) := by positivity
      nlinarith
    have htend : Tendsto (fun n : ℕ ↦ C₀ * D ^ 2 * Real.exp (-α * (n : ℝ))) atTop (𝓝 0) :=
      ((tendsto_exp_neg_mul_atTop (C := C₀ * D ^ 2) hα 0).comp
        tendsto_natCast_atTop_atTop).congr fun n ↦ by simp
    have hle0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hsq_le)
    exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := x) (y := y)])
  let ξ : ℝ → X := fun t ↦ (hAtt.nonempty t).some
  have hξ_memA : ∀ t, ξ t ∈ pullbackImageInter φ K t := fun t ↦ (hAtt.nonempty t).some_mem
  have hξ_memK : ∀ t, ξ t ∈ K := fun t ↦ pullbackImageInter_subset_self hφ hK_abs.1 t (hξ_memA t)
  have hA_eq : ∀ t, pullbackImageInter φ K t = {ξ t} := fun t ↦ by
    ext y; exact ⟨fun hy ↦ mem_singleton_iff.mpr (hsubsing t hy (hξ_memA t)),
      fun hy ↦ mem_singleton_iff.mp hy ▸ hξ_memA t⟩
  have hξ_sol : IsEntireSolutionOn φ S ξ := by
    refine ⟨fun t ↦ hK_abs.1 (hξ_memK t), fun t₀ t ht ↦ ?_⟩
    have himg := hAtt.isProcessInvariant t₀ t ht
    rw [hA_eq t₀, hA_eq t, Set.image_singleton] at himg
    exact Set.singleton_eq_singleton_iff.mp himg
  have hAtt_sing : IsPullbackAttractorOn φ S (fun t ↦ {ξ t}) := by
    rwa [← show pullbackImageInter φ K = fun t ↦ {ξ t} from funext hA_eq]
  have hAbs_rate : ∀ B ⊆ S, Bornology.IsBounded B → ∃ T ≥ 0, ∃ C > 0, ∃ α > 0,
      ∀ t₀ t, t₀ + T ≤ t → ∀ x ∈ B,
        dist (φ t t₀ x) (ξ t) ^ 2 ≤ C * Real.exp (-α * (t - t₀)) := by
    intro B hBS hBb; obtain ⟨T, hT, habs⟩ := hK_abs.absorb hBS hBb
    refine ⟨T, hT, C₀ * D ^ 2 * Real.exp (α * T), by positivity, α, hα, fun t₀ t ht x hxB ↦ ?_⟩
    let s : ℝ := t₀ + T
    have haK : φ s t₀ x ∈ K := habs t₀ s (by linarith) x hxB
    rw [hφ.map_comp (by linarith : t₀ ≤ s) ht (hBS hxB), ← hξ_sol.map_eq ht]
    have h1 := hcontract s t ht (φ s t₀ x) haK (ξ s) (hξ_memK s)
    have h2 : dist (φ s t₀ x) (ξ s) ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (hD_bound _ haK _ (hξ_memK s)) 2
    rw [show Real.exp (-α * (t - s)) = Real.exp (α * T) * Real.exp (-α * (t - t₀)) by
      rw [← Real.exp_add]; congr 1; simp only [s]; ring] at h1
    have : 0 ≤ C₀ * (Real.exp (α * T) * Real.exp (-α * (t - t₀))) := by positivity
    nlinarith
  have hFwd : IsForwardAttractingOn φ S (fun t ↦ {ξ t}) := by
    intro t₀ x hx
    obtain ⟨T, _, C, _, β, hβ_pos, hrate⟩ :=
      hAbs_rate {x} (Set.singleton_subset_iff.mpr hx) Bornology.isBounded_singleton
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp (tendsto_exp_neg_mul_atTop (C := C) hβ_pos t₀))
        (ε ^ 2) (sq_pos_of_pos hε))
    refine eventually_atTop.mpr ⟨max (t₀ + T) T₁, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg, Metric.infDist_singleton]
    have hexp_lt := hT₁ t (ht.trans' (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hexp_lt
    have hsq := (hrate t₀ t (ht.trans' (le_max_left _ _)) x (mem_singleton x)).trans_lt hexp_lt
    nlinarith [dist_nonneg (x := φ t t₀ x) (y := ξ t)]
  have hUniq : ∀ η : ℝ → X, IsEntireSolutionOn φ S η → Bornology.IsBounded (Set.range η) →
      η = ξ := by
    intro η hη hηb; obtain ⟨T, _, habs⟩ := hK_abs.absorb (Set.range_subset_iff.mpr hη.mem) hηb
    have hη_memK : ∀ u, η u ∈ K := fun u ↦ by
      rw [← hη.map_eq (t₀ := u - T) (t := u) (by linarith)]
      exact habs (u - T) u (by linarith) (η (u - T)) (mem_range_self _)
    ext t; have htA : η t ∈ pullbackImageInter φ K t :=
      mem_pullbackImageInter_iff.mpr fun s hs ↦ ⟨η s, hη_memK s, hη.map_eq hs⟩
    rwa [hA_eq t, mem_singleton_iff] at htA
  exact ⟨ξ, hξ_memK, hξ_sol, hA_eq, hAtt_sing, hFwd, hAbs_rate, hUniq⟩

/-- **Uniformly Strictly Contracting Processes**: if $\varphi$ is uniformly strictly contracting on
$S$ relative to $x_0 \in X$, then all conclusions of
`exists_unique_entireSolution_of_isContractingOnSet` hold together with the quantitative
synchronization bound on every closed ball $S \cap \overline{B}(x_0, R)$ for all $t_0 \le t$. -/
theorem exists_unique_entireSolution_of_isUniformlyStrictlyContractingOn
    (hφ : IsSpatialProcessOn φ S) (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_inv : ∀ t₀ t, t₀ ≤ t → φ t t₀ '' K ⊆ K)
    (hK_abs : IsUniformlyAbsorbingOn φ S K)
    {x₀ : X} (hUSC : IsUniformlyStrictlyContractingOn φ S x₀) :
    ∃ ξ : ℝ → X,
      (∀ t, ξ t ∈ K) ∧
      IsEntireSolutionOn φ S ξ ∧
      (∀ t, pullbackImageInter φ K t = {ξ t}) ∧
      IsPullbackAttractorOn φ S (fun t ↦ {ξ t}) ∧
      IsForwardAttractingOn φ S (fun t ↦ {ξ t}) ∧
      (∀ B ⊆ S, Bornology.IsBounded B → ∃ T ≥ 0, ∃ C > 0, ∃ α > 0,
        ∀ t₀ t, t₀ + T ≤ t → ∀ x ∈ B,
          dist (φ t t₀ x) (ξ t) ^ 2 ≤ C * Real.exp (-α * (t - t₀))) ∧
      (∀ R > 0, ∃ K_c > 0, ∃ α > 0, ∀ t₀ t, t₀ ≤ t →
        ∀ x ∈ S ∩ Metric.closedBall x₀ R,
          dist (φ t t₀ x) (ξ t) ^ 2 ≤ K_c * Real.exp (-α * (t - t₀)) * dist x (ξ t₀) ^ 2) ∧
      (∀ η : ℝ → X, IsEntireSolutionOn φ S η → Bornology.IsBounded (Set.range η) → η = ξ) := by
  obtain ⟨ξ, hξ_K, hξ_sol, hA_eq, hAtt, hFwd, hAbs_rate, hUniq⟩ :=
    exists_unique_entireSolution_of_isContractingOnSet hφ hK_ne hK_cpt hK_inv hK_abs
      (hUSC.isContractingOnSet_of_isBounded hK_abs.1 hK_cpt.isBounded)
  obtain ⟨R_K, _, hK_ball⟩ := hK_cpt.isBounded.subset_closedBall_lt 0 x₀
  refine ⟨ξ, hξ_K, hξ_sol, hA_eq, hAtt, hFwd, hAbs_rate, fun R hR ↦ ?_, hUniq⟩
  obtain ⟨K_c, hK_c, α, hα, hbound⟩ := hUSC (max R R_K) (lt_max_of_lt_left hR)
  refine ⟨K_c, hK_c, α, hα, fun t₀ t ht x hx ↦ ?_⟩
  rw [← hξ_sol.map_eq ht]
  exact hbound t₀ t ht x ⟨hx.1, Metric.closedBall_subset_closedBall (le_max_left _ _) hx.2⟩
    (ξ t₀) ⟨hξ_sol.mem t₀, Metric.closedBall_subset_closedBall (le_max_right _ _)
      (hK_ball (hξ_K t₀))⟩

end MetricOmegaLimit

end PullbackImageInter

/-! ### Active and sharpness witnesses on $\mathbb{R}$ -/

section Witnesses

/-- Active nonautonomous affine process tracking $2 + \sin t$:
$\varphi(t, t_0, x) = e^{-(t - t_0)}(x - (2 + \sin t_0)) + (2 + \sin t)$. -/
noncomputable def nonautonomousSineProcess (t t₀ x : ℝ) : ℝ :=
  Real.exp (-(t - t₀)) * (x - (2 + Real.sin t₀)) + (2 + Real.sin t)

lemma nonautonomousSineProcess_def (t t₀ x : ℝ) :
    nonautonomousSineProcess t t₀ x =
      Real.exp (-(t - t₀)) * (x - (2 + Real.sin t₀)) + (2 + Real.sin t) := by rfl

private lemma exp_neg_mul_two_add_sign_sin_le {ε : ℝ} (hε : ε ^ 2 = 1) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    Real.exp (-(t - t₀)) * (2 + ε * Real.sin t₀) ≤ 2 + ε * Real.sin t := by
  have hmono : Monotone fun u : ℝ ↦ Real.exp u * (2 + ε * Real.sin u) := by
    refine monotone_of_deriv_nonneg (fun _ ↦ Real.differentiableAt_exp.mul
      ((differentiableAt_const 2).add (Real.differentiableAt_sin.const_mul ε))) fun u ↦ ?_
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp s * (2 + ε * Real.sin s))
        (Real.exp u * (2 + ε * Real.sin u + ε * Real.cos u)) u := by
      convert (Real.hasDerivAt_exp u).fun_mul
        ((hasDerivAt_const u (2 : ℝ)).fun_add ((Real.hasDerivAt_sin u).const_mul ε)) using 1; ring
    rw [hd.deriv]
    have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
    have hsq : (ε * Real.sin u + ε * Real.cos u) ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg (Real.sin u - Real.cos u)]
    exact mul_nonneg (Real.exp_pos u).le (by nlinarith)
  have hmul := mul_le_mul_of_nonneg_left (hmono ht) (Real.exp_pos (-t)).le
  rw [← mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.exp_add] at hmul
  rw [show Real.exp (-t + t₀) = Real.exp (-(t - t₀)) by congr 1; ring,
    show Real.exp (-t + t) = 1 by simp, one_mul] at hmul
  exact hmul

/-- `PaperLib.Dynamics.nonautonomousSineProcess` is a spatially continuous process on
$[0, \infty)$. -/
theorem isSpatialProcessOn_nonautonomousSineProcess :
    IsSpatialProcessOn nonautonomousSineProcess (Set.Ici 0) := by
  refine ⟨fun _ _ _ ↦ by simp [nonautonomousSineProcess],
    fun t₀ t₁ t₂ _ _ x _ ↦ ?_, fun t₀ t ht x hx ↦ ?_,
    fun _ _ _ ↦ ((continuous_const.mul (continuous_id.sub continuous_const)).add
      continuous_const).continuousOn⟩
  · simp only [nonautonomousSineProcess]
    rw [show Real.exp (-(t₂ - t₁)) * (Real.exp (-(t₁ - t₀)) * (x - (2 + Real.sin t₀)) +
        (2 + Real.sin t₁) - (2 + Real.sin t₁)) + (2 + Real.sin t₂) =
        Real.exp (-(t₂ - t₁)) * Real.exp (-(t₁ - t₀)) * (x - (2 + Real.sin t₀)) +
          (2 + Real.sin t₂) by ring, ← Real.exp_add]
    ring_nf
  · rw [Set.mem_Ici, nonautonomousSineProcess]
    have h0 : 0 ≤ Real.exp (-(t - t₀)) * x := mul_nonneg (Real.exp_pos _).le (Set.mem_Ici.mp hx)
    linarith [exp_neg_mul_two_add_sign_sin_le (ε := 1) (by norm_num) ht]

/-- The compact interval $[0, 4]$ is positively invariant under
`PaperLib.Dynamics.nonautonomousSineProcess`. -/
theorem mapsTo_nonautonomousSineProcess_Icc {t₀ t : ℝ} (ht : t₀ ≤ t) :
    nonautonomousSineProcess t t₀ '' Set.Icc 0 4 ⊆ Set.Icc 0 4 := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨isSpatialProcessOn_nonautonomousSineProcess.mapsTo ht hx.1, ?_⟩
  rw [nonautonomousSineProcess]
  have h1 := mul_le_mul_of_nonneg_left (by linarith [hx.2] :
    x - (2 + Real.sin t₀) ≤ 2 - Real.sin t₀) (Real.exp_pos (-(t - t₀))).le
  linarith [exp_neg_mul_two_add_sign_sin_le (ε := -1) (by norm_num) ht]

/-- The compact interval $[0, 4]$ is uniformly absorbing on $[0, \infty)$ for
`PaperLib.Dynamics.nonautonomousSineProcess`. -/
theorem isUniformlyAbsorbingOn_nonautonomousSineProcess :
    IsUniformlyAbsorbingOn nonautonomousSineProcess (Set.Ici 0) (Set.Icc 0 4) := by
  refine ⟨Set.Icc_subset_Ici_self, fun B hBS hBb ↦ ?_⟩
  obtain ⟨R, _, hBR⟩ := hBb.subset_closedBall_lt 0 (0 : ℝ)
  let M : ℝ := max R 1; have hM1 : 1 ≤ M := le_max_right _ _; have hMpos : 0 < M := by positivity
  refine ⟨Real.log M, Real.log_nonneg hM1, fun t₀ t ht x hxB ↦ ?_⟩
  have hT : 0 ≤ Real.log M := Real.log_nonneg hM1
  refine ⟨isSpatialProcessOn_nonautonomousSineProcess.mapsTo (by linarith) (hBS hxB), ?_⟩
  rw [nonautonomousSineProcess]
  have hdist := Metric.mem_closedBall.mp (hBR hxB)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hBS hxB)] at hdist
  have hexp : Real.exp (-(t - t₀)) ≤ M⁻¹ := by
    rw [← Real.exp_log hMpos, ← Real.exp_neg, Real.exp_le_exp]; linarith
  have hx_sub : x - (2 + Real.sin t₀) ≤ M :=
    by linarith [hdist.trans (le_max_left R 1), Real.neg_one_le_sin t₀]
  have hprod : Real.exp (-(t - t₀)) * (x - (2 + Real.sin t₀)) ≤ 1 := by
    by_cases hneg : x - (2 + Real.sin t₀) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg).trans zero_le_one
    · exact (mul_le_mul hexp hx_sub (le_of_not_ge hneg)
        (inv_nonneg.mpr hMpos.le)).trans_eq (inv_mul_cancel₀ hMpos.ne')
  linarith [Real.sin_le_one t]

/-- `PaperLib.Dynamics.nonautonomousSineProcess` is uniformly strictly contracting on
$[0, \infty)$ relative to $0$. -/
theorem isUniformlyStrictlyContractingOn_nonautonomousSineProcess :
    IsUniformlyStrictlyContractingOn nonautonomousSineProcess (Set.Ici 0) 0 := by
  intro R _; refine ⟨1, zero_lt_one, 2, zero_lt_two, fun t₀ t _ x _ y _ ↦ ?_⟩
  have hdiff : nonautonomousSineProcess t t₀ x - nonautonomousSineProcess t t₀ y =
      Real.exp (-(t - t₀)) * (x - y) := by simp only [nonautonomousSineProcess]; ring
  rw [Real.dist_eq, Real.dist_eq, hdiff, abs_mul, abs_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * -(t - t₀) =
      -2 * (t - t₀) by norm_num; ring, one_mul]

/-- The pullback image intersection of $[0, 4]$ under
`PaperLib.Dynamics.nonautonomousSineProcess` equals $\{2 + \sin t\}$ at every time
$t \in \mathbb{R}$. -/
theorem pullbackImageInter_nonautonomousSineProcess (t : ℝ) :
    pullbackImageInter nonautonomousSineProcess (Set.Icc 0 4) t = {2 + Real.sin t} := by
  obtain ⟨ξ, _, _, hA_eq, _, _, _, _, hUniq⟩ :=
    exists_unique_entireSolution_of_isUniformlyStrictlyContractingOn
      isSpatialProcessOn_nonautonomousSineProcess (Set.nonempty_Icc.mpr (by norm_num)) isCompact_Icc
      (fun _ _ ht ↦ mapsTo_nonautonomousSineProcess_Icc ht)
      isUniformlyAbsorbingOn_nonautonomousSineProcess
      isUniformlyStrictlyContractingOn_nonautonomousSineProcess
  let η : ℝ → ℝ := fun s ↦ 2 + Real.sin s
  have hη_sol : IsEntireSolutionOn nonautonomousSineProcess (Set.Ici 0) η :=
    ⟨fun s ↦ by simp only [η, Set.mem_Ici]; linarith [Real.neg_one_le_sin s],
      fun _ _ _ ↦ by simp [η, nonautonomousSineProcess]⟩
  have hη_bdd : Bornology.IsBounded (Set.range η) := (Metric.isBounded_Icc (1 : ℝ) 3).subset <| by
    rintro _ ⟨s, rfl⟩; exact ⟨by linarith [Real.neg_one_le_sin s], by linarith [Real.sin_le_one s]⟩
  rw [hA_eq t, ← hUniq η hη_sol hη_bdd]

/-- The non-constant singleton family $t \mapsto \{2 + \sin t\}$ is a pullback attractor on
$[0, \infty)$ for `PaperLib.Dynamics.nonautonomousSineProcess`. -/
theorem isPullbackAttractorOn_nonautonomousSineProcess :
    IsPullbackAttractorOn nonautonomousSineProcess (Set.Ici 0) (fun t ↦ {2 + Real.sin t}) := by
  have hAtt := isPullbackAttractorOn_pullbackImageInter
    isSpatialProcessOn_nonautonomousSineProcess (Set.nonempty_Icc.mpr (by norm_num)) isCompact_Icc
    (fun _ _ ht ↦ mapsTo_nonautonomousSineProcess_Icc ht)
    isUniformlyAbsorbingOn_nonautonomousSineProcess
  rwa [show pullbackImageInter nonautonomousSineProcess (Set.Icc 0 4) =
    fun t ↦ {2 + Real.sin t} from funext pullbackImageInter_nonautonomousSineProcess] at hAtt

/-- Sharpness witness: the identity map is a spatially continuous process on $[0, 1]$. -/
theorem isSpatialProcessOn_id_Icc : IsSpatialProcessOn (fun _ _ x : ℝ ↦ x) (Set.Icc 0 1) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ mapsTo_id _, fun _ _ _ ↦ continuousOn_id⟩

/-- Sharpness witness: $[0, 1]$ is uniformly absorbing on $[0, 1]$ for the identity process. -/
theorem isUniformlyAbsorbingOn_id_Icc :
    IsUniformlyAbsorbingOn (fun _ _ x : ℝ ↦ x) (Set.Icc 0 1) (Set.Icc 0 1) :=
  ⟨Subset.rfl, fun _ hBS _ ↦ ⟨0, le_rfl, fun _ _ _ _ hx ↦ hBS hx⟩⟩

/-- Sharpness witness: the pullback image intersection of $[0, 1]$ under the identity process
equals $[0, 1]$ for all $t \in \mathbb{R}$. -/
theorem pullbackImageInter_id_Icc (t : ℝ) :
    pullbackImageInter (fun _ _ x : ℝ ↦ x) (Set.Icc 0 1) t = Set.Icc 0 1 := by
  ext x; simp only [mem_pullbackImageInter_iff, Set.image_id']
  exact ⟨fun h ↦ h t le_rfl, fun hx _ _ ↦ hx⟩

/-- Sharpness witness: without contraction, the identity process on $[0, 1]$ admits the pullback
attractor `pullbackImageInter (fun _ _ x ↦ x) (Set.Icc 0 1)` with fiber $[0, 1]$. -/
theorem isPullbackAttractorOn_id_Icc :
    IsPullbackAttractorOn (fun _ _ x : ℝ ↦ x) (Set.Icc 0 1)
      (pullbackImageInter (fun _ _ x : ℝ ↦ x) (Set.Icc 0 1)) :=
  isPullbackAttractorOn_pullbackImageInter isSpatialProcessOn_id_Icc
    (Set.nonempty_Icc.mpr zero_le_one) isCompact_Icc (fun _ _ _ ↦ by rw [Set.image_id'])
    isUniformlyAbsorbingOn_id_Icc

/-- Sharpness witness: `pullbackImageInter (fun _ _ x ↦ x) (Set.Icc 0 1) t` is not a singleton. -/
theorem not_subsingleton_pullbackImageInter_id_Icc (t : ℝ) :
    ¬ (pullbackImageInter (fun _ _ x : ℝ ↦ x) (Set.Icc 0 1) t).Subsingleton := by
  rw [pullbackImageInter_id_Icc]; intro hsub
  exact absurd (hsub ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩) (by norm_num)

/-- Sharpness witness: $t \mapsto 0$ is an entire solution on $[0, 1]$ for the identity process. -/
theorem isEntireSolutionOn_id_Icc_zero :
    IsEntireSolutionOn (fun _ _ x : ℝ ↦ x) (Set.Icc 0 1) (fun _ ↦ 0) :=
  ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ _ ↦ rfl⟩

/-- Sharpness witness: $t \mapsto 1$ is an entire solution on $[0, 1]$ for the identity process. -/
theorem isEntireSolutionOn_id_Icc_one :
    IsEntireSolutionOn (fun _ _ x : ℝ ↦ x) (Set.Icc 0 1) (fun _ ↦ 1) :=
  ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ _ ↦ rfl⟩

end Witnesses

end PaperLib.Dynamics
