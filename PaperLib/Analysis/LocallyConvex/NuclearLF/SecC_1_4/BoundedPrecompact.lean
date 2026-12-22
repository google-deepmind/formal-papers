/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Bornological
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.UniformSpace.Completion

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Von Neumann Bounded, Relatively Compact, and Pre-Compact Sets in Locally Convex Spaces

This module develops neighborhood-scaling, sequential, continuous-seminorm, and weak-topology
characterizations of von Neumann bounded subsets of topological vector spaces, contrasts metric
boundedness against von Neumann boundedness via the standard bounded compatible metric
$d'(x, y) = d(x, y) / (1 + d(x, y))$, and formalizes relatively compact (`IsRelativelyCompact`) and
pre-compact (`IsPrecompact`) subsets together with their completion, total-boundedness, finite
neighborhood-translation, completeness, and quasi-completeness equivalences and infinite-dimensional
unit-ball counterexamples.

## Main declarations

- `Bornology.isVonNBounded_iff_forall_nhds_exists_ne_zero_smul_subset`,
  `Bornology.isVonNBounded_iff_forall_nhds_exists_ne_zero_subset_smul`,
  `Bornology.isVonNBounded_iff_forall_nhds_exists_subset_smul`: neighborhood-scaling criteria for
  `Bornology.IsVonNBounded`.
- `Bornology.isVonNBounded_iff_forall_seq_smul_tendsto_zero`: sequential null-scalar
  characterization of von Neumann boundedness.
- `Seminorm.isBounded_image_iff_bddAbove`, `WithSeminorms.isVonNBounded_iff_seminorm_isBounded`,
  `WithSeminorms.isVonNBounded_tfae`,
  `Bornology.isVonNBounded_iff_forall_continuous_seminorm_isBounded`,
  `Bornology.isVonNBounded_locallyConvex_tfae`: seminorm, sequential, dual, and weak-topology
  characterizations of von Neumann boundedness.
- `NormedSpace.isVonNBounded_tfae`, `not_isVonNBounded_univ_of_nontrivial`,
  `Metric.boundedMetricSpace`, `Metric.boundedMetricSpace_diam_univ_le_one`,
  `Metric.boundedMetricSpace_isBounded_univ`,
  `Metric.boundedMetricSpace_isBounded_univ_and_not_isVonNBounded`,
  `boundedMetricSpace_real_univ_isBounded_not_isVonNBounded`: norm-boundedness equivalence on
  normed spaces versus failure of metric-boundedness equivalence under topologically compatible
  bounded metrics.
- `IsRelativelyCompact`, `IsPrecompact`, `isPrecompact_iff_totallyBounded`,
  `isPrecompact_iff_subset_finite_iUnion_nhds_zero`, `IsRelativelyCompact.isPrecompact`,
  `isRelativelyCompact_iff_isPrecompact_of_completeSpace`,
  `isRelativelyCompact_iff_isPrecompact_of_quasiComplete`, `IsPrecompact.isVonNBounded`,
  `IsRelativelyCompact.isVonNBounded`: relatively compact and pre-compact sets, completion vs
  total-boundedness equivalence, completeness and quasi-completeness criteria, and von Neumann
  boundedness.
- `isVonNBounded_and_not_isPrecompact_closedUnitBall`, `not_finiteDimensional_lp_two`,
  `closedUnitBall_lp_two_bounded_not_precompact`: closed unit balls in infinite-dimensional normed
  and Hilbert spaces are von Neumann bounded yet neither relatively compact nor pre-compact.

## Source correspondence

- Classical topological vector space theory (Bourbaki, *Topological Vector Spaces*, Ch. I & III;
  Schaefer, *Topological Vector Spaces*, Ch. I, §5 & Ch. IV; Trèves, *Topological Vector Spaces,
  Distributions and Kernels*, Ch. 6 & Ch. 14):
  - Neighborhood-absorption, sequential null-scalar, generating-seminorm, and Mackey weak-topology
    characterizations of von Neumann bounded sets:
    `Bornology.isVonNBounded_iff_forall_nhds_exists_ne_zero_smul_subset`,
    `Bornology.isVonNBounded_iff_forall_nhds_exists_ne_zero_subset_smul`,
    `Bornology.isVonNBounded_iff_forall_nhds_exists_subset_smul`,
    `Bornology.isVonNBounded_iff_forall_seq_smul_tendsto_zero`,
    `Seminorm.isBounded_image_iff_bddAbove`,
    `WithSeminorms.isVonNBounded_iff_seminorm_isBounded`, `WithSeminorms.isVonNBounded_tfae`,
    `Bornology.isVonNBounded_iff_forall_continuous_seminorm_isBounded`,
    `Bornology.isVonNBounded_locallyConvex_tfae`.
  - Normed-space coincidence (`NormedSpace.isVonNBounded_iff`, `NormedSpace.isVonNBounded_tfae`)
    and non-invariance of metric boundedness under compatible bounded metrics
    $d'(x, y) = \|x - y\| / (1 + \|x - y\|)$: `not_isVonNBounded_univ_of_nontrivial`,
    `Metric.boundedMetricSpace`, `Metric.boundedMetricSpace_dist_apply`,
    `Metric.boundedMetricSpace_normed_dist_apply`, `Metric.boundedMetricSpace_toUniformSpace`,
    `Metric.boundedMetricSpace_toTopologicalSpace`, `Metric.boundedMetricSpace_dist_lt_one`,
    `Metric.boundedMetricSpace_diam_univ_le_one`, `Metric.boundedMetricSpace_isBounded_univ`,
    `Metric.boundedMetricSpace_isBounded_univ_and_not_isVonNBounded`,
    `boundedMetricSpace_real_univ_isBounded_not_isVonNBounded`.
  - Relatively compact and pre-compact sets, completion characterization (Trèves, Proposition 6.9),
    quasi-complete equivalence, boundedness of pre-compact sets, and infinite-dimensional Hilbert
    unit-ball counterexample: `IsRelativelyCompact`, `isRelativelyCompact_def`,
    `isRelativelyCompact_iff`, `isRelativelyCompact_empty`, `IsRelativelyCompact.subset`,
    `IsRelativelyCompact.union`, `IsRelativelyCompact.closure`, `IsCompact.isRelativelyCompact`,
    `IsPrecompact`, `isPrecompact_def`, `isPrecompact_iff`,
    `isPrecompact_iff_isRelativelyCompact_image`, `isPrecompact_iff_totallyBounded`,
    `isPrecompact_empty`, `IsPrecompact.subset`, `IsPrecompact.union`, `IsPrecompact.closure`,
    `IsPrecompact.image_of_uniformContinuous`, `isPrecompact_iff_subset_finite_iUnion_nhds_zero`,
    `IsRelativelyCompact.isPrecompact`, `isRelativelyCompact_iff_isPrecompact_of_completeSpace`,
    `isRelativelyCompact_iff_isPrecompact_of_quasiComplete`, `IsPrecompact.isVonNBounded`,
    `IsRelativelyCompact.isVonNBounded`, `isVonNBounded_and_not_isPrecompact_closedUnitBall`,
    `not_finiteDimensional_lp_two`, `closedUnitBall_lp_two_bounded_not_precompact`.
-/

@[expose] public section

open Bornology Filter Set Topology UniformSpace
open scoped ComplexOrder Pointwise Uniformity

/-! ### 1. Characterizations of von Neumann bounded sets -/

namespace Bornology

section ContinuousSMul

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [ContinuousSMul 𝕜 E]

/-- In a topological module with continuous scalar multiplication over a nontrivially normed field,
a subset $A \subseteq E$ is von Neumann bounded if and only if every neighborhood $U$ of $0$
contains $c \cdot A$ for some nonzero scalar $c \neq 0$. -/
theorem isVonNBounded_iff_forall_nhds_exists_ne_zero_smul_subset {A : Set E} :
    IsVonNBounded 𝕜 A ↔ ∀ U ∈ 𝓝 (0 : E), ∃ c : 𝕜, c ≠ 0 ∧ c • A ⊆ U := by
  constructor
  · intro hA U hU
    obtain ⟨μ, hμU, hμ⟩ := ((hA hU).and (eventually_ne_cobounded 0)).exists
    exact ⟨μ⁻¹, inv_ne_zero hμ, (smul_set_subset_iff₀ (inv_ne_zero hμ)).mpr (by simpa using hμU)⟩
  · intro h
    rw [(nhds_basis_balanced 𝕜 E).isVonNBounded_iff]
    rintro V ⟨hV_nhds, hV_bal⟩
    obtain ⟨c, hc, hcA⟩ := h V hV_nhds
    refine Absorbs.of_norm ⟨‖c⁻¹‖, fun a ha ↦ ?_⟩
    have hc_inv_pos : 0 < ‖c⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hc)
    have ha_pos : 0 < ‖a‖ := hc_inv_pos.trans_le ha
    have ha_ne : a ≠ 0 := norm_pos_iff.mp ha_pos
    rw [subset_smul_set_iff₀ ha_ne]
    calc
      a⁻¹ • A = (a⁻¹ * c⁻¹) • (c • A) := by
        rw [mul_smul, inv_smul_smul₀ hc]
      _ ⊆ (a⁻¹ * c⁻¹) • V := smul_set_mono hcA
      _ ⊆ V := by
        refine hV_bal (a⁻¹ * c⁻¹) ?_
        rw [norm_mul, norm_inv, ← div_eq_inv_mul, div_le_one ha_pos]
        exact ha

/-- In a topological module with continuous scalar multiplication over a nontrivially normed field,
a subset $A \subseteq E$ is von Neumann bounded if and only if every neighborhood $U$ of $0$ admits
a nonzero scalar $\mu \neq 0$ with $A \subseteq \mu \cdot U$. -/
theorem isVonNBounded_iff_forall_nhds_exists_ne_zero_subset_smul {A : Set E} :
    IsVonNBounded 𝕜 A ↔ ∀ U ∈ 𝓝 (0 : E), ∃ μ : 𝕜, μ ≠ 0 ∧ A ⊆ μ • U := by
  rw [isVonNBounded_iff_forall_nhds_exists_ne_zero_smul_subset]
  refine forall₂_congr fun U _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c, hc, hcA⟩
    exact ⟨c⁻¹, inv_ne_zero hc, (smul_set_subset_iff₀ hc).mp hcA⟩
  · rintro ⟨μ, hμ, hμA⟩
    exact ⟨μ⁻¹, inv_ne_zero hμ, (smul_set_subset_iff₀ (inv_ne_zero hμ)).mpr (by simpa using hμA)⟩

/-- In a topological module with continuous scalar multiplication over a nontrivially normed field,
a subset $A \subseteq E$ is von Neumann bounded if and only if every neighborhood $U$ of $0$ admits
a scalar $\mu \in \mathbb{K}$ with $A \subseteq \mu \cdot U$. -/
theorem isVonNBounded_iff_forall_nhds_exists_subset_smul {A : Set E} :
    IsVonNBounded 𝕜 A ↔ ∀ U ∈ 𝓝 (0 : E), ∃ μ : 𝕜, A ⊆ μ • U := by
  rw [isVonNBounded_iff_forall_nhds_exists_ne_zero_subset_smul]
  refine forall₂_congr fun U hU ↦ ⟨fun ⟨μ, _, hμA⟩ ↦ ⟨μ, hμA⟩, ?_⟩
  rintro ⟨μ, hμA⟩
  rcases eq_or_ne μ 0 with rfl | hμ
  · have h0U : (0 : E) ∈ U := mem_of_mem_nhds hU
    have hA0 : A ⊆ {(0 : E)} := hμA.trans_eq (zero_smul_set ⟨0, h0U⟩)
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    exact hA0.trans (singleton_subset_iff.mpr h0U)
  · exact ⟨μ, hμ, hμA⟩

/-- Sequential null-scalar characterization of von Neumann boundedness: over a nontrivially normed
field $\mathbb{K}$, a subset $B \subseteq E$ is von Neumann bounded if and only if for every
sequence $b \colon \mathbb{N} \to E$ in $B$ and every scalar sequence $c \colon \mathbb{N} \to
\mathbb{K}$ tending to $0$, the product sequence $k \mapsto c_k \cdot b_k$ tends to $0$ in $E$. -/
theorem isVonNBounded_iff_forall_seq_smul_tendsto_zero {B : Set E} :
    IsVonNBounded 𝕜 B ↔
      ∀ (b : ℕ → E) (c : ℕ → 𝕜), (∀ k, b k ∈ B) →
        Tendsto c atTop (𝓝 0) → Tendsto (fun k ↦ c k • b k) atTop (𝓝 0) := by
  constructor
  · intro hB b c hb hc
    exact hB.smul_tendsto_zero (Eventually.of_forall hb) hc
  · intro h
    obtain ⟨ε, hε⟩ := exists_seq_tendsto (𝓝[≠] (0 : 𝕜))
    exact (isVonNBounded_iff_smul_tendsto_zero hε).mpr fun b hb ↦
      h b ε hb (hε.mono_right nhdsWithin_le_nhds)

end ContinuousSMul

end Bornology

/-- For any seminorm $p$ on $E$ and subset $B \subseteq E$, the image $p(B) \subseteq \mathbb{R}$
is metric-bounded if and only if it is bounded above in $\mathbb{R}$. -/
theorem Seminorm.isBounded_image_iff_bddAbove {𝕜 E : Type*} [SeminormedRing 𝕜]
    [AddGroup E] [SMul 𝕜 E] (p : Seminorm 𝕜 E) {B : Set E} :
    Bornology.IsBounded (p '' B) ↔ BddAbove (p '' B) := by
  rw [isBounded_iff_bddBelow_bddAbove]
  exact and_iff_right ⟨0, forall_mem_image.mpr fun x _ ↦ apply_nonneg p x⟩

namespace WithSeminorms

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- When the topology of $E$ is generated by a seminorm family $p$, a subset $B \subseteq E$ is
von Neumann bounded over $\mathbb{K}$ if and only if $p_i(B) \subseteq \mathbb{R}$ is bounded for
every index $i$. -/
theorem isVonNBounded_iff_seminorm_isBounded {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p)
    {B : Set E} :
    IsVonNBounded 𝕜 B ↔ ∀ i : ι, IsBounded (p i '' B) := by
  rw [hp.isVonNBounded_iff_seminorm_bddAbove]
  exact forall_congr' fun i ↦ ((p i).isBounded_image_iff_bddAbove).symm

/-- Equivalent characterizations of von Neumann boundedness for a subset $B \subseteq E$ when the
topology of $E$ is generated by a seminorm family $p$:
1. $B$ is von Neumann bounded over $\mathbb{K}$;
2. for every $i$, $p_i(B) \subseteq \mathbb{R}$ is metric-bounded;
3. for every $i$, $p_i(B) \subseteq \mathbb{R}$ is bounded above;
4. for every sequence $b$ in $B$ and scalar sequence $c \to 0$, $c_k \cdot b_k \to 0$. -/
theorem isVonNBounded_tfae {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) (B : Set E) :
    List.TFAE
      [ IsVonNBounded 𝕜 B,
        ∀ i : ι, IsBounded (p i '' B),
        ∀ i : ι, BddAbove (p i '' B),
        ∀ (b : ℕ → E) (c : ℕ → 𝕜), (∀ k, b k ∈ B) →
          Tendsto c atTop (𝓝 0) → Tendsto (fun k ↦ c k • b k) atTop (𝓝 0) ] := by
  have : ContinuousSMul 𝕜 E := hp.continuousSMul
  tfae_have 1 ↔ 2 := hp.isVonNBounded_iff_seminorm_isBounded
  tfae_have 1 ↔ 3 := hp.isVonNBounded_iff_seminorm_bddAbove
  tfae_have 1 ↔ 4 := Bornology.isVonNBounded_iff_forall_seq_smul_tendsto_zero
  tfae_finish

end WithSeminorms

namespace Bornology

section LocallyConvex

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]

/-- In a locally convex topological vector space $E$ over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$, a subset $B \subseteq E$ is von Neumann bounded if and only if $p(B) \subseteq
\mathbb{R}$ is bounded for every continuous $\mathbb{K}$-seminorm $p$ on $E$. -/
theorem isVonNBounded_iff_forall_continuous_seminorm_isBounded {B : Set E} :
    IsVonNBounded 𝕜 B ↔ ∀ p : Seminorm 𝕜 E, Continuous p → IsBounded (p '' B) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  rw [(PolynormableSpace.withSeminorms 𝕜 E).isVonNBounded_iff_seminorm_isBounded]
  exact Subtype.forall

/-- Equivalent characterizations of von Neumann boundedness in a locally convex topological vector
space $E$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$:
1. $B$ is von Neumann bounded over $\mathbb{K}$ in $E$;
2. $p(B) \subseteq \mathbb{R}$ is bounded for every continuous $\mathbb{K}$-seminorm $p$ on $E$;
3. $c_k \cdot b_k \to 0$ for every sequence $b$ in $B$ and scalar sequence $c \to 0$;
4. $\ell(B) \subseteq \mathbb{K}$ is bounded for every continuous linear functional $\ell \in E'$;
5. the image of $B$ in $(E, \sigma(E, E'))$ is von Neumann bounded over $\mathbb{K}$. -/
theorem isVonNBounded_locallyConvex_tfae (B : Set E) :
    List.TFAE
      [ IsVonNBounded 𝕜 B,
        ∀ p : Seminorm 𝕜 E, Continuous p → IsBounded (p '' B),
        ∀ (b : ℕ → E) (c : ℕ → 𝕜), (∀ k, b k ∈ B) →
          Tendsto c atTop (𝓝 0) → Tendsto (fun k ↦ c k • b k) atTop (𝓝 0),
        ∀ ℓ : StrongDual 𝕜 E, IsBounded (ℓ '' B),
        IsVonNBounded 𝕜 (toWeakSpace 𝕜 E '' B) ] := by
  tfae_have 1 ↔ 2 := isVonNBounded_iff_forall_continuous_seminorm_isBounded
  tfae_have 1 ↔ 3 := isVonNBounded_iff_forall_seq_smul_tendsto_zero
  tfae_have 1 ↔ 4 := isVonNBounded_iff_forall_strongDual_isBounded
  tfae_have 1 ↔ 5 := isVonNBounded_iff_isVonNBounded_toWeakSpace
  tfae_finish

end LocallyConvex

end Bornology

/-! ### 2. Metric-boundedness versus von Neumann boundedness -/

/-- In a seminormed module over a nontrivially normed field $\mathbb{K}$, von Neumann boundedness,
metric boundedness, uniform norm boundedness, and the null-scalar sequential criterion are all
equivalent. -/
theorem NormedSpace.isVonNBounded_tfae (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (B : Set E) :
    List.TFAE
      [ IsVonNBounded 𝕜 B,
        IsBounded B,
        ∃ C : ℝ, ∀ x ∈ B, ‖x‖ ≤ C,
        ∀ (b : ℕ → E) (c : ℕ → 𝕜), (∀ k, b k ∈ B) →
          Tendsto c atTop (𝓝 0) → Tendsto (fun k ↦ c k • b k) atTop (𝓝 0) ] := by
  tfae_have 1 ↔ 2 := NormedSpace.isVonNBounded_iff 𝕜
  tfae_have 2 ↔ 3 := isBounded_iff_forall_norm_le
  tfae_have 1 ↔ 4 := Bornology.isVonNBounded_iff_forall_seq_smul_tendsto_zero
  tfae_finish

/-- In any nontrivial $T_1$ topological vector space over a nontrivially normed field
$\mathbb{K}$ (in particular, any nontrivial normed space over $\mathbb{K}$), the whole space
`Set.univ` is not von Neumann bounded. -/
theorem not_isVonNBounded_univ_of_nontrivial {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T1Space E] [Nontrivial E] :
    ¬ IsVonNBounded 𝕜 (univ : Set E) := by
  intro huniv
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hU : ({x}ᶜ : Set E) ∈ 𝓝 (0 : E) := isOpen_compl_singleton.mem_nhds hx.symm
  obtain ⟨c, hcU, hc⟩ := ((huniv hU).and (eventually_ne_cobounded 0)).exists
  have hcx : c • x ∈ c • ({x}ᶜ : Set E) := hcU (mem_univ _)
  exact ((smul_mem_smul_set_iff₀ hc ({x}ᶜ : Set E) x).mp hcx) (mem_singleton x)

section BoundedMetric

/-- The standard bounded metric $d'(x, y) = d(x, y) / (1 + d(x, y))$ on any metric space $X$,
packaged via `MetricSpace.replaceUniformity` so that its induced `UniformSpace X` and
`TopologicalSpace X` coincide definitionally with the original ones on $X$. -/
@[instance_reducible]
noncomputable def Metric.boundedMetricSpace (X : Type*) [m : MetricSpace X] : MetricSpace X :=
  let d : X → X → ℝ := @dist X m.toDist
  let dr : X → X → ℝ := fun x y ↦ d x y / (1 + d x y)
  let raw : MetricSpace X :=
    { dist := dr
      dist_self x := by simp [dr, d]
      dist_comm x y := by simp only [dr, d, dist_comm]
      dist_triangle x y z := by
        have hmono : d x z / (1 + d x z) ≤
            (d x y + d y z) / (1 + (d x y + d y z)) := by
          have h1 : 0 < 1 + d x z := by positivity
          have h2 : 0 < 1 + (d x y + d y z) := by positivity
          rw [div_le_div_iff₀ h1 h2]
          have htri : d x z ≤ d x y + d y z := dist_triangle x y z
          have hxz : 0 ≤ d x z := dist_nonneg
          nlinarith
        refine hmono.trans ?_
        rw [add_div]
        have hxy : 0 ≤ d x y := dist_nonneg
        have hyz : 0 ≤ d y z := dist_nonneg
        exact add_le_add
          (div_le_div_of_nonneg_left hxy (by positivity) (by linarith))
          (div_le_div_of_nonneg_left hyz (by positivity) (by linarith))
      eq_of_dist_eq_zero {x y} h := by
        have hpos : (1 : ℝ) + d x y ≠ 0 := by positivity
        exact eq_of_dist_eq_zero ((div_eq_zero_iff.mp h).resolve_right hpos) }
  have hunif : @uniformity X m.toUniformSpace = @uniformity X raw.toUniformSpace := by
    refine (@Metric.uniformity_basis_dist X m.toPseudoMetricSpace).ext
      (@Metric.uniformity_basis_dist X raw.toPseudoMetricSpace)
      (fun ε hε ↦ ⟨ε / (1 + ε), div_pos hε (by positivity), fun ⟨x, y⟩ hp ↦ ?_⟩)
      (fun ε hε ↦ ⟨ε, hε, fun ⟨x, y⟩ hp ↦ ?_⟩)
    · change d x y / (1 + d x y) < ε / (1 + ε) at hp
      have hxy : 0 ≤ d x y := @dist_nonneg X m.toPseudoMetricSpace x y
      have h1 : 0 < 1 + d x y := by linarith
      have h2 : 0 < 1 + ε := by positivity
      rw [div_lt_div_iff₀ h1 h2] at hp
      change d x y < ε
      linarith
    · change d x y < ε at hp
      change d x y / (1 + d x y) < ε
      have hxy : 0 ≤ d x y := @dist_nonneg X m.toPseudoMetricSpace x y
      have hle : d x y / (1 + d x y) ≤ d x y :=
        div_le_self hxy (le_add_of_nonneg_right hxy)
      exact hle.trans_lt hp
  @MetricSpace.replaceUniformity X m.toUniformSpace raw hunif

/-- Pointwise formula for the distance in `Metric.boundedMetricSpace X`. -/
@[simp, grind =]
theorem Metric.boundedMetricSpace_dist_apply {X : Type*} [MetricSpace X] (x y : X) :
    @dist X (Metric.boundedMetricSpace X).toDist x y = dist x y / (1 + dist x y) := rfl

/-- On a normed group $E$, the bounded compatible metric `Metric.boundedMetricSpace E` is given by
$d'(x, y) = \|x - y\| / (1 + \|x - y\|)$. -/
theorem Metric.boundedMetricSpace_normed_dist_apply {E : Type*} [NormedAddCommGroup E] (x y : E) :
    @dist E (Metric.boundedMetricSpace E).toDist x y = ‖x - y‖ / (1 + ‖x - y‖) := by
  rw [Metric.boundedMetricSpace_dist_apply, dist_eq_norm]

/-- `Metric.boundedMetricSpace X` induces the exact same `UniformSpace` structure as $X$. -/
theorem Metric.boundedMetricSpace_toUniformSpace (X : Type*) [m : MetricSpace X] :
    (Metric.boundedMetricSpace X).toUniformSpace = m.toUniformSpace :=
  rfl

/-- `Metric.boundedMetricSpace X` induces the exact same topology as $X$. -/
theorem Metric.boundedMetricSpace_toTopologicalSpace (X : Type*) [m : MetricSpace X] :
    (Metric.boundedMetricSpace X).toUniformSpace.toTopologicalSpace =
      m.toUniformSpace.toTopologicalSpace :=
  rfl

/-- Every pairwise distance under `Metric.boundedMetricSpace X` is strictly less than $1$. -/
theorem Metric.boundedMetricSpace_dist_lt_one {X : Type*} [MetricSpace X] (x y : X) :
    @dist X (Metric.boundedMetricSpace X).toDist x y < 1 := by
  rw [Metric.boundedMetricSpace_dist_apply, div_lt_one (by positivity)]
  linarith

/-- Under `Metric.boundedMetricSpace X`, the whole space `Set.univ` has metric diameter at most
$1$. -/
theorem Metric.boundedMetricSpace_diam_univ_le_one (X : Type*) [MetricSpace X] :
    @Metric.diam X (Metric.boundedMetricSpace X).toPseudoMetricSpace (univ : Set X) ≤ 1 := by
  refine @Metric.diam_le_of_forall_dist_le X univ (Metric.boundedMetricSpace X).toPseudoMetricSpace
    1 zero_le_one fun x _ y _ ↦ ?_
  exact (Metric.boundedMetricSpace_dist_lt_one x y).le

/-- Under `Metric.boundedMetricSpace X`, the whole space `Set.univ` is metric-bounded. -/
theorem Metric.boundedMetricSpace_isBounded_univ (X : Type*) [MetricSpace X] :
    @IsBounded X (Metric.boundedMetricSpace X).toBornology (univ : Set X) := by
  rw [@Metric.isBounded_iff X (Metric.boundedMetricSpace X).toPseudoMetricSpace]
  refine ⟨1, fun x _ y _ ↦ ?_⟩
  exact (Metric.boundedMetricSpace_dist_lt_one x y).le

/-- For any nontrivial normed space $E$ over a nontrivially normed field $\mathbb{K}$, the
compatible metric `Metric.boundedMetricSpace E` ($d'(x, y) = \|x - y\| / (1 + \|x - y\|)$) induces
the original topology of $E$ and makes `Set.univ : Set E` metric-bounded of diameter at most $1$,
whereas `Set.univ` is not von Neumann bounded over $\mathbb{K}$. -/
theorem Metric.boundedMetricSpace_isBounded_univ_and_not_isVonNBounded (𝕜 E : Type*)
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] :
    (Metric.boundedMetricSpace E).toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace E) ∧
      (∀ x y : E, @dist E (Metric.boundedMetricSpace E).toDist x y = ‖x - y‖ / (1 + ‖x - y‖)) ∧
      @Metric.diam E (Metric.boundedMetricSpace E).toPseudoMetricSpace (univ : Set E) ≤ 1 ∧
      @IsBounded E (Metric.boundedMetricSpace E).toBornology (univ : Set E) ∧
      ¬ IsVonNBounded 𝕜 (univ : Set E) :=
  ⟨Metric.boundedMetricSpace_toTopologicalSpace E, Metric.boundedMetricSpace_normed_dist_apply,
    Metric.boundedMetricSpace_diam_univ_le_one E, Metric.boundedMetricSpace_isBounded_univ E,
    not_isVonNBounded_univ_of_nontrivial⟩

/-- Concrete witness on $\mathbb{R}$: under the topologically compatible metric
$d'(x, y) = \|x - y\| / (1 + \|x - y\|)$, the whole real line $\mathbb{R}$ has diameter at most $1$
and is metric-bounded, whereas $\mathbb{R}$ is not von Neumann bounded over $\mathbb{R}$. -/
theorem boundedMetricSpace_real_univ_isBounded_not_isVonNBounded :
    (Metric.boundedMetricSpace ℝ).toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace ℝ) ∧
      (∀ x y : ℝ, @dist ℝ (Metric.boundedMetricSpace ℝ).toDist x y = ‖x - y‖ / (1 + ‖x - y‖)) ∧
      @Metric.diam ℝ (Metric.boundedMetricSpace ℝ).toPseudoMetricSpace (univ : Set ℝ) ≤ 1 ∧
      @IsBounded ℝ (Metric.boundedMetricSpace ℝ).toBornology (univ : Set ℝ) ∧
      ¬ IsVonNBounded ℝ (univ : Set ℝ) :=
  Metric.boundedMetricSpace_isBounded_univ_and_not_isVonNBounded ℝ ℝ

end BoundedMetric

/-! ### 3. Relatively compact and pre-compact sets -/

section RelativelyCompact

/-- A subset $s$ of a topological space $X$ is **relatively compact** (`IsRelativelyCompact s`) if
its closure $\overline{s}$ in $X$ is compact. -/
def IsRelativelyCompact {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  IsCompact (closure s)

/-- Definitional unfolding of `IsRelativelyCompact`. -/
theorem isRelativelyCompact_def {X : Type*} [TopologicalSpace X] (s : Set X) :
    IsRelativelyCompact s = IsCompact (closure s) := rfl

/-- Characterization of `IsRelativelyCompact` via compactness of `closure s`. -/
@[simp, grind =]
theorem isRelativelyCompact_iff {X : Type*} [TopologicalSpace X] {s : Set X} :
    IsRelativelyCompact s ↔ IsCompact (closure s) := Iff.rfl

/-- The empty set in any topological space is relatively compact. -/
theorem isRelativelyCompact_empty {X : Type*} [TopologicalSpace X] :
    IsRelativelyCompact (∅ : Set X) := by
  simp [IsRelativelyCompact]

/-- Any subset of a relatively compact set in a topological space is relatively compact. -/
theorem IsRelativelyCompact.subset {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hst : s ⊆ t) (ht : IsRelativelyCompact t) : IsRelativelyCompact s :=
  ht.of_isClosed_subset isClosed_closure (closure_mono hst)

/-- The union of two relatively compact subsets of a topological space is relatively compact. -/
theorem IsRelativelyCompact.union {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsRelativelyCompact s) (ht : IsRelativelyCompact t) :
    IsRelativelyCompact (s ∪ t) := by
  rw [isRelativelyCompact_iff, closure_union]
  exact IsCompact.union hs ht

/-- The closure of a relatively compact set is relatively compact. -/
theorem IsRelativelyCompact.closure {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsRelativelyCompact s) : IsRelativelyCompact (closure s) := by
  simpa [IsRelativelyCompact] using hs

/-- In an $R_1$ topological space (in particular any regular, Hausdorff, or uniform space), every
compact set is relatively compact. -/
theorem IsCompact.isRelativelyCompact {X : Type*} [TopologicalSpace X] [R1Space X] {s : Set X}
    (hs : IsCompact s) : IsRelativelyCompact s :=
  hs.closure

end RelativelyCompact

section Precompact

/-- A subset $s$ of a uniform space $X$ is **pre-compact** (`IsPrecompact s`) if the closure of its
canonical image in the separated uniform completion `UniformSpace.Completion X` is compact. -/
def IsPrecompact {X : Type*} [UniformSpace X] (s : Set X) : Prop :=
  IsCompact (closure (((↑) : X → UniformSpace.Completion X) '' s))

/-- Definitional unfolding of `IsPrecompact`. -/
theorem isPrecompact_def {X : Type*} [UniformSpace X] (s : Set X) :
    IsPrecompact s = IsCompact (closure (((↑) : X → UniformSpace.Completion X) '' s)) := rfl

/-- Characterization of `IsPrecompact` via compactness of the closure in
`UniformSpace.Completion X`. -/
@[simp, grind =]
theorem isPrecompact_iff {X : Type*} [UniformSpace X] {s : Set X} :
    IsPrecompact s ↔ IsCompact (closure (((↑) : X → UniformSpace.Completion X) '' s)) := Iff.rfl

/-- A subset $s \subseteq X$ is pre-compact if and only if its canonical image in
`UniformSpace.Completion X` is relatively compact. -/
theorem isPrecompact_iff_isRelativelyCompact_image {X : Type*} [UniformSpace X] {s : Set X} :
    IsPrecompact s ↔ IsRelativelyCompact (((↑) : X → UniformSpace.Completion X) '' s) := Iff.rfl

/-- A subset $s$ of a uniform space $X$ is pre-compact (its closure in the separated uniform
completion `UniformSpace.Completion X` is compact) if and only if $s$ is totally bounded in $X$. -/
theorem isPrecompact_iff_totallyBounded {X : Type*} [UniformSpace X] {s : Set X} :
    IsPrecompact s ↔ TotallyBounded s := by
  rw [isPrecompact_iff,
    ← totallyBounded_image_iff (UniformSpace.Completion.isUniformInducing_coe X)]
  exact ⟨fun hs ↦ hs.totallyBounded.subset subset_closure,
    fun hs ↦ hs.closure.isCompact_of_isClosed isClosed_closure⟩

/-- The empty subset of any uniform space is pre-compact. -/
theorem isPrecompact_empty {X : Type*} [UniformSpace X] : IsPrecompact (∅ : Set X) :=
  isPrecompact_iff_totallyBounded.mpr totallyBounded_empty

/-- Any subset of a pre-compact set in a uniform space is pre-compact. -/
theorem IsPrecompact.subset {X : Type*} [UniformSpace X] {s t : Set X}
    (hst : s ⊆ t) (ht : IsPrecompact t) : IsPrecompact s :=
  ht.of_isClosed_subset isClosed_closure (closure_mono (image_mono hst))

/-- The union of two pre-compact subsets of a uniform space is pre-compact. -/
theorem IsPrecompact.union {X : Type*} [UniformSpace X] {s t : Set X}
    (hs : IsPrecompact s) (ht : IsPrecompact t) : IsPrecompact (s ∪ t) := by
  rw [isPrecompact_iff, image_union, closure_union]
  exact IsCompact.union hs ht

/-- The closure of a pre-compact subset of a uniform space is pre-compact. -/
theorem IsPrecompact.closure {X : Type*} [UniformSpace X] {s : Set X}
    (hs : IsPrecompact s) : IsPrecompact (closure s) :=
  isPrecompact_iff_totallyBounded.mpr (isPrecompact_iff_totallyBounded.mp hs).closure

/-- The image of a pre-compact set under a uniformly continuous map is pre-compact. -/
theorem IsPrecompact.image_of_uniformContinuous {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {f : X → Y} {s : Set X} (hs : IsPrecompact s) (hf : UniformContinuous f) :
    IsPrecompact (f '' s) :=
  isPrecompact_iff_totallyBounded.mpr ((isPrecompact_iff_totallyBounded.mp hs).image hf)

/-- In a uniform additive group $E$, a subset $A \subseteq E$ is pre-compact if and only if for
every $0$-neighborhood $V \in \mathcal{N}(0)$ there exists a finite set $t \subseteq E$ such that
$A \subseteq \bigcup_{y \in t} (y + V)$. -/
theorem isPrecompact_iff_subset_finite_iUnion_nhds_zero {E : Type*} [AddCommGroup E]
    [UniformSpace E] [IsUniformAddGroup E] {A : Set E} :
    IsPrecompact A ↔ ∀ V ∈ 𝓝 (0 : E), ∃ t : Set E, t.Finite ∧ A ⊆ ⋃ y ∈ t, y +ᵥ V :=
  isPrecompact_iff_totallyBounded.trans totallyBounded_iff_subset_finite_iUnion_nhds_zero

/-- Every relatively compact subset of a uniform space is pre-compact. -/
theorem IsRelativelyCompact.isPrecompact {X : Type*} [UniformSpace X] {s : Set X}
    (hs : IsRelativelyCompact s) : IsPrecompact s :=
  isPrecompact_iff_totallyBounded.mpr (hs.totallyBounded.subset subset_closure)

/-- In a complete uniform space, a subset is relatively compact if and only if it is
pre-compact. -/
theorem isRelativelyCompact_iff_isPrecompact_of_completeSpace {X : Type*} [UniformSpace X]
    [CompleteSpace X] {s : Set X} :
    IsRelativelyCompact s ↔ IsPrecompact s :=
  ⟨IsRelativelyCompact.isPrecompact, fun hs ↦
    (isPrecompact_iff_totallyBounded.mp hs).closure.isCompact_of_isClosed isClosed_closure⟩

/-- In a quasi-complete uniform topological vector space over a normed field $\mathbb{K}$, a subset
is relatively compact if and only if it is pre-compact. -/
theorem isRelativelyCompact_iff_isPrecompact_of_quasiComplete {𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [QuasiCompleteSpace 𝕜 E] {s : Set E} :
    IsRelativelyCompact s ↔ IsPrecompact s :=
  ⟨IsRelativelyCompact.isPrecompact, fun hs ↦
    isCompact_closure_of_totallyBounded_quasiComplete (𝕜 := 𝕜)
      (isPrecompact_iff_totallyBounded.mp hs)⟩

/-- Every pre-compact subset of a uniform topological vector space over a normed field $\mathbb{K}$
is von Neumann bounded over $\mathbb{K}$. -/
theorem IsPrecompact.isVonNBounded (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] {s : Set E}
    (hs : IsPrecompact s) : IsVonNBounded 𝕜 s :=
  (isPrecompact_iff_totallyBounded.mp hs).isVonNBounded 𝕜

/-- Every relatively compact subset of a topological vector space over a normed field $\mathbb{K}$
is von Neumann bounded over $\mathbb{K}$. -/
theorem IsRelativelyCompact.isVonNBounded (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] {s : Set E}
    (hs : IsRelativelyCompact s) : IsVonNBounded 𝕜 s :=
  (IsCompact.isVonNBounded 𝕜 hs).subset subset_closure

end Precompact

/-! ### 4. Infinite-dimensional unit-ball counterexample -/

section UnitBallCounterexample

/-- In any infinite-dimensional normed space $E$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$
(in particular, any infinite-dimensional Banach or Hilbert space), the closed unit ball
`Metric.closedBall (0 : E) 1` is von Neumann bounded over $\mathbb{K}$ yet neither relatively
compact, pre-compact, nor totally bounded. -/
theorem isVonNBounded_and_not_isPrecompact_closedUnitBall {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (h_inf : ¬ FiniteDimensional 𝕜 E) :
    IsVonNBounded 𝕜 (Metric.closedBall (0 : E) 1) ∧
      ¬ IsRelativelyCompact (Metric.closedBall (0 : E) 1) ∧
      ¬ IsPrecompact (Metric.closedBall (0 : E) 1) ∧
      ¬ TotallyBounded (Metric.closedBall (0 : E) 1) := by
  have hnot_tb : ¬ TotallyBounded (Metric.closedBall (0 : E) 1) := fun htb ↦
    h_inf (FiniteDimensional.of_totallyBounded_nhds_zero 𝕜
      (Metric.closedBall_mem_nhds (0 : E) one_pos) htb)
  have hnot_pre : ¬ IsPrecompact (Metric.closedBall (0 : E) 1) := fun hpre ↦
    hnot_tb (isPrecompact_iff_totallyBounded.mp hpre)
  have hnot_rel : ¬ IsRelativelyCompact (Metric.closedBall (0 : E) 1) := fun hrel ↦
    hnot_pre hrel.isPrecompact
  exact ⟨NormedSpace.isVonNBounded_closedBall 𝕜 E 1, hnot_rel, hnot_pre, hnot_tb⟩

/-- The canonical Hilbert sequence space $\ell^2(\mathbb{N}, \mathbb{K})$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is infinite-dimensional. -/
theorem not_finiteDimensional_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    ¬ FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  lp.not_finite

/-- Unconditional Hilbert-space counterexample: in the canonical infinite-dimensional Hilbert space
$\ell^2(\mathbb{N}, \mathbb{K})$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the closed unit
ball is von Neumann bounded over $\mathbb{K}$ yet neither relatively compact, pre-compact, nor
totally bounded. -/
theorem closedUnitBall_lp_two_bounded_not_precompact (𝕜 : Type*) [RCLike 𝕜] :
    IsVonNBounded 𝕜 (Metric.closedBall (0 : lp (fun _ : ℕ ↦ 𝕜) 2) 1) ∧
      ¬ IsRelativelyCompact (Metric.closedBall (0 : lp (fun _ : ℕ ↦ 𝕜) 2) 1) ∧
      ¬ IsPrecompact (Metric.closedBall (0 : lp (fun _ : ℕ ↦ 𝕜) 2) 1) ∧
      ¬ TotallyBounded (Metric.closedBall (0 : lp (fun _ : ℕ ↦ 𝕜) 2) 1) :=
  isVonNBounded_and_not_isPrecompact_closedUnitBall lp.not_finite

end UnitBallCounterexample
