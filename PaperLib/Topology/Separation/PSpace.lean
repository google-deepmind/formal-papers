module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Separation.CompletelyRegular

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Separation.GDelta

/-!
# $P$-Points, $P$-Spaces, and Gillman--Jerison's Theorem on Function Rings

This module develops real zero sets (`ContinuousMap.zeroSet`, `TopologicalSpace.zeroSets`),
$P$-points (`TopologicalSpace.IsPPoint`), $P$-spaces (`TopologicalSpace.IsPSpace`), and
pseudocompact spaces (`TopologicalSpace.IsPseudocompact`), establishes isolation criteria,
metrizable discreteness, Fort space witnesses (`OnePoint`), and the one-point Lindelöfication
(`TopologicalSpace.OnePointLindelof`), develops von Neumann regular semirings and rings
(`Ring.IsVonNeumannRegular`) with ring and zero-set $z$-ideals (`Ideal.IsZIdeal`,
`ContinuousMap.IsZeroSetZIdeal`), and proves Gillman--Jerison's eight-way theorem on completely
regular $P$-spaces and the finiteness of pseudocompact Tychonoff $P$-spaces and Tychonoff spaces
with von Neumann regular `X →ᵇ ℝ`.

## Main declarations

- `ContinuousMap.zeroSet`, `TopologicalSpace.zeroSets`: zero sets and the family $\mathcal{Z}(X)$.
- `TopologicalSpace.IsPPoint`, `TopologicalSpace.IsPSpace`, `TopologicalSpace.isPSpace_tfae`,
  `TopologicalSpace.isPPoint_iff_forall_zeroSet_mem_nhds`: $P$-points and $P$-spaces.
- `TopologicalSpace.isPSpace_iff_discreteTopology`, `Real.not_isPSpace`,
  `OnePoint.not_isPPoint_infty_of_infinite`, `TopologicalSpace.OnePointLindelof`,
  `TopologicalSpace.exists_t35Space_lindelof_isPSpace_not_discrete`,
  `TopologicalSpace.IsPseudocompact`: discreteness, Fort spaces, $L(D)$, and pseudocompactness.
- `Ring.IsVonNeumannRegular`, `Ideal.IsZIdeal`, `ContinuousMap.IsZeroSetZIdeal`,
  `Ring.isVonNeumannRegular_comm_tfae`, `ContinuousMap.instIsReduced`,
  `ContinuousMap.isZIdeal_iff_isZeroSetZIdeal`: von Neumann regular semirings/rings and $z$-ideal
  duality.
- `TopologicalSpace.isPSpace_tfae_of_completelyRegularSpace`,
  `TopologicalSpace.IsPSpace.finite_of_isPseudocompact`,
  `BoundedContinuousFunction.stoneCechContinuousMapRingEquiv`,
  `BoundedContinuousFunction.isVonNeumannRegular_iff_finite`: Gillman--Jerison's eight-way theorem,
  pseudocompact finiteness, Stone--Čech ring isomorphism, and bounded function ring finiteness.

## References

* Zhengmao He, Bin Zhao, *When do weakly first-countable spaces and the Scott topology of open
  set lattice become sober?*, arXiv:2503.12766 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped BoundedContinuousFunction OnePoint

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- The zero set $Z(f) := f^{-1}(\{0\})$ of a continuous map $f \in C(X, \mathbb{R})$. -/
@[expose] def zeroSet (f : C(X, ℝ)) : Set X := f ⁻¹' {0}

/-- Explicit preimage unfolding of `ContinuousMap.zeroSet`. -/
lemma zeroSet_def (f : C(X, ℝ)) : f.zeroSet = f ⁻¹' {0} := rfl

/-- Membership characterization for `ContinuousMap.zeroSet`: $x \in Z(f)$ iff $f(x) = 0$. -/
@[simp, grind =] theorem mem_zeroSet_iff {f : C(X, ℝ)} {x : X} : x ∈ f.zeroSet ↔ f x = 0 := Iff.rfl

/-- The zero set of a product $f \cdot g$ in $C(X, \mathbb{R})$ is the union $Z(f) \cup Z(g)$. -/
@[simp, grind =] theorem zeroSet_mul (f g : C(X, ℝ)) : (f * g).zeroSet = f.zeroSet ∪ g.zeroSet := by
  ext x; simp [mul_eq_zero]

/-- Every zero set $Z(f)$ of $f \in C(X, \mathbb{R})$ is closed in $X$. -/
theorem isClosed_zeroSet (f : C(X, ℝ)) : IsClosed f.zeroSet :=
  isClosed_singleton.preimage f.continuous

/-- Every zero set $Z(f)$ of $f \in C(X, \mathbb{R})$ is a $G_\delta$ subset of $X$. -/
theorem isGδ_zeroSet (f : C(X, ℝ)) : IsGδ f.zeroSet := by
  refine isGδ_iff_eq_iInter_nat.mpr ⟨fun n ↦ {y : X | |f y| < (1 : ℝ) / ((n : ℝ) + 1)},
    fun _ ↦ isOpen_lt f.continuous.abs continuous_const, Set.ext fun y ↦ ⟨fun hy ↦
      Set.mem_iInter.mpr fun n ↦ by change |f y| < _; rw [hy, abs_zero]; positivity, fun hy ↦ ?_⟩⟩
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hne)
  exact lt_irrefl _ ((Set.mem_iInter.mp hy n).trans hn)

end ContinuousMap

namespace TopologicalSpace

section PPointAndPSpace

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- The family $\mathcal{Z}(X) := \{Z(f) \mid f \in C(X, \mathbb{R})\}$ of all zero sets in $X$. -/
@[expose] def zeroSets : Set (Set X) := Set.range (ContinuousMap.zeroSet (X := X))

variable (X) in
/-- Explicit range unfolding of `TopologicalSpace.zeroSets`. -/
lemma zeroSets_def : zeroSets X = Set.range (ContinuousMap.zeroSet (X := X)) := rfl

/-- Membership characterization for `TopologicalSpace.zeroSets`. -/
@[grind =]
theorem mem_zeroSets_iff {Z : Set X} : Z ∈ zeroSets X ↔ ∃ f : C(X, ℝ), f.zeroSet = Z := Iff.rfl

/-- Every member of $\mathcal{Z}(X)$ is closed in $X$. -/
theorem isClosed_of_mem_zeroSets {Z : Set X} (hZ : Z ∈ zeroSets X) : IsClosed Z := by
  rcases hZ with ⟨f, rfl⟩; exact f.isClosed_zeroSet

/-- Every member of $\mathcal{Z}(X)$ is a $G_\delta$ subset of $X$. -/
theorem isGδ_of_mem_zeroSets {Z : Set X} (hZ : Z ∈ zeroSets X) : IsGδ Z := by
  rcases hZ with ⟨f, rfl⟩; exact f.isGδ_zeroSet

/-- A point $x \in X$ is a *$P$-point* if every countable intersection of neighborhoods of $x$
belongs to `𝓝 x`. -/
@[expose] def IsPPoint (x : X) : Prop :=
  ∀ S : ℕ → Set X, (∀ n, S n ∈ 𝓝 x) → (⋂ n, S n) ∈ 𝓝 x

/-- Explicit definitional unfolding of `TopologicalSpace.IsPPoint`. -/
lemma isPPoint_def (x : X) :
    IsPPoint x = (∀ S : ℕ → Set X, (∀ n, S n ∈ 𝓝 x) → (⋂ n, S n) ∈ 𝓝 x) := rfl

/-- Equivalence characterization of `TopologicalSpace.IsPPoint`. -/
@[grind =] theorem isPPoint_iff {x : X} :
    IsPPoint x ↔ ∀ S : ℕ → Set X, (∀ n, S n ∈ 𝓝 x) → (⋂ n, S n) ∈ 𝓝 x := Iff.rfl

/-- A point $x \in X$ is a $P$-point if and only if `𝓝 x` is a `CountableInterFilter`. -/
theorem isPPoint_iff_countableInterFilter {x : X} : IsPPoint x ↔ CountableInterFilter (𝓝 x) := by
  refine ⟨fun hx ↦ ⟨fun S hSc hS ↦ ?_⟩,
    fun h U hU ↦ (@countable_iInter_mem _ _ (𝓝 x) h _ _).mpr hU⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨f, hf⟩ := hSc.exists_surjective hne
    refine Filter.mem_of_superset (hx (fun n ↦ (f n).val) fun n ↦ hS (f n).val (f n).property)
      fun y hy t ht ↦ ?_
    obtain ⟨n, hn⟩ := hf ⟨t, ht⟩
    have hyn := Set.mem_iInter.mp hy n
    rwa [hn] at hyn

/-- Open-neighborhood characterization of `IsPPoint`. -/
theorem isPPoint_iff_forall_isOpen_iInter_mem_nhds {x : X} :
    IsPPoint x ↔ ∀ U : ℕ → Set X, (∀ n, IsOpen (U n) ∧ x ∈ U n) → (⋂ n, U n) ∈ 𝓝 x := by
  refine ⟨fun hx U hU ↦ hx U fun n ↦ (hU n).1.mem_nhds (hU n).2, fun h S hS ↦ ?_⟩
  choose U hUS hUo hxU using fun n ↦ mem_nhds_iff.mp (hS n)
  exact Filter.mem_of_superset (h U fun n ↦ ⟨hUo n, hxU n⟩) (Set.iInter_mono hUS)

/-- At a $P$-point $x \in X$, every zero set $Z(f)$ containing $x$ belongs to `𝓝 x`. -/
theorem IsPPoint.zeroSet_mem_nhds {x : X} (hx : IsPPoint x) {f : C(X, ℝ)} (hfx : f x = 0) :
    f.zeroSet ∈ 𝓝 x := by
  obtain ⟨U, hUo, hZ⟩ := isGδ_iff_eq_iInter_nat.mp f.isGδ_zeroSet
  rw [hZ]
  exact isPPoint_iff_forall_isOpen_iInter_mem_nhds.mp hx U fun n ↦
    ⟨hUo n, Set.mem_iInter.mp (hZ ▸ (ContinuousMap.mem_zeroSet_iff.mpr hfx)) n⟩

/-- In a completely regular space $X$, if $Z(f) \in \mathcal{N}(x)$ whenever $f(x) = 0$, then $x$
is a $P$-point of $X$. -/
theorem isPPoint_of_forall_zeroSet_mem_nhds [CompletelyRegularSpace X] {x : X}
    (h : ∀ f : C(X, ℝ), f x = 0 → f.zeroSet ∈ 𝓝 x) : IsPPoint x := by
  rw [isPPoint_iff_forall_isOpen_iInter_mem_nhds]; intro U hU
  choose g hg_cont hgx hg_compl using fun n ↦
    CompletelyRegularSpace.completely_regular_isOpen x (U n) (hU n).1 (hU n).2
  let φ : ℕ → C(X, ℝ) := fun n ↦ ⟨fun y ↦ (g n y : ℝ), continuous_subtypeVal.comp (hg_cont n)⟩
  have hφ0 : ∀ n y, 0 ≤ φ n y := fun n y ↦ (g n y).property.1
  have hφ1 : ∀ n y, φ n y ≤ 1 := fun n y ↦ (g n y).property.2
  have hbound : ∀ n y, ‖φ n y * (1 / 2 / 2 ^ n : ℝ)‖ ≤ 1 / 2 / 2 ^ n := fun n y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ0 n y) (by positivity))]
    exact mul_le_of_le_one_left (by positivity) (hφ1 n y)
  let F : C(X, ℝ) :=
    ⟨fun y ↦ ∑' n, φ n y * (1 / 2 / 2 ^ n : ℝ),
      continuous_tsum (fun n ↦ (φ n).continuous.mul continuous_const)
        (summable_geometric_two' 1) hbound⟩
  have hFx : F x = 0 := by
    have h0 : ∀ n, φ n x = 0 := fun n ↦ congrArg Subtype.val (hgx n)
    simp [F, h0]
  refine Filter.mem_of_superset (h F hFx) fun y hy ↦ Set.mem_iInter.mpr fun n ↦ ?_
  by_contra hyU
  have hyn : φ n y = 1 := congrArg Subtype.val (hg_compl n hyU)
  have hsum : Summable (fun k ↦ φ k y * (1 / 2 / 2 ^ k : ℝ)) :=
    (summable_geometric_two' 1).of_norm_bounded fun k ↦ hbound k y
  have hpos : 0 < F y := calc
    (0 : ℝ) < 1 / 2 / 2 ^ n := by positivity
    _ = φ n y * (1 / 2 / 2 ^ n) := by rw [hyn, one_mul]
    _ ≤ ∑' k, φ k y * (1 / 2 / 2 ^ k : ℝ) :=
      hsum.le_tsum n fun k _ ↦ mul_nonneg (hφ0 k y) (by positivity)
  exact hpos.ne' (ContinuousMap.mem_zeroSet_iff.mp hy)

/-- In a completely regular space $X$, $x \in X$ is a $P$-point iff $Z(f) \in \mathcal{N}(x)$
whenever $f(x) = 0$. -/
theorem isPPoint_iff_forall_zeroSet_mem_nhds [CompletelyRegularSpace X] {x : X} :
    IsPPoint x ↔ ∀ f : C(X, ℝ), f x = 0 → f.zeroSet ∈ 𝓝 x :=
  ⟨fun hx _ hfx ↦ hx.zeroSet_mem_nhds hfx, isPPoint_of_forall_zeroSet_mem_nhds⟩

variable (X) in
/-- A topological space $X$ is a *$P$-space* if every $G_\delta$ subset of $X$ is open in $X$. -/
class IsPSpace : Prop where
  /-- Every $G_\delta$ subset of a $P$-space is open. -/
  isOpen_of_isGδ : ∀ ⦃S : Set X⦄, IsGδ S → IsOpen S

/-- Equivalence characterization of `TopologicalSpace.IsPSpace`. -/
@[grind =]
theorem isPSpace_iff : IsPSpace X ↔ ∀ ⦃S : Set X⦄, IsGδ S → IsOpen S :=
  ⟨fun h ↦ h.isOpen_of_isGδ, fun h ↦ ⟨h⟩⟩

/-- $X$ is a $P$-space iff every countable intersection of open subsets of $X$ is open. -/
theorem isPSpace_iff_forall_isOpen_iInter :
    IsPSpace X ↔ ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → IsOpen (⋂ n, U n) := by
  rw [isPSpace_iff]
  refine ⟨fun h U hU ↦ h (IsGδ.iInter_of_isOpen hU), fun h S hS ↦ ?_⟩
  obtain ⟨U, hUo, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hS; exact h U hUo

/-- $X$ is a $P$-space iff every countable union of closed subsets of $X$ is closed. -/
theorem isPSpace_iff_forall_isClosed_iUnion :
    IsPSpace X ↔ ∀ F : ℕ → Set X, (∀ n, IsClosed (F n)) → IsClosed (⋃ n, F n) := by
  rw [isPSpace_iff_forall_isOpen_iInter]
  refine ⟨fun h F hF ↦ ?_, fun h U hU ↦ ?_⟩
  · rw [← isOpen_compl_iff, compl_iUnion]; exact h _ fun n ↦ (hF n).isOpen_compl
  · rw [← isClosed_compl_iff, compl_iInter]; exact h _ fun n ↦ (hU n).isClosed_compl

/-- $X$ is a $P$-space iff every point of $X$ is a $P$-point. -/
theorem isPSpace_iff_forall_isPPoint : IsPSpace X ↔ ∀ x : X, IsPPoint x := by
  rw [isPSpace_iff_forall_isOpen_iInter]
  refine ⟨fun h x ↦ isPPoint_iff_forall_isOpen_iInter_mem_nhds.mpr fun U hU ↦
    (h U fun n ↦ (hU n).1).mem_nhds (Set.mem_iInter.mpr fun n ↦ (hU n).2),
    fun h U hU ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦
      isPPoint_iff_forall_isOpen_iInter_mem_nhds.mp (h x) U fun n ↦ ⟨hU n, Set.mem_iInter.mp hx n⟩⟩

/-- Every point of a $P$-space is a $P$-point. -/
theorem IsPSpace.isPPoint [IsPSpace X] (x : X) : IsPPoint x :=
  isPSpace_iff_forall_isPPoint.mp ‹_› x

variable (X) in
/-- Four-way characterization of $P$-spaces: $G_\delta$-openness, countable open intersections,
countable closed unions, and pointwise $P$-points. -/
theorem isPSpace_tfae :
    List.TFAE [IsPSpace X, ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → IsOpen (⋂ n, U n),
      ∀ F : ℕ → Set X, (∀ n, IsClosed (F n)) → IsClosed (⋃ n, F n), ∀ x : X, IsPPoint x] := by
  tfae_have 1 ↔ 2 := isPSpace_iff_forall_isOpen_iInter
  tfae_have 1 ↔ 3 := isPSpace_iff_forall_isClosed_iUnion
  tfae_have 1 ↔ 4 := isPSpace_iff_forall_isPPoint
  tfae_finish

/-- Every isolated point ($\{x\}$ open) is a $P$-point. -/
theorem IsPPoint.of_isOpen_singleton {x : X} (hx : IsOpen ({x} : Set X)) : IsPPoint x :=
  fun _ hS ↦ Filter.mem_of_superset (hx.mem_nhds rfl)
    (Set.singleton_subset_iff.mpr (Set.mem_iInter.mpr fun n ↦ mem_of_mem_nhds (hS n)))

/-- Every discrete topological space is a $P$-space. -/
instance IsPSpace.of_discreteTopology [DiscreteTopology X] : IsPSpace X :=
  isPSpace_iff_forall_isPPoint.mpr fun x ↦ IsPPoint.of_isOpen_singleton (isOpen_discrete {x})

/-- A $P$-point $x \in X$ whose singleton $\{x\}$ is a $G_\delta$ set is isolated. -/
theorem IsPPoint.isOpen_singleton_of_isGδ {x : X} (hx : IsPPoint x)
    (hG : IsGδ ({x} : Set X)) : IsOpen ({x} : Set X) := by
  obtain ⟨U, hUo, hUeq⟩ := isGδ_iff_eq_iInter_nat.mp hG
  have hmem : ({x} : Set X) ∈ 𝓝 x := hUeq ▸ isPPoint_iff_forall_isOpen_iInter_mem_nhds.mp hx U
    fun n ↦ ⟨hUo n, Set.mem_iInter.mp (hUeq ▸ Set.mem_singleton x) n⟩
  obtain ⟨V, hVx, hVo, hxV⟩ := mem_nhds_iff.mp hmem
  exact Set.Subset.antisymm hVx (Set.singleton_subset_iff.mpr hxV) ▸ hVo

/-- In a first-countable $T_1$ space, $x$ is a $P$-point if and only if $\{x\}$ is open. -/
theorem isPPoint_iff_isOpen_singleton [FirstCountableTopology X] [T1Space X] {x : X} :
    IsPPoint x ↔ IsOpen ({x} : Set X) :=
  ⟨fun hx ↦ hx.isOpen_singleton_of_isGδ (.singleton x), IsPPoint.of_isOpen_singleton⟩

/-- A first-countable $T_1$ space is a $P$-space if and only if it is discrete. -/
theorem isPSpace_iff_discreteTopology [FirstCountableTopology X] [T1Space X] :
    IsPSpace X ↔ DiscreteTopology X := by
  rw [isPSpace_iff_forall_isPPoint, discreteTopology_iff_forall_isOpen]
  refine ⟨fun h S ↦ ?_, fun h x ↦ IsPPoint.of_isOpen_singleton (h {x})⟩
  rw [← Set.biUnion_of_singleton S]
  exact isOpen_biUnion fun x _ ↦ isPPoint_iff_isOpen_singleton.mp (h x)

end PPointAndPSpace

end TopologicalSpace

section FortAndRealWitnesses

open TopologicalSpace

/-- The Euclidean real line $\mathbb{R}$ is not a $P$-space. -/
theorem Real.not_isPSpace : ¬ IsPSpace ℝ := by
  rw [isPSpace_iff_discreteTopology]; intro hdisc
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp
    (@isOpen_discrete ℝ _ hdisc {(0 : ℝ)}) 0 (Set.mem_singleton 0)
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith
  linarith [Set.mem_singleton_iff.mp (hsub hmem)]

/-- In the Fort space `OnePoint D` of a discrete space $D$, every coerced point is a $P$-point. -/
theorem OnePoint.isPPoint_coe_of_discreteTopology {D : Type*} [TopologicalSpace D]
    [DiscreteTopology D] (d : D) : IsPPoint (d : OnePoint D) :=
  IsPPoint.of_isOpen_singleton <| by
    rw [← Set.image_singleton, OnePoint.isOpen_image_coe]; exact isOpen_discrete {d}

/-- In the Fort space `OnePoint D` of an infinite discrete space $D$, $\infty$ is not isolated. -/
theorem OnePoint.not_isOpen_singleton_infty_of_infinite {D : Type*} [TopologicalSpace D]
    [DiscreteTopology D] [Infinite D] : ¬ IsOpen ({(∞ : OnePoint D)} : Set (OnePoint D)) := by
  intro hopen
  have hcomp : IsCompact (((↑) ⁻¹' ({(∞ : OnePoint D)} : Set (OnePoint D)) : Set D)ᶜ) :=
    ((OnePoint.isOpen_iff_of_mem (Set.mem_singleton ∞)).mp hopen).2
  have hpre : ((↑) ⁻¹' ({(∞ : OnePoint D)} : Set (OnePoint D)) : Set D)ᶜ = Set.univ := by
    ext d; simp
  rw [hpre] at hcomp; exact Set.infinite_univ hcomp.finite_of_discrete

/-- In the Fort space `OnePoint D` of an infinite discrete space $D$, $\infty$ is not a
$P$-point. -/
theorem OnePoint.not_isPPoint_infty_of_infinite {D : Type*} [TopologicalSpace D]
    [DiscreteTopology D] [Infinite D] : ¬ IsPPoint (∞ : OnePoint D) := by
  intro hP
  let ι : ℕ ↪ D := Infinite.natEmbedding D
  let U : ℕ → Set (OnePoint D) := fun n ↦ ({(ι n : OnePoint D)} : Set (OnePoint D))ᶜ
  have hU_open : ∀ n, IsOpen (U n) ∧ (∞ : OnePoint D) ∈ U n := fun n ↦ ⟨by
    have himg : U n = ((↑) '' ({ι n} : Set D))ᶜ := by simp [U]
    rw [himg, OnePoint.isOpen_compl_image_coe]
    exact ⟨isClosed_discrete _, isCompact_singleton⟩, by simp [U, OnePoint.infty_ne_coe]⟩
  obtain ⟨V, hVU, hVo, hinfV⟩ :=
    mem_nhds_iff.mp (isPPoint_iff_forall_isOpen_iInter_mem_nhds.mp hP U hU_open)
  have hfin : (((↑) ⁻¹' V : Set D)ᶜ).Finite :=
    (((OnePoint.isOpen_iff_of_mem hinfV).mp hVo).2).finite_of_discrete
  have hrange_sub : Set.range ι ⊆ ((↑) ⁻¹' V : Set D)ᶜ := by
    rintro _ ⟨n, rfl⟩ hdV
    exact (Set.mem_iInter.mp (hVU hdV) n) (Set.mem_singleton _)
  exact (Set.infinite_range_of_injective ι.injective) (hfin.subset hrange_sub)

end FortAndRealWitnesses

namespace TopologicalSpace

private lemma continuous_piecewise_of_isClopen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {W : Set X} (hW : IsClopen W) [DecidablePred (· ∈ W)] {f₁ f₂ : X → Y}
    (hf₁ : ContinuousOn f₁ W) (hf₂ : ContinuousOn f₂ Wᶜ) :
    Continuous (fun x ↦ if x ∈ W then f₁ x else f₂ x) := by
  refine continuous_of_cover_nhds (s := fun b : Bool ↦ if b then W else Wᶜ)
    (fun x ↦ if hx : x ∈ W then ⟨true, hW.2.mem_nhds hx⟩
      else ⟨false, hW.1.isOpen_compl.mem_nhds hx⟩) ?_
  rintro (_ | _)
  · simpa using hf₂.congr fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)
  · simpa using hf₁.congr fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)

/-- The *one-point Lindelöfication* $L(D)$ of a type $D$, underlyingly `Option D`, in which points
`some d` are isolated and open neighborhoods of `infty` have countable complement in $D$. -/
@[expose] def OnePointLindelof (D : Type*) : Type _ := Option D

namespace OnePointLindelof

variable {D : Type*}

/-- The adjoined point at infinity $\infty$ in `OnePointLindelof D`. -/
@[expose] def infty : OnePointLindelof D := Option.none

/-- Explicit constructor unfolding of `OnePointLindelof.infty`. -/
lemma infty_def : (infty : OnePointLindelof D) = Option.none := rfl

/-- Inclusion of an isolated point $d \in D$ into `OnePointLindelof D`. -/
@[expose] def some (d : D) : OnePointLindelof D := Option.some d

/-- Explicit constructor unfolding of `OnePointLindelof.some`. -/
lemma some_def (d : D) : (some d : OnePointLindelof D) = Option.some d := rfl

/-- Injectivity of `OnePointLindelof.some`. -/
@[simp, grind =] lemma some_inj {d₁ d₂ : D} : some d₁ = some d₂ ↔ d₁ = d₂ := Option.some_inj

/-- Every included point `some d` is distinct from `infty`. -/
@[simp] lemma some_ne_infty (d : D) : some d ≠ infty := nofun

/-- `infty` is distinct from every included point `some d`. -/
@[simp] lemma infty_ne_some (d : D) : infty ≠ some d := nofun

/-- Topology on `OnePointLindelof D`: $U \subseteq L(D)$ is open iff $\infty \in U$ implies
$\{d \in D \mid \mathrm{some}\, d \notin U\}$ is countable. -/
instance instTopologicalSpace : TopologicalSpace (OnePointLindelof D) where
  IsOpen U := infty ∈ U → {d : D | some d ∉ U}.Countable
  isOpen_univ _ := by simp
  isOpen_inter U V hU hV hUV := by
    refine ((hU hUV.1).union (hV hUV.2)).mono ?_
    intro d hd; by_cases hdU : some d ∈ U
    · exact Or.inr fun hdV ↦ hd ⟨hdU, hdV⟩
    · exact Or.inl hdU
  isOpen_sUnion S hS := by
    rintro ⟨U, hUS, hinfU⟩; refine (hS U hUS hinfU).mono ?_
    exact fun d hd hdU ↦ hd (Set.mem_sUnion.mpr ⟨U, hUS, hdU⟩)

/-- Openness characterization for subsets of `OnePointLindelof D`. -/
@[grind =]
theorem isOpen_iff {U : Set (OnePointLindelof D)} :
    IsOpen U ↔ (infty ∈ U → {d : D | some d ∉ U}.Countable) := Iff.rfl

/-- `OnePointLindelof D` is a topological $P$-space for every type $D$. -/
instance instIsPSpace : IsPSpace (OnePointLindelof D) := by
  rw [isPSpace_iff_forall_isOpen_iInter]; intro U hU; rw [isOpen_iff]; intro hinf
  have heq : {d : D | some d ∉ ⋂ n, U n} = ⋃ n, {d : D | some d ∉ U n} := by ext d; simp
  rw [heq]; exact Set.countable_iUnion fun n ↦ (isOpen_iff.mp (hU n)) (Set.mem_iInter.mp hinf n)

/-- Every singleton `{some d}` ($d \in D$) is clopen in `OnePointLindelof D`. -/
theorem isClopen_singleton_some (d : D) :
    IsClopen ({some d} : Set (OnePointLindelof D)) := by
  refine ⟨?_, by rw [isOpen_iff]; intro h; cases h⟩
  rw [← isOpen_compl_iff, isOpen_iff]; intro _
  refine (Set.countable_singleton d).mono ?_
  intro d' hd'; change ¬ some d' ≠ some d at hd'; exact some_inj.mp (not_not.mp hd')

/-- Every open neighborhood of `infty` in `OnePointLindelof D` is clopen. -/
theorem isClopen_of_isOpen_of_infty_mem {U : Set (OnePointLindelof D)} (hUo : IsOpen U)
    (hinf : infty ∈ U) : IsClopen U :=
  ⟨by rw [← isOpen_compl_iff, isOpen_iff]; intro h; exact False.elim (h hinf), hUo⟩

/-- `OnePointLindelof D` is a $T_1$ space for every type $D$. -/
instance instT1Space : T1Space (OnePointLindelof D) where
  t1 | none => by rw [← isOpen_compl_iff, isOpen_iff]; intro h; exact False.elim (h rfl)
     | Option.some d => (isClopen_singleton_some d).isClosed

/-- `OnePointLindelof D` is completely regular for every type $D$. -/
instance instCompletelyRegularSpace : CompletelyRegularSpace (OnePointLindelof D) where
  completely_regular x K hK hxK := by
    classical
    obtain ⟨W, hWc, hxW, hWK⟩ :
        ∃ W : Set (OnePointLindelof D), IsClopen W ∧ x ∈ W ∧ Disjoint W K :=
      match x, hxK with
      | none, hxK =>
        ⟨Kᶜ, isClopen_of_isOpen_of_infty_mem hK.isOpen_compl hxK, hxK, disjoint_compl_left⟩
      | Option.some d, hxK =>
        ⟨{some d}, isClopen_singleton_some d, rfl, Set.disjoint_singleton_left.mpr hxK⟩
    let f : OnePointLindelof D → unitInterval := fun y ↦ if y ∈ W then 0 else 1
    exact ⟨f, continuous_piecewise_of_isClopen hWc continuousOn_const continuousOn_const,
      by simp [f, hxW], fun y hyK ↦ by simp [f, Set.disjoint_right.mp hWK hyK]⟩

/-- `OnePointLindelof D` is a Tychonoff ($T_{3\frac{1}{2}}$) space for every type $D$. -/
instance instT35Space : T35Space (OnePointLindelof D) where

/-- `OnePointLindelof D` is a Lindelöf space for every type $D$. -/
instance instLindelofSpace : LindelofSpace (OnePointLindelof D) := by
  refine lindelofSpace_of_countable_subfamily_closed fun {ι} F hFc hFempty ↦ ?_
  by_cases hne : Nonempty ι
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, infty ∉ F i₀ := by
      by_contra! hall; have hmem := Set.mem_iInter.mpr hall; rw [hFempty] at hmem; exact hmem
    have hcount_D : {d : D | some d ∈ F i₀}.Countable := by
      simpa using (isOpen_iff.mp (hFc i₀).isOpen_compl) hi₀
    have hfor : ∀ d : {d : D // some d ∈ F i₀}, ∃ i : ι, some d.val ∉ F i := fun d ↦ by
      by_contra! hall; have hmem := Set.mem_iInter.mpr hall; rw [hFempty] at hmem; exact hmem
    choose g hg using hfor
    have : Countable {d : D // some d ∈ F i₀} := hcount_D.to_subtype
    refine ⟨insert i₀ (Set.range g), (Set.countable_range g).insert i₀, ?_⟩
    ext x
    simp only [Set.mem_iInter, Set.mem_insert_iff, Set.mem_range, forall_eq_or_imp,
      forall_exists_index, forall_apply_eq_imp_iff, Set.mem_empty_iff_false, iff_false, not_and,
      not_forall]
    intro hx₀; cases x with
    | none => exact False.elim (hi₀ hx₀)
    | some d => exact ⟨⟨d, hx₀⟩, hg ⟨d, hx₀⟩⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    exact False.elim ((hFempty ▸ Set.mem_iInter.mpr isEmptyElim : (infty : _) ∈ (∅ : Set _)))

/-- In `OnePointLindelof D`, `{infty}` is open if and only if $D$ is countable. -/
theorem isOpen_singleton_infty_iff_countable :
    IsOpen ({(infty : OnePointLindelof D)} : Set (OnePointLindelof D)) ↔
      (Set.univ : Set D).Countable := by
  rw [isOpen_iff]; simp only [Set.mem_singleton_iff, forall_const]
  convert Iff.rfl; simp

/-- When $D$ is uncountable, `infty` is not isolated in `OnePointLindelof D`. -/
theorem not_isOpen_singleton_infty_of_not_countable (hD : ¬ (Set.univ : Set D).Countable) :
    ¬ IsOpen ({(infty : OnePointLindelof D)} : Set (OnePointLindelof D)) :=
  mt isOpen_singleton_infty_iff_countable.mp hD

/-- When $D$ is uncountable, `OnePointLindelof D` is not discrete. -/
theorem not_discreteTopology_of_not_countable (hD : ¬ (Set.univ : Set D).Countable) :
    ¬ DiscreteTopology (OnePointLindelof D) :=
  fun hdisc ↦ not_isOpen_singleton_infty_of_not_countable hD
    (@isOpen_discrete (OnePointLindelof D) _ hdisc {infty})

end OnePointLindelof

/-- Explicit existence of a non-discrete Tychonoff Lindelöf $P$-space ($L(\mathbb{R})$). -/
theorem exists_t35Space_lindelof_isPSpace_not_discrete :
    ∃ (X : Type) (tX : TopologicalSpace X),
      @T35Space X tX ∧ @LindelofSpace X tX ∧ @IsPSpace X tX ∧ ¬ @DiscreteTopology X tX :=
  ⟨OnePointLindelof ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    OnePointLindelof.not_discreteTopology_of_not_countable Cardinal.not_countable_real⟩

section Pseudocompact

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- A topological space $X$ is *pseudocompact* if every $f \in C(X, \mathbb{R})$ has bounded
range in $\mathbb{R}$. -/
class IsPseudocompact : Prop where
  /-- Every continuous map $f : X \to \mathbb{R}$ has bounded range. -/
  isBounded_range : ∀ f : C(X, ℝ), Bornology.IsBounded (Set.range f)

/-- Equivalence characterization of `TopologicalSpace.IsPseudocompact`. -/
@[grind =]
theorem isPseudocompact_iff :
    IsPseudocompact X ↔ ∀ f : C(X, ℝ), Bornology.IsBounded (Set.range f) :=
  ⟨fun h ↦ h.isBounded_range, fun h ↦ ⟨h⟩⟩

/-- Every compact topological space is pseudocompact. -/
instance IsPseudocompact.of_compactSpace [CompactSpace X] : IsPseudocompact X :=
  ⟨fun f ↦ (isCompact_range f.continuous).isBounded⟩

end Pseudocompact

end TopologicalSpace

/-- The real line $\mathbb{R}$ is not pseudocompact. -/
theorem Real.not_isPseudocompact : ¬ TopologicalSpace.IsPseudocompact ℝ := by
  intro h
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    (h.isBounded_range (ContinuousMap.id ℝ))
  have hle : dist (max R 0 + 1) 0 ≤ R := Metric.mem_closedBall.mp (hR ⟨max R 0 + 1, rfl⟩)
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
  linarith [le_max_left R 0]

section VonNeumannRegularAndZIdeals

/-- A semiring (in particular, a ring) $R$ is *von Neumann regular* if for every $a \in R$ there
exists $x \in R$ with $a x a = a$. -/
class Ring.IsVonNeumannRegular (R : Type*) [Semiring R] : Prop where
  /-- Every element $a \in R$ admits $x \in R$ satisfying $a x a = a$. -/
  exists_mul_self : ∀ a : R, ∃ x : R, a * x * a = a

/-- Equivalence characterization of `Ring.IsVonNeumannRegular`. -/
@[grind =]
theorem Ring.isVonNeumannRegular_iff {R : Type*} [Semiring R] :
    Ring.IsVonNeumannRegular R ↔ ∀ a : R, ∃ x : R, a * x * a = a :=
  ⟨fun h ↦ h.exists_mul_self, fun h ↦ ⟨h⟩⟩

/-- Semiring (and ring) isomorphisms preserve von Neumann regularity. -/
theorem RingEquiv.isVonNeumannRegular_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    Ring.IsVonNeumannRegular R ↔ Ring.IsVonNeumannRegular S := by
  rw [Ring.isVonNeumannRegular_iff, Ring.isVonNeumannRegular_iff]
  refine ⟨fun h b ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (e.symm b)
    exact ⟨e x, by rw [← e.apply_symm_apply b, ← map_mul, ← map_mul, hx, e.apply_symm_apply]⟩
  · obtain ⟨y, hy⟩ := h (e a)
    exact ⟨e.symm y, by rw [← e.symm_apply_apply a, ← map_mul, ← map_mul, hy, e.symm_apply_apply]⟩

namespace Ring.IsVonNeumannRegular

/-- Every division ring is von Neumann regular. -/
instance of_divisionRing {K : Type*} [DivisionRing K] :
    Ring.IsVonNeumannRegular K :=
  ⟨fun a ↦ ⟨a⁻¹, by by_cases ha : a = 0; · simp [ha]
                    · rw [mul_inv_cancel₀ ha, one_mul]⟩⟩

end Ring.IsVonNeumannRegular

/-- The ring of integers $\mathbb{Z}$ is not von Neumann regular. -/
theorem Int.not_isVonNeumannRegular : ¬ Ring.IsVonNeumannRegular ℤ := by
  rw [Ring.isVonNeumannRegular_iff]; intro h; obtain ⟨x, hx⟩ := h 2; omega

/-- An ideal $I$ of a commutative semiring $R$ is a *ring $z$-ideal* if whenever $a \in I$ and
every maximal ideal containing $a$ also contains $b$, one has $b \in I$. -/
@[expose] def Ideal.IsZIdeal {R : Type*} [CommSemiring R] (I : Ideal R) : Prop :=
  ∀ ⦃a b : R⦄, a ∈ I → (∀ ⦃𝔪 : Ideal R⦄, 𝔪.IsMaximal → a ∈ 𝔪 → b ∈ 𝔪) → b ∈ I

/-- Explicit definitional unfolding of `Ideal.IsZIdeal`. -/
lemma Ideal.isZIdeal_def {R : Type*} [CommSemiring R] (I : Ideal R) :
    I.IsZIdeal = (∀ ⦃a b : R⦄, a ∈ I → (∀ ⦃𝔪 : Ideal R⦄, 𝔪.IsMaximal → a ∈ 𝔪 → b ∈ 𝔪) → b ∈ I) :=
  rfl

/-- Equivalence characterization of `Ideal.IsZIdeal`. -/
@[grind =] theorem Ideal.isZIdeal_iff {R : Type*} [CommSemiring R] {I : Ideal R} :
    I.IsZIdeal ↔ ∀ ⦃a b : R⦄, a ∈ I → (∀ ⦃𝔪 : Ideal R⦄, 𝔪.IsMaximal → a ∈ 𝔪 → b ∈ 𝔪) → b ∈ I :=
  Iff.rfl

/-- Every maximal ideal of a commutative semiring is a ring $z$-ideal. -/
theorem Ideal.IsMaximal.isZIdeal {R : Type*} [CommSemiring R] {𝔪 : Ideal R} (h𝔪 : 𝔪.IsMaximal) :
    𝔪.IsZIdeal := fun _ _ ha hmax ↦ hmax h𝔪 ha

/-- Every ring $z$-ideal of a commutative semiring is radical. -/
theorem Ideal.IsZIdeal.isRadical {R : Type*} [CommSemiring R] {I : Ideal R} (hI : I.IsZIdeal) :
    I.IsRadical := fun _ ⟨n, hbn⟩ ↦ hI hbn fun _ h𝔪 hb𝔪 ↦ h𝔪.isPrime.mem_of_pow_mem n hb𝔪

/-- In $\mathbb{Z}$, the principal ideal $\langle 4 \rangle$ is not a ring $z$-ideal. -/
theorem Int.not_isZIdeal_span_four : ¬ (Ideal.span {(4 : ℤ)}).IsZIdeal := by
  intro hZ
  have h2 : (2 : ℤ) ∈ Ideal.span {(4 : ℤ)} := hZ.isRadical ⟨2, Ideal.subset_span (by norm_num)⟩
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h2; omega

/-- An ideal $I$ of $C(X, \mathbb{R})$ is a *zero-set $z$-ideal* if $Z(f) \subseteq Z(g)$ and
$f \in I$ imply $g \in I$. -/
@[expose] def ContinuousMap.IsZeroSetZIdeal {X : Type*} [TopologicalSpace X]
    (I : Ideal C(X, ℝ)) : Prop :=
  ∀ ⦃f g : C(X, ℝ)⦄, f.zeroSet ⊆ g.zeroSet → f ∈ I → g ∈ I

/-- Explicit definitional unfolding of `ContinuousMap.IsZeroSetZIdeal`. -/
lemma ContinuousMap.isZeroSetZIdeal_def {X : Type*} [TopologicalSpace X] (I : Ideal C(X, ℝ)) :
    ContinuousMap.IsZeroSetZIdeal I = (∀ ⦃f g : C(X, ℝ)⦄, f.zeroSet ⊆ g.zeroSet → f ∈ I → g ∈ I) :=
  rfl

/-- Equivalence characterization of `ContinuousMap.IsZeroSetZIdeal`. -/
@[grind =]
theorem ContinuousMap.isZeroSetZIdeal_iff {X : Type*} [TopologicalSpace X] {I : Ideal C(X, ℝ)} :
    ContinuousMap.IsZeroSetZIdeal I ↔ ∀ ⦃f g : C(X, ℝ)⦄, f.zeroSet ⊆ g.zeroSet → f ∈ I → g ∈ I :=
  Iff.rfl

/-- An ideal $I$ of $C(X, \mathbb{R})$ is a zero-set $z$-ideal iff $Z(f) = Z(g)$ and $f \in I$
imply $g \in I$. -/
theorem ContinuousMap.isZeroSetZIdeal_iff_eq {X : Type*} [TopologicalSpace X]
    {I : Ideal C(X, ℝ)} :
    ContinuousMap.IsZeroSetZIdeal I ↔ ∀ ⦃f g : C(X, ℝ)⦄, f.zeroSet = g.zeroSet → f ∈ I → g ∈ I :=
  ⟨fun h _ _ heq hf ↦ h heq.subset hf, fun h f g hsub hf ↦ h
    ((ContinuousMap.zeroSet_mul f g).trans (Set.union_eq_self_of_subset_left hsub))
    (I.mul_mem_right g hf)⟩

private lemma isRadical_of_isVonNeumannRegular {R : Type*} [CommRing R]
    (hvnr : Ring.IsVonNeumannRegular R) (I : Ideal R) : I.IsRadical := by
  rintro r ⟨n, hrn⟩
  cases n with
  | zero => rw [pow_zero] at hrn; simpa using I.mul_mem_left r hrn
  | succ k =>
    obtain ⟨x, hx⟩ := hvnr.exists_mul_self r
    have hpow : ∀ m : ℕ, r = r ^ (m + 1) * x ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        calc r = r ^ (m + 1) * x ^ m := ih
          _ = r ^ m * (r * x * r) * x ^ m := by rw [hx]; ring
          _ = r ^ (m + 2) * x ^ (m + 1) := by ring
    rw [hpow k]; exact I.mul_mem_right (x ^ k) hrn

private lemma krullDimLE_zero_of_isVonNeumannRegular {R : Type*} [CommRing R]
    (hvnr : Ring.IsVonNeumannRegular R) : Ring.KrullDimLE 0 R := by
  refine Ring.KrullDimLE.mk₀ fun 𝔭 h𝔭 ↦ Ideal.isMaximal_iff.mpr
    ⟨𝔭.ne_top_iff_one.mp h𝔭.ne_top, fun J a h𝔭J ha𝔭 haJ ↦ ?_⟩
  obtain ⟨x, hx⟩ := hvnr.exists_mul_self a
  have hmem : a * (x * a - 1) ∈ 𝔭 := by
    have hzero : a * (x * a - 1) = 0 := by linear_combination hx
    rw [hzero]; exact 𝔭.zero_mem
  have hxa : x * a - 1 ∈ 𝔭 := (h𝔭.mem_or_mem hmem).resolve_left ha𝔭
  have h1J : 1 - x * a ∈ J := h𝔭J (neg_sub (x * a) 1 ▸ 𝔭.neg_mem hxa)
  exact sub_add_cancel 1 (x * a) ▸ J.add_mem h1J (J.mul_mem_left x haJ)

/-- Four-way characterization of commutative von Neumann regular rings: (1) $R$ is von Neumann
regular; (2) every ideal of $R$ is radical; (3) $R$ is reduced and has Krull dimension at most $0$;
(4) every ideal of $R$ is a ring $z$-ideal. -/
theorem Ring.isVonNeumannRegular_comm_tfae (R : Type*) [CommRing R] :
    List.TFAE [Ring.IsVonNeumannRegular R, ∀ I : Ideal R, I.IsRadical,
      IsReduced R ∧ Ring.KrullDimLE 0 R, ∀ I : Ideal R, I.IsZIdeal] := by
  tfae_have 1 → 2 := isRadical_of_isVonNeumannRegular
  tfae_have 2 → 1 := fun hrad ↦ ⟨fun a ↦ by
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp
      (hrad (Ideal.span {a ^ 2}) ⟨2, Ideal.subset_span rfl⟩)
    exact ⟨x, by linear_combination -hx⟩⟩
  tfae_have 1 → 3 := fun hvnr ↦
    ⟨⟨fun a ⟨n, hn⟩ ↦ Ideal.mem_bot.mp
      (isRadical_of_isVonNeumannRegular hvnr ⊥ ⟨n, Ideal.mem_bot.mpr hn⟩)⟩,
      krullDimLE_zero_of_isVonNeumannRegular hvnr⟩
  tfae_have 3 → 1 := fun ⟨hred, hdim⟩ ↦ ⟨fun a ↦ by
    let ann : Ideal R :=
      { carrier := {r : R | r * a = 0}
        add_mem' := fun {r₁ r₂} hr₁ hr₂ ↦ by
          change (r₁ + r₂) * a = 0; rw [add_mul, hr₁, hr₂, add_zero]
        zero_mem' := zero_mul a
        smul_mem' := fun c {r} hr ↦ by
          change (c • r) * a = 0; rw [smul_eq_mul, mul_assoc, hr, mul_zero] }
    have hJ_top : Ideal.span {a} ⊔ ann = ⊤ := by
      by_contra hJ_ne
      obtain ⟨𝔪, h𝔪_max, hJ𝔪⟩ := (Ideal.span {a} ⊔ ann).exists_le_maximal hJ_ne
      have ha𝔪 : a ∈ 𝔪 := hJ𝔪 (Ideal.mem_sup_left (Ideal.subset_span rfl))
      have hann𝔪 : ann ≤ 𝔪 := le_sup_right.trans hJ𝔪
      have h1_not_𝔪 : (1 : R) ∉ 𝔪 := 𝔪.ne_top_iff_one.mp h𝔪_max.ne_top
      let M : Submonoid R :=
        { carrier := {y : R | ∃ s ∉ 𝔪, ∃ n : ℕ, y = s * a ^ n}
          one_mem' := ⟨1, h1_not_𝔪, 0, by simp⟩
          mul_mem' := fun ⟨s₁, hs₁, n₁, hy₁⟩ ⟨s₂, hs₂, n₂, hy₂⟩ ↦
            ⟨s₁ * s₂, fun hmul ↦ (h𝔪_max.isPrime.mem_or_mem hmul).elim hs₁ hs₂, n₁ + n₂, by
              rw [hy₁, hy₂]; ring⟩ }
      have hdisj : Disjoint ((⊥ : Ideal R) : Set R) M := Set.disjoint_left.mpr
        fun x hx ⟨s, hs𝔪, n, h0⟩ ↦ by
          rw [Ideal.mem_bot.mp hx] at h0
          cases n with
          | zero => simp only [pow_zero, mul_one] at h0; exact hs𝔪 (h0 ▸ 𝔪.zero_mem)
          | succ k =>
            have hpow : (s * a) ^ (k + 1) = 0 := by
              calc (s * a) ^ (k + 1) = s ^ k * (s * a ^ (k + 1)) := by ring
                _ = 0 := by rw [← h0, mul_zero]
            exact hs𝔪 (hann𝔪 (eq_zero_of_pow_eq_zero hpow))
      obtain ⟨𝔭, h𝔭_prime, _, h𝔭M⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal R) M hdisj
      have h𝔭𝔪 : 𝔭 ≤ 𝔪 := fun s hs𝔭 ↦ by
        by_contra hs𝔪; exact Set.disjoint_left.mp h𝔭M hs𝔭 ⟨s, hs𝔪, 0, by simp⟩
      have h𝔭_eq : 𝔭 = 𝔪 := h𝔭_prime.isMaximal'.eq_of_le h𝔪_max.ne_top h𝔭𝔪
      exact Set.disjoint_left.mp h𝔭M (h𝔭_eq ▸ ha𝔪) ⟨1, h1_not_𝔪, 1, by simp⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
      (hJ_top.symm ▸ (Submodule.mem_top : (1 : R) ∈ (⊤ : Ideal R)))
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.mp hu
    have hva : v * a = 0 := hv
    exact ⟨x, by linear_combination huv * a - hva⟩⟩
  tfae_have 1 → 4 := fun hvnr I a b haI hmax ↦ by
    have : Ring.KrullDimLE 0 R := krullDimLE_zero_of_isVonNeumannRegular hvnr
    have hb_rad : b ∈ (Ideal.span {a}).radical := by
      rw [Ideal.radical_eq_sInf]
      exact Ideal.mem_sInf.mpr fun 𝔭 ⟨ha𝔭, h𝔭⟩ ↦ hmax h𝔭.isMaximal' (ha𝔭 (Ideal.subset_span rfl))
    have hb_span : b ∈ Ideal.span {a} := by
      rwa [(isRadical_of_isVonNeumannRegular hvnr (Ideal.span {a})).radical] at hb_rad
    exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haI)) hb_span
  tfae_have 4 → 2 := fun hz I ↦ (hz I).isRadical
  tfae_finish

namespace ContinuousMap

/-- Continuous maps valued in a reduced topological monoid with zero have no nonzero nilpotents. -/
instance instIsReduced {X R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [MonoidWithZero R] [ContinuousMul R] [IsReduced R] : IsReduced C(X, R) :=
  ⟨fun f ⟨n, hn⟩ ↦ by ext x; exact eq_zero_of_pow_eq_zero (by simpa using DFunLike.congr_fun hn x)⟩

end ContinuousMap

/-- On any topological space $X$, an ideal $I$ of $C(X, \mathbb{R})$ is a ring $z$-ideal if and
only if $I$ is a zero-set $z$-ideal. -/
theorem ContinuousMap.isZIdeal_iff_isZeroSetZIdeal {X : Type*} [TopologicalSpace X]
    {I : Ideal C(X, ℝ)} : I.IsZIdeal ↔ ContinuousMap.IsZeroSetZIdeal I := by
  rw [Ideal.isZIdeal_iff, ContinuousMap.isZeroSetZIdeal_iff]
  refine ⟨fun hI f g hsub hfI ↦ hI hfI fun 𝔪 h𝔪 hf𝔪 ↦ ?_, fun hI f g hfI hmax ↦ ?_⟩
  · by_contra hg𝔪
    obtain ⟨h, m, hm𝔪, h_eq⟩ := h𝔪.exists_inv hg𝔪
    let u : C(X, ℝ) := m ^ 2 + f ^ 2
    have hu𝔪 : u ∈ 𝔪 := 𝔪.add_mem (by simpa [sq] using 𝔪.mul_mem_left m hm𝔪)
      (by simpa [sq] using 𝔪.mul_mem_left f hf𝔪)
    have hu_unit : IsUnit u := (ContinuousMap.isUnit_iff_forall_ne_zero u).mpr fun x ↦ by
      change (m x) ^ 2 + (f x) ^ 2 ≠ 0
      by_cases hfx : f x = 0
      · have hgx : g x = 0 := hsub hfx
        have hx := DFunLike.congr_fun h_eq x
        simp only [add_apply, mul_apply, one_apply,
          hgx, mul_zero, zero_add] at hx
        rw [hx, hfx]; norm_num
      · exact (add_pos_of_nonneg_of_pos (sq_nonneg (m x)) (sq_pos_of_ne_zero hfx)).ne'
    exact h𝔪.ne_top (𝔪.eq_top_of_isUnit_mem hu𝔪 hu_unit)
  · refine hI (fun x hfx ↦ ?_) hfI
    let ev : C(X, ℝ) →+* ℝ := (ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom
    exact hmax (RingHom.ker_isMaximal_of_surjective ev fun r ↦ ⟨ContinuousMap.const X r, rfl⟩) hfx

end VonNeumannRegularAndZIdeals

section GillmanJerison

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- In a $P$-space $X$, every zero set $Z \in \mathcal{Z}(X)$ is open in $X$. -/
theorem TopologicalSpace.IsPSpace.isOpen_of_mem_zeroSets [IsPSpace X] {Z : Set X}
    (hZ : Z ∈ zeroSets X) : IsOpen Z := IsPSpace.isOpen_of_isGδ (isGδ_of_mem_zeroSets hZ)

/-- In a $P$-space $X$, every zero set $Z \in \mathcal{Z}(X)$ is clopen in $X$. -/
theorem TopologicalSpace.IsPSpace.isClopen_of_mem_zeroSets [IsPSpace X] {Z : Set X}
    (hZ : Z ∈ zeroSets X) : IsClopen Z :=
  ⟨isClosed_of_mem_zeroSets hZ, IsPSpace.isOpen_of_mem_zeroSets hZ⟩

/-- If every zero set in $X$ is clopen, then $C(X, \mathbb{R})$ is von Neumann regular. -/
theorem ContinuousMap.isVonNeumannRegular_of_forall_zeroSets_isClopen
    (hclopen : ∀ Z ∈ zeroSets X, IsClopen Z) : Ring.IsVonNeumannRegular C(X, ℝ) := by
  refine ⟨fun f ↦ ?_⟩; classical
  have hinv_cont : ContinuousOn (fun x : X ↦ (f x)⁻¹) f.zeroSetᶜ :=
    f.continuous.continuousOn.inv₀ fun _ hx ↦ hx
  refine ⟨⟨fun x ↦ if x ∈ f.zeroSet then 0 else (f x)⁻¹,
    TopologicalSpace.continuous_piecewise_of_isClopen (hclopen f.zeroSet ⟨f, rfl⟩)
      continuousOn_const hinv_cont⟩, ?_⟩
  ext x; simp only [mul_apply, ContinuousMap.coe_mk, ContinuousMap.mem_zeroSet_iff]
  split_ifs with hfx; · simp [hfx]
  · rw [mul_inv_cancel₀ hfx, one_mul]

/-- If $C(X, \mathbb{R})$ is von Neumann regular, then every zero set $Z \in \mathcal{Z}(X)$ is
open in $X$. -/
theorem TopologicalSpace.isOpen_of_mem_zeroSets_of_isVonNeumannRegular
    (hvnr : Ring.IsVonNeumannRegular C(X, ℝ)) {Z : Set X} (hZ : Z ∈ zeroSets X) : IsOpen Z := by
  rcases hZ with ⟨f, rfl⟩
  obtain ⟨g, hfgf⟩ := hvnr.exists_mul_self f
  let e : C(X, ℝ) := f * g
  have he_idemp : ∀ x : X, e x * e x = e x := fun x ↦ by
    have hx := DFunLike.congr_fun hfgf x
    simp only [mul_apply, e] at hx ⊢
    calc (f x * g x) * (f x * g x) = (f x * g x * f x) * g x := by ring
      _ = f x * g x := by rw [hx]
  have hZe : f.zeroSet = {x : X | e x < (1 / 2 : ℝ)} := by
    ext x; rw [ContinuousMap.mem_zeroSet_iff]; change f x = 0 ↔ e x < 1 / 2
    refine ⟨fun hfx ↦ by simp only [e, mul_apply, hfx, zero_mul]; norm_num,
      fun hlt ↦ ?_⟩
    have hmul : e x * (e x - 1) = 0 := by linear_combination he_idemp x
    rcases mul_eq_zero.mp hmul with he0 | he1
    · have hx := DFunLike.congr_fun hfgf x
      simp only [mul_apply] at hx
      have he0' : f x * g x = 0 := he0
      rw [he0', zero_mul] at hx; exact hx.symm
    · linarith [sub_eq_zero.mp he1]
  rw [hZe]; exact isOpen_lt e.continuous continuous_const

/-- In a completely regular space $X$, if every zero set in $X$ is open, then $X$ is a $P$-space. -/
theorem TopologicalSpace.isPSpace_of_forall_zeroSets_isOpen [CompletelyRegularSpace X]
    (hopen : ∀ Z ∈ zeroSets X, IsOpen Z) : IsPSpace X :=
  isPSpace_iff_forall_isPPoint.mpr fun _ ↦ isPPoint_iff_forall_zeroSet_mem_nhds.mpr
    fun f hfx ↦ (hopen f.zeroSet ⟨f, rfl⟩).mem_nhds hfx

variable (X) in
/-- Gillman--Jerison's eight-way theorem on completely regular $P$-spaces: for any completely
regular space $X$, `IsPSpace X`, openness/clopenness of zero sets, von Neumann regularity and
zero-dimensionality of $C(X, \mathbb{R})$, and radicality or ring/zero-set $z$-ideal status of all
ideals of $C(X, \mathbb{R})$ are equivalent. -/
theorem TopologicalSpace.isPSpace_tfae_of_completelyRegularSpace [CompletelyRegularSpace X] :
    List.TFAE [IsPSpace X, ∀ Z ∈ zeroSets X, IsOpen Z, ∀ Z ∈ zeroSets X, IsClopen Z,
      Ring.IsVonNeumannRegular C(X, ℝ), Ring.KrullDimLE 0 C(X, ℝ),
      ∀ I : Ideal C(X, ℝ), I.IsRadical, ∀ I : Ideal C(X, ℝ), I.IsZIdeal,
      ∀ I : Ideal C(X, ℝ), ContinuousMap.IsZeroSetZIdeal I] := by
  tfae_have 1 → 3 := fun _ _ hZ ↦ IsPSpace.isClopen_of_mem_zeroSets hZ
  tfae_have 3 → 4 := ContinuousMap.isVonNeumannRegular_of_forall_zeroSets_isClopen
  tfae_have 4 → 2 := fun h _ hZ ↦ isOpen_of_mem_zeroSets_of_isVonNeumannRegular h hZ
  tfae_have 2 → 1 := isPSpace_of_forall_zeroSets_isOpen
  tfae_have 4 → 5 := krullDimLE_zero_of_isVonNeumannRegular
  tfae_have 5 → 4 := fun hdim ↦
    ((Ring.isVonNeumannRegular_comm_tfae C(X, ℝ)).out 3 1 rfl rfl).mp ⟨inferInstance, hdim⟩
  tfae_have 4 ↔ 6 := (Ring.isVonNeumannRegular_comm_tfae C(X, ℝ)).out 1 2 rfl rfl
  tfae_have 4 ↔ 7 := (Ring.isVonNeumannRegular_comm_tfae C(X, ℝ)).out 1 4 rfl rfl
  tfae_have 7 ↔ 8 := forall_congr' fun _ ↦ ContinuousMap.isZIdeal_iff_isZeroSetZIdeal
  tfae_finish

/-- For every type $D$, $C(L(D), \mathbb{R})$ on `OnePointLindelof D` is von Neumann regular. -/
theorem TopologicalSpace.OnePointLindelof.isVonNeumannRegular_continuousMap (D : Type*) :
    Ring.IsVonNeumannRegular C(OnePointLindelof D, ℝ) :=
  ContinuousMap.isVonNeumannRegular_of_forall_zeroSets_isClopen fun _ hZ ↦
    IsPSpace.isClopen_of_mem_zeroSets hZ

/-- Not every ideal of $C(\mathbb{R}, \mathbb{R})$ is a zero-set $z$-ideal. -/
theorem ContinuousMap.exists_not_isZeroSetZIdeal_real :
    ∃ I : Ideal C(ℝ, ℝ), ¬ ContinuousMap.IsZeroSetZIdeal I := by
  by_contra! hall
  exact Real.not_isPSpace (((isPSpace_tfae_of_completelyRegularSpace ℝ).out 8 1 rfl rfl).mp hall)

private lemma exists_clopen_split_infinite [T35Space X] [IsPSpace X] {S : Set X}
    (hS_clopen : IsClopen S) (hS_inf : S.Infinite) :
    ∃ W : Set X, IsClopen W ∧ W.Nonempty ∧ W ⊆ S ∧ (S \ W).Infinite := by
  obtain ⟨x₁, hx₁S⟩ := hS_inf.nonempty
  obtain ⟨x₂, hx₂S, hx₂_ne⟩ := (hS_inf.sdiff (Set.finite_singleton x₁)).nonempty
  obtain ⟨U₁, U₂, hU₁o, _, hx₁U₁, hx₂U₂, hdisj⟩ := t2_separation fun h : x₁ = x₂ ↦ hx₂_ne (h ▸ rfl)
  obtain ⟨g, hg_cont, hgx₁, hg_compl⟩ :=
    CompletelyRegularSpace.completely_regular_isOpen x₁ (S ∩ U₁)
      (hS_clopen.2.inter hU₁o) ⟨hx₁S, hx₁U₁⟩
  let φ : C(X, ℝ) := ⟨fun y ↦ (g y : ℝ), continuous_subtypeVal.comp hg_cont⟩
  let Z : Set X := φ.zeroSet
  have hZ_clopen : IsClopen Z := IsPSpace.isClopen_of_mem_zeroSets ⟨φ, rfl⟩
  have hx₁Z : x₁ ∈ Z := congrArg Subtype.val hgx₁
  have hZ_sub : Z ⊆ S ∩ U₁ := fun y hyZ ↦ by
    by_contra hy_not
    have h1 : φ y = 1 := congrArg Subtype.val (hg_compl hy_not)
    exact one_ne_zero (h1.symm.trans (ContinuousMap.mem_zeroSet_iff.mp hyZ))
  by_cases hSZ_inf : (S \ Z).Infinite
  · exact ⟨Z, hZ_clopen, ⟨x₁, hx₁Z⟩, hZ_sub.trans Set.inter_subset_left, hSZ_inf⟩
  · have hZ_inf : Z.Infinite := fun hZ_fin ↦ hS_inf
      ((Set.union_sdiff_cancel (hZ_sub.trans Set.inter_subset_left)).symm ▸
        hZ_fin.union (Set.not_infinite.mp hSZ_inf))
    let W : Set X := S \ Z
    have hx₂W : x₂ ∈ W :=
      ⟨hx₂S, fun hx₂Z ↦ Set.disjoint_left.mp hdisj (hZ_sub hx₂Z).2 hx₂U₂⟩
    have hSW_eq : S \ W = Z := by
      ext y; simp only [W, Set.mem_sdiff, not_and, not_not]
      exact ⟨fun ⟨hyS, hy⟩ ↦ hy hyS, fun hyZ ↦ ⟨(hZ_sub hyZ).1, fun _ ↦ hyZ⟩⟩
    exact ⟨W, IsClopen.diff hS_clopen hZ_clopen, ⟨x₂, hx₂W⟩, Set.sdiff_subset, hSW_eq ▸ hZ_inf⟩

/-- Every pseudocompact Tychonoff ($T_{3\frac{1}{2}}$) $P$-space is finite. -/
theorem TopologicalSpace.IsPSpace.finite_of_isPseudocompact [T35Space X] [IsPSpace X]
    [IsPseudocompact X] : Finite X := by
  classical
  by_contra hinf
  have : Infinite X := not_finite_iff_infinite.mp hinf
  let State : Type _ := {S : Set X // IsClopen S ∧ S.Infinite}
  let step (st : State) :
      {W : Set X // IsClopen W ∧ W.Nonempty ∧ W ⊆ st.val ∧ (st.val \ W).Infinite} :=
    let h := exists_clopen_split_infinite st.property.1 st.property.2
    ⟨Classical.choose h, Classical.choose_spec h⟩
  let recState : ℕ → State :=
    Nat.rec ⟨Set.univ, isClopen_univ, Set.infinite_univ⟩ fun _ st ↦
      ⟨st.val \ (step st).val, IsClopen.diff st.property.1 (step st).property.1,
        (step st).property.2.2.2⟩
  let W : ℕ → Set X := fun n ↦ (step (recState n)).val
  have hW_clopen : ∀ n, IsClopen (W n) := fun n ↦ (step (recState n)).property.1
  have hW_ne : ∀ n, (W n).Nonempty := fun n ↦ (step (recState n)).property.2.1
  have hrec_anti : Antitone (fun n ↦ (recState n).val) :=
    antitone_nat_of_succ_le fun _ ↦ Set.sdiff_subset
  have hW_disj : Pairwise (fun m n ↦ Disjoint (W m) (W n)) := by
    have hlt : ∀ {m n : ℕ}, m < n → Disjoint (W m) (W n) := fun {m n} hmn ↦
      Set.disjoint_left.mpr fun y hym hyn ↦
        (hrec_anti (Nat.succ_le_of_lt hmn) ((step (recState n)).property.2.2.1 hyn)).2 hym
    exact fun m n hmn ↦ (lt_or_gt_of_ne hmn).elim hlt fun h ↦ (hlt h).symm
  have hUnion_closed : IsClosed (⋃ n : ℕ, W n) :=
    (isPSpace_iff_forall_isClosed_iUnion.mp ‹_›) W fun n ↦ (hW_clopen n).1
  let f : X → ℝ := fun x ↦
    if hx : x ∈ ⋃ n : ℕ, W n then ((Classical.choose (Set.mem_iUnion.mp hx) : ℕ) : ℝ) else 0
  have hf_on_W : ∀ k x, x ∈ W k → f x = (k : ℝ) := fun k x hxk ↦ by
    have hx : x ∈ ⋃ n : ℕ, W n := Set.mem_iUnion.mpr ⟨k, hxk⟩
    have hxm : x ∈ W (Classical.choose (Set.mem_iUnion.mp hx)) :=
      Classical.choose_spec (Set.mem_iUnion.mp hx)
    have heq : Classical.choose (Set.mem_iUnion.mp hx) = k := by
      by_contra hne; exact Set.disjoint_left.mp (hW_disj hne) hxm hxk
    dsimp only [f]; split_ifs; exact congrArg Nat.cast heq
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx : x ∈ ⋃ n : ℕ, W n
    · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      exact (continuousAt_const (y := (k : ℝ))).congr <|
        Filter.eventuallyEq_of_mem ((hW_clopen k).2.mem_nhds hxk) fun y hyk ↦ (hf_on_W k y hyk).symm
    · exact (continuousAt_const (y := (0 : ℝ))).congr <|
        Filter.eventuallyEq_of_mem (hUnion_closed.isOpen_compl.mem_nhds hx) fun y hy ↦ by
          dsimp only [f]; split_ifs with h; · exact False.elim (hy h)
          · rfl
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    (IsPseudocompact.isBounded_range ⟨f, hf_cont⟩)
  obtain ⟨n, hn⟩ := exists_nat_gt (max R 0)
  obtain ⟨xn, hxn⟩ := hW_ne n
  have hle : dist (n : ℝ) 0 ≤ R := Metric.mem_closedBall.mp (hR ⟨xn, hf_on_W n xn hxn⟩)
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)] at hle
  linarith [le_max_left R 0]

/-- Every pseudocompact Tychonoff ($T_{3\frac{1}{2}}$) $P$-space carries the discrete topology. -/
theorem TopologicalSpace.IsPSpace.discreteTopology_of_isPseudocompact [T35Space X] [IsPSpace X]
    [IsPseudocompact X] : DiscreteTopology X := by
  have : Finite X := IsPSpace.finite_of_isPseudocompact
  exact Finite.instDiscreteTopology

namespace BoundedContinuousFunction

/-- Canonical ring isomorphism $C_b(Y, \mathbb{R}) \simeq+* C(\beta Y, \mathbb{R})$ induced by
Stone--Čech extension along `stoneCechUnit : Y → StoneCech Y`. -/
@[expose] noncomputable def stoneCechContinuousMapRingEquiv (Y : Type*) [TopologicalSpace Y] :
    (Y →ᵇ ℝ) ≃+* C(StoneCech Y, ℝ) :=
  let extMap (f : Y →ᵇ ℝ) : C(StoneCech Y, ℝ) :=
    let g : Y → Set.Icc (-‖f‖) ‖f‖ := fun y ↦
      ⟨f y, abs_le.mp (Real.norm_eq_abs (f y) ▸ f.norm_coe_le_norm y)⟩
    have hg : Continuous g := f.continuous.subtype_mk _
    ⟨fun z ↦ (stoneCechExtend (β := Set.Icc (-‖f‖) ‖f‖) hg z).val,
      continuous_subtypeVal.comp (continuous_stoneCechExtend (β := Set.Icc (-‖f‖) ‖f‖) hg)⟩
  have hext (f : Y →ᵇ ℝ) (y : Y) : extMap f (stoneCechUnit y) = f y :=
    congrArg Subtype.val (stoneCechExtend_stoneCechUnit _ y)
  { toFun := extMap
    invFun := fun G ↦ (mkOfCompact G).compContinuous ⟨stoneCechUnit, continuous_stoneCechUnit⟩
    left_inv := fun f ↦ by ext y; exact hext f y
    right_inv := fun G ↦ DFunLike.coe_injective <|
      stoneCech_hom_ext (extMap _).continuous G.continuous <| funext fun y ↦ hext _ y
    map_mul' := fun f g ↦ DFunLike.coe_injective <|
      stoneCech_hom_ext (extMap (f * g)).continuous ((extMap f * extMap g).continuous) <|
        funext fun y ↦ by
          simp only [Function.comp_apply, mul_apply, hext]
    map_add' := fun f g ↦ DFunLike.coe_injective <|
      stoneCech_hom_ext (extMap (f + g)).continuous ((extMap f + extMap g).continuous) <|
        funext fun y ↦ by
          simp only [Function.comp_apply, add_apply, hext] }

/-- Evaluating the Stone--Čech extension `stoneCechContinuousMapRingEquiv Y f` at
`stoneCechUnit y` recovers `f y`. -/
@[simp, grind =]
theorem stoneCechContinuousMapRingEquiv_apply_stoneCechUnit {Y : Type*} [TopologicalSpace Y]
    (f : Y →ᵇ ℝ) (y : Y) :
    stoneCechContinuousMapRingEquiv Y f (stoneCechUnit y) = f y :=
  congrArg Subtype.val (stoneCechExtend_stoneCechUnit _ y)

/-- Pointwise evaluation formula for `(stoneCechContinuousMapRingEquiv Y).symm`. -/
@[simp, grind =]
theorem stoneCechContinuousMapRingEquiv_symm_apply {Y : Type*} [TopologicalSpace Y]
    (G : C(StoneCech Y, ℝ)) (y : Y) :
    (stoneCechContinuousMapRingEquiv Y).symm G y = G (stoneCechUnit y) := rfl

/-- For a Tychonoff ($T_{3\frac{1}{2}}$) space $X$, the ring $C_b(X, \mathbb{R})$ (`X →ᵇ ℝ`) of
bounded continuous real-valued functions is von Neumann regular if and only if $X$ is finite. -/
theorem isVonNeumannRegular_iff_finite [T35Space X] :
    Ring.IsVonNeumannRegular (X →ᵇ ℝ) ↔ Finite X := by
  refine ⟨fun hvnr ↦ ?_, fun hfin ↦ ?_⟩
  · have hvnr_beta : Ring.IsVonNeumannRegular C(StoneCech X, ℝ) :=
      (stoneCechContinuousMapRingEquiv X).isVonNeumannRegular_iff.mp hvnr
    have : IsPSpace (StoneCech X) :=
      ((isPSpace_tfae_of_completelyRegularSpace (StoneCech X)).out 4 1 rfl rfl).mp hvnr_beta
    have : Finite (StoneCech X) := IsPSpace.finite_of_isPseudocompact
    exact Finite.of_injective (stoneCechUnit : X → StoneCech X) isEmbedding_stoneCechUnit.injective
  · have : Finite X := hfin
    have : DiscreteTopology X := Finite.instDiscreteTopology
    have : CompactSpace X := Finite.compactSpace
    let e : (X →ᵇ ℝ) ≃+* C(X, ℝ) := ⟨⟨BoundedContinuousFunction.toContinuousMap, mkOfCompact,
      fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    exact e.isVonNeumannRegular_iff.mpr <|
      ContinuousMap.isVonNeumannRegular_of_forall_zeroSets_isClopen fun _ hZ ↦
        IsPSpace.isClopen_of_mem_zeroSets hZ

end BoundedContinuousFunction

end GillmanJerison
