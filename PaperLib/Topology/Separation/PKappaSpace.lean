module

public import PaperLib.Topology.Separation.PSpace
public import Mathlib.Order.Filter.CardinalInter

/-!
# $P_\kappa$-Points and $P_\kappa$-Spaces

This module develops the general-cardinal theory of $P_\kappa$-points
(`TopologicalSpace.IsPKappaPoint`) and $P_\kappa$-spaces (`TopologicalSpace.IsPKappaSpace`),
extending $P$-points and $P$-spaces (`PaperLib.Topology.Separation.PSpace`) from countable
intersections ($\kappa = \aleph_1$) to intersections of families of cardinality strictly below an
arbitrary cardinal $\kappa$:

1. **$P_\kappa$-points (`TopologicalSpace.IsPKappaPoint`)**: neighborhood-filter intersections of
   cardinality $< \kappa$, equivalence with `CardinalInterFilter (𝓝 x) κ`, indexed and open
   neighborhood characterizations (`TopologicalSpace.isPKappaPoint_tfae`), universal validity at
   $\kappa = \aleph_0$, downward cardinal monotonicity, isolated-point sufficiency, and the exact
   bridge `IsPKappaPoint ℵ₁ x ↔ IsPPoint x`.
2. **$P_\kappa$-spaces (`TopologicalSpace.IsPKappaSpace`)**: six-way equivalence
   (`TopologicalSpace.isPKappaSpace_tfae`) among open set-family intersections, indexed open
   intersections, closed set-family unions, indexed closed unions, pointwise $P_\kappa$-points, and
   pointwise `CardinalInterFilter` neighborhood filters; downward monotonicity, $\aleph_0$,
   discrete, and indiscrete instances, and `IsPKappaSpace ℵ₁ X ↔ IsPSpace X`.
3. **Structural permanence and topological groups**: pullback along inducing maps (including
   subspaces), pushforward along quotient maps, homeomorphism invariance
   (`Homeomorph.isPKappaSpace_iff`), binary products, indexed disjoint unions, and identity-element
   characterizations on topological groups (`TopologicalSpace.isPKappaSpace_iff_isPKappaPoint_one`,
   `TopologicalSpace.isPKappaSpace_iff_cardinalInterFilter_nhds_one`).
4. **Small-subset closedness and discreteness in $T_1$ $P_\kappa$-spaces**: in a $T_1$
   $P_\kappa$-space $X$, every subset $S \subseteq X$ with `#S < κ` is closed and discrete
   (`TopologicalSpace.IsPKappaSpace.isClosed_of_card_lt`,
   `TopologicalSpace.IsPKappaSpace.isDiscrete_of_card_lt`,
   `TopologicalSpace.IsPKappaSpace.discreteTopology_subtype_of_card_lt`), so a $T_1$ space with
   `#X < κ` is a $P_\kappa$-space iff it is discrete
   (`TopologicalSpace.isPKappaSpace_iff_discreteTopology_of_card_lt`).
5. **Nontrivial Tychonoff and sharpness witnesses**: the non-discrete Tychonoff $P_{\aleph_1}$-space
   `OnePointLindelof ℝ`, failure of $P_{\aleph_1}$ on Euclidean $\mathbb{R}$, failure of
   $P_{(|L(\mathbb{R})|)^+}$ and non-closedness of $\mathbb{R} \subseteq L(\mathbb{R})$ on
   `OnePointLindelof ℝ`, and indiscrete `Fin 2` demonstrating necessity of `T1Space`.

## Main declarations

- `TopologicalSpace.IsPKappaPoint`, `TopologicalSpace.isPKappaPoint_iff`,
  `TopologicalSpace.isPKappaPoint_iff_cardinalInterFilter`,
  `TopologicalSpace.isPKappaPoint_iff_forall_iInter_mem_nhds`,
  `TopologicalSpace.isPKappaPoint_tfae`, `TopologicalSpace.isPKappaPoint_aleph0`,
  `TopologicalSpace.IsPKappaPoint.mono`, `TopologicalSpace.isPKappaPoint_aleph_one_iff_isPPoint`.
- `TopologicalSpace.IsPKappaSpace`, `TopologicalSpace.isPKappaSpace_iff`,
  `TopologicalSpace.IsPKappaSpace.isOpen_iInter_of_card_lt`,
  `TopologicalSpace.IsPKappaSpace.isClosed_sUnion_of_card_lt`,
  `TopologicalSpace.IsPKappaSpace.isClosed_iUnion_of_card_lt`,
  `TopologicalSpace.isPKappaSpace_iff_forall_isPKappaPoint`,
  `TopologicalSpace.isPKappaSpace_iff_forall_cardinalInterFilter_nhds`,
  `TopologicalSpace.isPKappaSpace_tfae`.
- `TopologicalSpace.IsPKappaSpace.mono`, `TopologicalSpace.instIsPKappaSpaceAleph0`,
  `TopologicalSpace.IsPKappaSpace.of_discreteTopology`,
  `TopologicalSpace.isPKappaSpace_aleph_one_iff_isPSpace`,
  `Topology.IsInducing.isPKappaSpace`, `Homeomorph.isPKappaSpace_iff`,
  `TopologicalSpace.isPKappaSpace_iff_isPKappaPoint_one`,
  `TopologicalSpace.isPKappaSpace_iff_cardinalInterFilter_nhds_one`.
- `TopologicalSpace.IsPKappaSpace.isClosed_of_card_lt`,
  `TopologicalSpace.IsPKappaSpace.discreteTopology_subtype_of_card_lt`,
  `TopologicalSpace.IsPKappaSpace.isDiscrete_of_card_lt`,
  `TopologicalSpace.isPKappaSpace_iff_discreteTopology_of_card_lt`.
- `TopologicalSpace.instIsPKappaSpaceAlephOneOnePointLindelof`,
  `TopologicalSpace.exists_t35Space_isPKappaSpace_aleph_one_not_discrete`,
  `TopologicalSpace.not_isPKappaSpace_aleph_one_real`,
  `TopologicalSpace.not_isPKappaSpace_succ_card_onePointLindelof_real`.

## References

* Ol'ga Sipacheva, *Extremally Disconnected Groups of Measurable Cardinality*, arXiv:2104.11822
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Cardinal Filter Set Topology

universe u

namespace TopologicalSpace

/-! ### 1. $P_\kappa$-points -/

section PKappaPoint

/-- A point $x$ of a topological space $X$ is a *$P_\kappa$-point* (for a cardinal $\kappa$) if
every family $\mathcal{S}$ of neighborhoods of $x$ with $|\mathcal{S}| < \kappa$ has intersection
$\bigcap \mathcal{S} \in \mathcal{N}(x)$. -/
def IsPKappaPoint (κ : Cardinal.{u}) {X : Type u} [TopologicalSpace X] (x : X) : Prop :=
  ∀ ⦃𝒮 : Set (Set X)⦄, #𝒮 < κ → (∀ S ∈ 𝒮, S ∈ 𝓝 x) → ⋂₀ 𝒮 ∈ 𝓝 x

/-- Explicit definitional unfolding of `TopologicalSpace.IsPKappaPoint`. -/
lemma isPKappaPoint_def (κ : Cardinal.{u}) {X : Type u} [TopologicalSpace X] (x : X) :
    IsPKappaPoint κ x =
      (∀ ⦃𝒮 : Set (Set X)⦄, #𝒮 < κ → (∀ S ∈ 𝒮, S ∈ 𝓝 x) → ⋂₀ 𝒮 ∈ 𝓝 x) :=
  rfl

/-- Equivalence characterization of `TopologicalSpace.IsPKappaPoint`. -/
@[simp, grind =]
theorem isPKappaPoint_iff {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X] {x : X} :
    IsPKappaPoint κ x ↔ ∀ ⦃𝒮 : Set (Set X)⦄, #𝒮 < κ → (∀ S ∈ 𝒮, S ∈ 𝓝 x) → ⋂₀ 𝒮 ∈ 𝓝 x :=
  Iff.rfl

/-- If $x \in X$ is a $P_\kappa$-point, then its neighborhood filter `𝓝 x` satisfies
`CardinalInterFilter (𝓝 x) κ`. -/
theorem IsPKappaPoint.cardinalInterFilter {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    {x : X} (hx : IsPKappaPoint κ x) : CardinalInterFilter (𝓝 x) κ :=
  ⟨fun _ h𝒮 hmem ↦ hx h𝒮 hmem⟩

/-- If `𝓝 x` satisfies `CardinalInterFilter (𝓝 x) κ`, then $x$ is a $P_\kappa$-point of $X$. -/
theorem IsPKappaPoint.of_cardinalInterFilter {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    {x : X} (h : CardinalInterFilter (𝓝 x) κ) : IsPKappaPoint κ x :=
  fun 𝒮 h𝒮 hmem ↦ h.cardinal_sInter_mem 𝒮 h𝒮 hmem

/-- A point $x \in X$ is a $P_\kappa$-point if and only if `𝓝 x` satisfies
`CardinalInterFilter (𝓝 x) κ`. -/
theorem isPKappaPoint_iff_cardinalInterFilter {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    {x : X} : IsPKappaPoint κ x ↔ CardinalInterFilter (𝓝 x) κ :=
  ⟨IsPKappaPoint.cardinalInterFilter, IsPKappaPoint.of_cardinalInterFilter⟩

/-- Indexed-intersection characterization of `IsPKappaPoint`: $x \in X$ is a $P_\kappa$-point iff
every family $(S_i)_{i \in \iota}$ of neighborhoods of $x$ indexed by `#ι < κ` has intersection in
`𝓝 x`. -/
theorem isPKappaPoint_iff_forall_iInter_mem_nhds {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] {x : X} :
    IsPKappaPoint κ x ↔
      ∀ {ι : Type u}, #ι < κ → ∀ S : ι → Set X, (∀ i, S i ∈ 𝓝 x) → (⋂ i, S i) ∈ 𝓝 x := by
  refine ⟨fun hx _ hι S hS ↦ ?_, fun h 𝒮 h𝒮 hmem ↦ ?_⟩
  · have := hx.cardinalInterFilter
    exact (Filter.cardinal_iInter_mem hι).mpr hS
  · rw [Set.sInter_eq_iInter]
    exact h h𝒮 Subtype.val fun S ↦ hmem S.val S.property

/-- Open-neighborhood characterization of `IsPKappaPoint`: $x \in X$ is a $P_\kappa$-point iff
every family $(U_i)_{i \in \iota}$ of open neighborhoods of $x$ with `#ι < κ` has intersection in
`𝓝 x`. -/
theorem isPKappaPoint_iff_forall_isOpen_iInter_mem_nhds {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] {x : X} :
    IsPKappaPoint κ x ↔
      ∀ {ι : Type u}, #ι < κ →
        ∀ U : ι → Set X, (∀ i, IsOpen (U i) ∧ x ∈ U i) → (⋂ i, U i) ∈ 𝓝 x := by
  rw [isPKappaPoint_iff_forall_iInter_mem_nhds]
  refine ⟨fun h _ hι U hU ↦ h hι U fun i ↦ (hU i).1.mem_nhds (hU i).2, fun h _ hι S hS ↦ ?_⟩
  choose U hUS hUo hxU using fun i ↦ mem_nhds_iff.mp (hS i)
  exact Filter.mem_of_superset (h hι U fun i ↦ ⟨hUo i, hxU i⟩) (Set.iInter_mono hUS)

/-- Four-way characterization of $P_\kappa$-points via set-family neighborhood intersections,
`CardinalInterFilter (𝓝 x) κ`, indexed neighborhood intersections, and indexed open-neighborhood
intersections. -/
theorem isPKappaPoint_tfae (κ : Cardinal.{u}) {X : Type u} [TopologicalSpace X] (x : X) :
    List.TFAE [IsPKappaPoint κ x,
      CardinalInterFilter (𝓝 x) κ,
      ∀ {ι : Type u}, #ι < κ → ∀ S : ι → Set X, (∀ i, S i ∈ 𝓝 x) → (⋂ i, S i) ∈ 𝓝 x,
      ∀ {ι : Type u}, #ι < κ →
        ∀ U : ι → Set X, (∀ i, IsOpen (U i) ∧ x ∈ U i) → (⋂ i, U i) ∈ 𝓝 x] := by
  tfae_have 1 ↔ 2 := isPKappaPoint_iff_cardinalInterFilter
  tfae_have 1 ↔ 3 := isPKappaPoint_iff_forall_iInter_mem_nhds
  tfae_have 1 ↔ 4 := isPKappaPoint_iff_forall_isOpen_iInter_mem_nhds
  tfae_finish

section PointProperties

variable {X : Type u} [TopologicalSpace X]

/-- Every point of a topological space is a $P_{\aleph_0}$-point. -/
theorem isPKappaPoint_aleph0 (x : X) : IsPKappaPoint ℵ₀ x :=
  IsPKappaPoint.of_cardinalInterFilter (Filter.cardinalInterFilter_aleph0 (𝓝 x))

/-- Downward monotonicity of `IsPKappaPoint` in the cardinal bound $\kappa$. -/
theorem IsPKappaPoint.mono {κ μ : Cardinal.{u}} {x : X} (hμκ : μ ≤ κ)
    (hx : IsPKappaPoint κ x) : IsPKappaPoint μ x :=
  fun _ h𝒮 hmem ↦ hx (h𝒮.trans_le hμκ) hmem

/-- Every isolated point ($\{x\}$ open in $X$) is a $P_\kappa$-point for every cardinal $\kappa$. -/
theorem IsPKappaPoint.of_isOpen_singleton {κ : Cardinal.{u}} {x : X}
    (hx : IsOpen ({x} : Set X)) : IsPKappaPoint κ x :=
  fun _ _ hmem ↦ Filter.mem_of_superset (hx.mem_nhds rfl)
    (Set.singleton_subset_iff.mpr (Set.mem_sInter.mpr fun S hS ↦ mem_of_mem_nhds (hmem S hS)))

/-- A point $x \in X$ is a $P_{\aleph_1}$-point if and only if $x$ is a $P$-point of $X$. -/
theorem isPKappaPoint_aleph_one_iff_isPPoint {x : X} : IsPKappaPoint ℵ₁ x ↔ IsPPoint x :=
  isPKappaPoint_iff_cardinalInterFilter.trans
    (cardinalInterFilter_aleph_one_iff.trans isPPoint_iff_countableInterFilter.symm)

end PointProperties

end PKappaPoint

/-! ### 2. $P_\kappa$-spaces and six-way equivalence -/

section PKappaSpace

/-- A topological space $X$ is a *$P_\kappa$-space* (for a cardinal $\kappa$) if the intersection
$\bigcap \mathcal{S}$ of every family $\mathcal{S}$ of open subsets of $X$ satisfying
$|\mathcal{S}| < \kappa$ is open in $X$. -/
class IsPKappaSpace (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : Prop where
  /-- Intersections of fewer than $\kappa$ open subsets of $X$ are open. -/
  isOpen_sInter_of_card_lt : ∀ ⦃𝒮 : Set (Set X)⦄, #𝒮 < κ → (∀ U ∈ 𝒮, IsOpen U) → IsOpen (⋂₀ 𝒮)

/-- Equivalence characterization of `TopologicalSpace.IsPKappaSpace`. -/
@[grind =]
theorem isPKappaSpace_iff {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X] :
    IsPKappaSpace κ X ↔ ∀ ⦃𝒮 : Set (Set X)⦄, #𝒮 < κ → (∀ U ∈ 𝒮, IsOpen U) → IsOpen (⋂₀ 𝒮) :=
  ⟨fun h ↦ h.isOpen_sInter_of_card_lt, fun h ↦ ⟨h⟩⟩

/-- In a $P_\kappa$-space $X$, the intersection $\bigcap_{i \in \iota} U_i$ of any family of open
sets indexed by `#ι < κ` is open. -/
theorem IsPKappaSpace.isOpen_iInter_of_card_lt {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] [IsPKappaSpace κ X] {ι : Type u} (hι : #ι < κ) {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) : IsOpen (⋂ i, U i) := by
  rw [← Set.sInter_range U]
  refine IsPKappaSpace.isOpen_sInter_of_card_lt (Cardinal.mk_range_le.trans_lt hι) ?_
  rintro _ ⟨i, rfl⟩
  exact hU i

/-- In a $P_\kappa$-space $X$, any bounded intersection $\bigcap_{i \in I} U_i$ of open subsets over
a set $I$ with `#I < κ` is open. -/
theorem IsPKappaSpace.isOpen_biInter_of_card_lt {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] [IsPKappaSpace κ X] {ι : Type u} {I : Set ι} (hI : #I < κ)
    {U : ι → Set X} (hU : ∀ i ∈ I, IsOpen (U i)) : IsOpen (⋂ i ∈ I, U i) := by
  rw [Set.biInter_eq_iInter]
  exact IsPKappaSpace.isOpen_iInter_of_card_lt hI fun i ↦ hU i.val i.property

/-- $X$ is a $P_\kappa$-space iff every intersection of open subsets indexed by `#ι < κ` is open. -/
theorem isPKappaSpace_iff_forall_isOpen_iInter {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] :
    IsPKappaSpace κ X ↔
      ∀ {ι : Type u}, #ι < κ → ∀ U : ι → Set X, (∀ i, IsOpen (U i)) → IsOpen (⋂ i, U i) :=
  ⟨fun h _ hι U hU ↦ @IsPKappaSpace.isOpen_iInter_of_card_lt κ X _ h _ hι U hU,
    fun h ↦ ⟨fun 𝒮 h𝒮 hU ↦ by
      rw [Set.sInter_eq_iInter]
      exact h h𝒮 Subtype.val fun U ↦ hU U.val U.property⟩⟩

/-- In a $P_\kappa$-space $X$, the union $\bigcup_{i \in \iota} F_i$ of any family of closed subsets
indexed by `#ι < κ` is closed. -/
theorem IsPKappaSpace.isClosed_iUnion_of_card_lt {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] [IsPKappaSpace κ X] {ι : Type u} (hι : #ι < κ) {F : ι → Set X}
    (hF : ∀ i, IsClosed (F i)) : IsClosed (⋃ i, F i) := by
  rw [← isOpen_compl_iff, Set.compl_iUnion]
  exact IsPKappaSpace.isOpen_iInter_of_card_lt hι fun i ↦ (hF i).isOpen_compl

/-- In a $P_\kappa$-space $X$, any bounded union $\bigcup_{i \in I} F_i$ of closed subsets over a
set $I$ with `#I < κ` is closed. -/
theorem IsPKappaSpace.isClosed_biUnion_of_card_lt {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] [IsPKappaSpace κ X] {ι : Type u} {I : Set ι} (hI : #I < κ)
    {F : ι → Set X} (hF : ∀ i ∈ I, IsClosed (F i)) : IsClosed (⋃ i ∈ I, F i) := by
  rw [Set.biUnion_eq_iUnion]
  exact IsPKappaSpace.isClosed_iUnion_of_card_lt hI fun i ↦ hF i.val i.property

/-- In a $P_\kappa$-space $X$, the union $\bigcup \mathcal{F}$ of any family $\mathcal{F}$ of closed
subsets with $|\mathcal{F}| < \kappa$ is closed. -/
theorem IsPKappaSpace.isClosed_sUnion_of_card_lt {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] [IsPKappaSpace κ X] {ℱ : Set (Set X)} (hℱ : #ℱ < κ)
    (hF : ∀ F ∈ ℱ, IsClosed F) : IsClosed (⋃₀ ℱ) := by
  rw [Set.sUnion_eq_iUnion]
  exact IsPKappaSpace.isClosed_iUnion_of_card_lt hℱ fun F ↦ hF F.val F.property

/-- $X$ is a $P_\kappa$-space iff every union of closed subsets indexed by `#ι < κ` is closed. -/
theorem isPKappaSpace_iff_forall_isClosed_iUnion {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] :
    IsPKappaSpace κ X ↔
      ∀ {ι : Type u}, #ι < κ → ∀ F : ι → Set X, (∀ i, IsClosed (F i)) → IsClosed (⋃ i, F i) := by
  rw [isPKappaSpace_iff_forall_isOpen_iInter]
  refine ⟨fun h _ hι F hF ↦ ?_, fun h _ hι U hU ↦ ?_⟩
  · rw [← isOpen_compl_iff, Set.compl_iUnion]
    exact h hι _ fun i ↦ (hF i).isOpen_compl
  · rw [← isClosed_compl_iff, Set.compl_iInter]
    exact h hι _ fun i ↦ (hU i).isClosed_compl

/-- $X$ is a $P_\kappa$-space iff the union $\bigcup \mathcal{F}$ of every family $\mathcal{F}$ of
closed subsets with $|\mathcal{F}| < \kappa$ is closed. -/
theorem isPKappaSpace_iff_forall_isClosed_sUnion {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] :
    IsPKappaSpace κ X ↔ ∀ ⦃ℱ : Set (Set X)⦄, #ℱ < κ → (∀ F ∈ ℱ, IsClosed F) → IsClosed (⋃₀ ℱ) := by
  rw [isPKappaSpace_iff_forall_isClosed_iUnion]
  refine ⟨fun h ℱ hℱ hF ↦ ?_, fun h _ hι F hF ↦ ?_⟩
  · rw [Set.sUnion_eq_iUnion]
    exact h hℱ Subtype.val fun F ↦ hF F.val F.property
  · rw [← Set.sUnion_range F]
    refine h (Cardinal.mk_range_le.trans_lt hι) ?_
    rintro _ ⟨i, rfl⟩
    exact hF i

/-- Every point of a $P_\kappa$-space is a $P_\kappa$-point. -/
theorem IsPKappaSpace.isPKappaPoint {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    [IsPKappaSpace κ X] (x : X) : IsPKappaPoint κ x :=
  isPKappaPoint_iff_forall_isOpen_iInter_mem_nhds.mpr fun hι _ hU ↦
    (IsPKappaSpace.isOpen_iInter_of_card_lt hι fun i ↦ (hU i).1).mem_nhds
      (Set.mem_iInter.mpr fun i ↦ (hU i).2)

/-- In a $P_\kappa$-space $X$, every neighborhood filter `𝓝 x` satisfies
`CardinalInterFilter (𝓝 x) κ`. -/
instance IsPKappaSpace.instCardinalInterFilterNhds {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] [IsPKappaSpace κ X] (x : X) : CardinalInterFilter (𝓝 x) κ :=
  (IsPKappaSpace.isPKappaPoint (κ := κ) x).cardinalInterFilter

/-- $X$ is a $P_\kappa$-space if and only if every point of $X$ is a $P_\kappa$-point. -/
theorem isPKappaSpace_iff_forall_isPKappaPoint {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] : IsPKappaSpace κ X ↔ ∀ x : X, IsPKappaPoint κ x :=
  ⟨fun h x ↦ @IsPKappaSpace.isPKappaPoint κ X _ h x,
    fun h ↦ ⟨fun _ h𝒮 hU ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦
      h x h𝒮 fun U hU𝒮 ↦ (hU U hU𝒮).mem_nhds (Set.mem_sInter.mp hx U hU𝒮)⟩⟩

/-- $X$ is a $P_\kappa$-space if and only if `CardinalInterFilter (𝓝 x) κ` holds at every
$x \in X$. -/
theorem isPKappaSpace_iff_forall_cardinalInterFilter_nhds {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] : IsPKappaSpace κ X ↔ ∀ x : X, CardinalInterFilter (𝓝 x) κ :=
  isPKappaSpace_iff_forall_isPKappaPoint.trans
    (forall_congr' fun _ ↦ isPKappaPoint_iff_cardinalInterFilter)

/-- Six-way characterization of $P_\kappa$-spaces unifying open set-family intersections
(`IsPKappaSpace κ X`), indexed open intersections, closed set-family unions, indexed closed unions,
pointwise $P_\kappa$-points, and pointwise `CardinalInterFilter` neighborhood filters. -/
theorem isPKappaSpace_tfae (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] :
    List.TFAE [IsPKappaSpace κ X,
      ∀ {ι : Type u}, #ι < κ → ∀ U : ι → Set X, (∀ i, IsOpen (U i)) → IsOpen (⋂ i, U i),
      ∀ ⦃ℱ : Set (Set X)⦄, #ℱ < κ → (∀ F ∈ ℱ, IsClosed F) → IsClosed (⋃₀ ℱ),
      ∀ {ι : Type u}, #ι < κ → ∀ F : ι → Set X, (∀ i, IsClosed (F i)) → IsClosed (⋃ i, F i),
      ∀ x : X, IsPKappaPoint κ x,
      ∀ x : X, CardinalInterFilter (𝓝 x) κ] := by
  tfae_have 1 ↔ 2 := isPKappaSpace_iff_forall_isOpen_iInter
  tfae_have 1 ↔ 3 := isPKappaSpace_iff_forall_isClosed_sUnion
  tfae_have 1 ↔ 4 := isPKappaSpace_iff_forall_isClosed_iUnion
  tfae_have 1 ↔ 5 := isPKappaSpace_iff_forall_isPKappaPoint
  tfae_have 1 ↔ 6 := isPKappaSpace_iff_forall_cardinalInterFilter_nhds
  tfae_finish

end PKappaSpace

/-! ### 3. Monotonicity, permanence, and topological groups -/

section Permanence

/-- Downward monotonicity of `IsPKappaSpace` in the cardinal bound $\kappa$. -/
theorem IsPKappaSpace.mono {X : Type u} [TopologicalSpace X] {κ μ : Cardinal.{u}} (hμκ : μ ≤ κ)
    [IsPKappaSpace κ X] : IsPKappaSpace μ X :=
  ⟨fun _ h𝒮 hU ↦ IsPKappaSpace.isOpen_sInter_of_card_lt (h𝒮.trans_le hμκ) hU⟩

/-- Every topological space is a $P_{\aleph_0}$-space. -/
instance instIsPKappaSpaceAleph0 (X : Type u) [TopologicalSpace X] : IsPKappaSpace ℵ₀ X :=
  isPKappaSpace_iff_forall_isPKappaPoint.mpr isPKappaPoint_aleph0

/-- Every discrete topological space is a $P_\kappa$-space for every cardinal $\kappa$. -/
instance IsPKappaSpace.of_discreteTopology (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] : IsPKappaSpace κ X :=
  ⟨fun _ _ _ ↦ isOpen_discrete _⟩

/-- Every type equipped with the indiscrete topology `⊤` is a $P_\kappa$-space for every cardinal
$\kappa$. -/
theorem isPKappaSpace_top (κ : Cardinal.{u}) (X : Type u) : @IsPKappaSpace κ X ⊤ := by
  let _ : TopologicalSpace X := ⊤
  refine ⟨fun 𝒮 _ hU ↦ ?_⟩
  by_cases hempty : (∅ : Set X) ∈ 𝒮
  · rw [Set.subset_empty_iff.mp (Set.sInter_subset_of_mem hempty)]
    exact isOpen_empty
  · have hall : ∀ U ∈ 𝒮, U = Set.univ := fun U hU𝒮 ↦
      ((TopologicalSpace.isOpen_top_iff U).mp (hU U hU𝒮)).resolve_left
        fun h0 ↦ hempty (h0 ▸ hU𝒮)
    have heq : ⋂₀ 𝒮 = Set.univ := Set.sInter_eq_univ.mpr hall
    rw [heq]
    exact isOpen_univ

/-- A topological space $X$ is a $P_{\aleph_1}$-space if and only if $X$ is a $P$-space. -/
theorem isPKappaSpace_aleph_one_iff_isPSpace {X : Type u} [TopologicalSpace X] :
    IsPKappaSpace ℵ₁ X ↔ IsPSpace X :=
  isPKappaSpace_iff_forall_isPKappaPoint.trans
    ((forall_congr' fun _ ↦ isPKappaPoint_aleph_one_iff_isPPoint).trans
      isPSpace_iff_forall_isPPoint.symm)

end Permanence

end TopologicalSpace

/-- Any topological inducing map into a $P_\kappa$-space pulls back the $P_\kappa$-space
property. -/
theorem Topology.IsInducing.isPKappaSpace {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {κ : Cardinal.{u}} [TopologicalSpace.IsPKappaSpace κ Y] {f : X → Y}
    (hf : Topology.IsInducing f) : TopologicalSpace.IsPKappaSpace κ X :=
  TopologicalSpace.isPKappaSpace_iff_forall_cardinalInterFilter_nhds.mpr fun x ↦ by
    rw [hf.nhds_eq_comap x]
    infer_instance

/-- Any topological quotient map out of a $P_\kappa$-space pushes forward the $P_\kappa$-space
property. -/
theorem Topology.IsQuotientMap.isPKappaSpace {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {κ : Cardinal.{u}} [TopologicalSpace.IsPKappaSpace κ X] {q : X → Y}
    (hq : Topology.IsQuotientMap q) : TopologicalSpace.IsPKappaSpace κ Y :=
  TopologicalSpace.isPKappaSpace_iff_forall_isOpen_iInter.mpr fun hι V hV ↦ by
    rw [← hq.isOpen_preimage, Set.preimage_iInter]
    exact TopologicalSpace.IsPKappaSpace.isOpen_iInter_of_card_lt hι fun i ↦
      hq.isOpen_preimage.mpr (hV i)

/-- Homeomorphisms preserve and reflect the $P_\kappa$-space property. -/
theorem Homeomorph.isPKappaSpace_iff {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {κ : Cardinal.{u}} :
    TopologicalSpace.IsPKappaSpace κ X ↔ TopologicalSpace.IsPKappaSpace κ Y :=
  ⟨fun hX ↦ @Topology.IsInducing.isPKappaSpace Y X _ _ κ hX _ e.symm.isInducing,
    fun hY ↦ @Topology.IsInducing.isPKappaSpace X Y _ _ κ hY _ e.isInducing⟩

namespace TopologicalSpace

section ConstructionsAndGroups

/-- Every subspace of a $P_\kappa$-space is a $P_\kappa$-space. -/
instance instIsPKappaSpaceSubtype {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    [IsPKappaSpace κ X] (S : Set X) : IsPKappaSpace κ S :=
  Topology.IsInducing.subtypeVal.isPKappaSpace

/-- Binary products of $P_\kappa$-spaces are $P_\kappa$-spaces. -/
instance instIsPKappaSpaceProd {κ : Cardinal.{u}} {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [IsPKappaSpace κ X] [IsPKappaSpace κ Y] : IsPKappaSpace κ (X × Y) :=
  isPKappaSpace_iff_forall_cardinalInterFilter_nhds.mpr fun p ↦ by
    rw [nhds_prod_eq, Filter.prod_eq_inf]
    infer_instance

/-- Indexed disjoint unions of $P_\kappa$-spaces are $P_\kappa$-spaces. -/
instance instIsPKappaSpaceSigma {κ : Cardinal.{u}} {ι : Type u} {Z : ι → Type u}
    [∀ j, TopologicalSpace (Z j)] [∀ j, IsPKappaSpace κ (Z j)] : IsPKappaSpace κ (Σ j, Z j) :=
  isPKappaSpace_iff_forall_isOpen_iInter.mpr fun hα W hW ↦
    isOpen_sigma_iff.mpr fun j ↦ by
      rw [Set.preimage_iInter]
      exact IsPKappaSpace.isOpen_iInter_of_card_lt hα fun i ↦ isOpen_sigma_iff.mp (hW i) j

/-- A topological group $G$ is a $P_\kappa$-space if and only if its identity element $1 \in G$ is
a $P_\kappa$-point. -/
@[to_additive /-- An additive topological group $G$ is a $P_\kappa$-space if and only if $0 \in G$
is a $P_\kappa$-point. -/]
theorem isPKappaSpace_iff_isPKappaPoint_one {κ : Cardinal.{u}} {G : Type u} [TopologicalSpace G]
    [Group G] [IsTopologicalGroup G] : IsPKappaSpace κ G ↔ IsPKappaPoint κ (1 : G) := by
  rw [isPKappaSpace_iff_forall_cardinalInterFilter_nhds, isPKappaPoint_iff_cardinalInterFilter]
  refine ⟨fun h ↦ h 1, fun h1 g ↦ ?_⟩
  have hnhds : 𝓝 g = Filter.map (g * ·) (𝓝 (1 : G)) := by simp
  rw [hnhds]
  infer_instance

/-- A topological group $G$ is a $P_\kappa$-space if and only if `CardinalInterFilter (𝓝 1) κ`
holds at $1 \in G$. -/
@[to_additive /-- An additive topological group $G$ is a $P_\kappa$-space if and only if
`CardinalInterFilter (𝓝 0) κ` holds at $0 \in G$. -/]
theorem isPKappaSpace_iff_cardinalInterFilter_nhds_one {κ : Cardinal.{u}} {G : Type u}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    IsPKappaSpace κ G ↔ CardinalInterFilter (𝓝 (1 : G)) κ :=
  isPKappaSpace_iff_isPKappaPoint_one.trans isPKappaPoint_iff_cardinalInterFilter

end ConstructionsAndGroups

/-! ### 4. Closedness and discreteness of subsets of cardinality $< \kappa$ in $T_1$ spaces -/

section SmallSubsets

/-- In a $T_1$ $P_\kappa$-space $X$, every subset $S \subseteq X$ with `#S < κ` is closed in $X$. -/
theorem IsPKappaSpace.isClosed_of_card_lt {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    [T1Space X] [IsPKappaSpace κ X] {S : Set X} (hS : #S < κ) : IsClosed S := by
  have heq : S = ⋃ x : S, ({x.val} : Set X) := by
    ext y
    simp
  rw [heq]
  exact IsPKappaSpace.isClosed_iUnion_of_card_lt hS fun _ ↦ isClosed_singleton

/-- In a $T_1$ $P_\kappa$-space $X$, every subset $S \subseteq X$ with `#S < κ` carries the discrete
subspace topology. -/
theorem IsPKappaSpace.discreteTopology_subtype_of_card_lt {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] [T1Space X] [IsPKappaSpace κ X] {S : Set X} (hS : #S < κ) :
    DiscreteTopology S := by
  refine discreteTopology_iff_forall_isClosed.mpr fun T ↦ ?_
  have hcard : #(Subtype.val '' T : Set X) < κ :=
    (Cardinal.mk_le_mk_of_subset (Subtype.coe_image_subset S T)).trans_lt hS
  have hclosed : IsClosed (Subtype.val '' T : Set X) :=
    IsPKappaSpace.isClosed_of_card_lt hcard
  exact isClosed_induced_iff.mpr
    ⟨Subtype.val '' T, hclosed, Set.preimage_image_eq T Subtype.val_injective⟩

/-- In a $T_1$ $P_\kappa$-space $X$, every subset $S \subseteq X$ with `#S < κ` is a discrete
subset of $X$. -/
theorem IsPKappaSpace.isDiscrete_of_card_lt {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    [T1Space X] [IsPKappaSpace κ X] {S : Set X} (hS : #S < κ) : IsDiscrete S :=
  ⟨IsPKappaSpace.discreteTopology_subtype_of_card_lt hS⟩

/-- A $T_1$ topological space $X$ satisfying `#X < κ` is a $P_\kappa$-space if and only if $X$
carries the discrete topology. -/
theorem isPKappaSpace_iff_discreteTopology_of_card_lt {X : Type u} [TopologicalSpace X]
    [T1Space X] {κ : Cardinal.{u}} (hX : #X < κ) : IsPKappaSpace κ X ↔ DiscreteTopology X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ IsPKappaSpace.of_discreteTopology κ X⟩
  have hcard_univ : #(Set.univ : Set X) < κ := by
    rwa [Cardinal.mk_univ]
  have hdisc : IsDiscrete (Set.univ : Set X) :=
    @IsPKappaSpace.isDiscrete_of_card_lt κ X _ _ h _ hcard_univ
  exact isDiscrete_univ_iff.mp hdisc

end SmallSubsets

/-! ### 5. Concrete nontrivial witnesses and hypothesis-sharpness counterexamples -/

section Witnesses

/-- `OnePointLindelof D` is nontrivial whenever $D$ is nonempty. -/
instance OnePointLindelof.instNontrivial {D : Type*} [Nonempty D] :
    Nontrivial (OnePointLindelof D) :=
  let ⟨d⟩ := ‹Nonempty D›
  ⟨⟨OnePointLindelof.some d, OnePointLindelof.infty, OnePointLindelof.some_ne_infty d⟩⟩

/-- For every type $D$, the one-point Lindelöfication `OnePointLindelof D` is a
$P_{\aleph_1}$-space. -/
instance instIsPKappaSpaceAlephOneOnePointLindelof (D : Type u) :
    IsPKappaSpace ℵ₁ (OnePointLindelof D) :=
  isPKappaSpace_aleph_one_iff_isPSpace.mpr inferInstance

/-- Explicit witness (`OnePointLindelof ℝ`) showing that there exists a non-discrete Tychonoff
($T_{3\frac{1}{2}}$) $P_{\aleph_1}$-space. -/
theorem exists_t35Space_isPKappaSpace_aleph_one_not_discrete :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T35Space X ∧ IsPKappaSpace ℵ₁ X ∧ ¬ DiscreteTopology X :=
  ⟨OnePointLindelof ℝ, inferInstance, inferInstance, inferInstance,
    OnePointLindelof.not_discreteTopology_of_not_countable Cardinal.not_countable_real⟩

/-- The Euclidean real line $\mathbb{R}$ is not a $P_{\aleph_1}$-space. -/
theorem not_isPKappaSpace_aleph_one_real : ¬ IsPKappaSpace ℵ₁ ℝ :=
  mt isPKappaSpace_aleph_one_iff_isPSpace.mp Real.not_isPSpace

/-- Cardinal-sharpness witness: `OnePointLindelof ℝ` is a Tychonoff $P_{\aleph_1}$-space, yet it is
not a $P_\kappa$-space for the successor cardinal $\kappa = (|L(\mathbb{R})|)^+$. -/
theorem not_isPKappaSpace_succ_card_onePointLindelof_real :
    ¬ IsPKappaSpace (Order.succ #(OnePointLindelof ℝ)) (OnePointLindelof ℝ) := by
  rw [isPKappaSpace_iff_discreteTopology_of_card_lt (Order.lt_succ #(OnePointLindelof ℝ))]
  exact OnePointLindelof.not_discreteTopology_of_not_countable Cardinal.not_countable_real

/-- In `OnePointLindelof D` with uncountable $D$, the open complement `{infty}ᶜ` ($D \subseteq
L(D)$) is not closed. -/
theorem OnePointLindelof.not_isClosed_compl_singleton_infty {D : Type*}
    (hD : ¬ (Set.univ : Set D).Countable) :
    ¬ IsClosed ({(OnePointLindelof.infty : OnePointLindelof D)} : Set (OnePointLindelof D))ᶜ :=
  mt isClosed_compl_iff.mp (OnePointLindelof.not_isOpen_singleton_infty_of_not_countable hD)

/-- Subset-cardinality sharpness witness: in the Tychonoff $P_{\aleph_1}$-space
`OnePointLindelof ℝ`, `{infty}ᶜ` (of cardinality $\mathfrak{c} \ge \aleph_1$) is not closed, showing
`#S < κ` is sharp in `IsPKappaSpace.isClosed_of_card_lt`. -/
theorem not_isClosed_compl_singleton_infty_onePointLindelof_real :
    ¬ IsClosed ({(OnePointLindelof.infty : OnePointLindelof ℝ)} : Set (OnePointLindelof ℝ))ᶜ :=
  OnePointLindelof.not_isClosed_compl_singleton_infty Cardinal.not_countable_real

/-- Separation-sharpness witness: `Fin 2` equipped with the indiscrete topology `⊤` is a
$P_{\aleph_1}$-space of cardinality $2 < \aleph_1$ that is not discrete, showing `[T1Space X]` is
essential in `isPKappaSpace_iff_discreteTopology_of_card_lt`. -/
theorem not_discreteTopology_top_fin_two : ¬ @DiscreteTopology (Fin 2) ⊤ := by
  let _ : TopologicalSpace (Fin 2) := ⊤
  intro hdisc
  have hopen : IsOpen ({(0 : Fin 2)} : Set (Fin 2)) := @isOpen_discrete (Fin 2) ⊤ hdisc {0}
  rcases (TopologicalSpace.isOpen_top_iff _).mp hopen with h0 | huniv
  · exact (Set.singleton_nonempty (0 : Fin 2)).ne_empty h0
  · have h1 : (1 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2)) := huniv ▸ Set.mem_univ 1
    exact one_ne_zero (Set.mem_singleton_iff.mp h1)

/-- Separation-sharpness witness: in `Fin 2` equipped with the indiscrete topology `⊤`, `{0}` has
cardinality $1 < \aleph_1$ yet is not closed, showing `[T1Space X]` is essential in
`IsPKappaSpace.isClosed_of_card_lt`. -/
theorem not_isClosed_singleton_zero_top_fin_two : ¬ @IsClosed (Fin 2) ⊤ {(0 : Fin 2)} := by
  let _ : TopologicalSpace (Fin 2) := ⊤
  rw [← isOpen_compl_iff, TopologicalSpace.isOpen_top_iff]
  rintro (h0 | huniv)
  · have h1 : (1 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2))ᶜ := one_ne_zero
    rw [h0] at h1
    exact h1
  · have h0 : (0 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2))ᶜ := huniv ▸ Set.mem_univ 0
    exact h0 rfl

end Witnesses

end TopologicalSpace
