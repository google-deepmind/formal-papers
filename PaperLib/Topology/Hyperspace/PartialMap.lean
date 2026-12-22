/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Homeomorph.CompactOpen
public import PaperLib.Topology.Hyperspace.Polish

import PaperLib.Topology.Hyperspace.ConnectedLimits
import PaperLib.Topology.Hyperspace.Vietoris

/-!
# Hyperspaces of Partial Continuous Maps and Partial Homeomorphisms

This module formalizes Kuratowski's hyperspaces $P(X, Y)$ (`TopologicalSpace.CompactPartialMap`)
of partial continuous maps with nonempty compact domain and $H_p(X, Y)$
(`TopologicalSpace.CompactPartialHomeo`) of partial homeomorphisms between compact subsets,
equipped with the Vietoris topologies induced by their graphs in
`TopologicalSpace.NonemptyCompacts (X × Y)`. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `TopologicalSpace.CompactPartialMap`: partial continuous maps $f$ with single-valued nonempty
  compact graph in $X \times Y$, equipped with `CompactPartialMap.instTopologicalSpace`,
  projections `dom` and `cod`, guarded evaluation `apply` on `f.dom`, `toContinuousMap`, and
  `ofContinuous`.
* `TopologicalSpace.CompactPartialHomeo`: partial homeomorphisms $h$ with injective nonempty
  compact graph, equipped with `CompactPartialHomeo.instTopologicalSpace`, involutive inversion
  `symm` / `symmHomeomorph`, induced homeomorphism `toHomeomorph : h.dom ≃ₜ h.cod`, and embeddings
  `ofHomeomorph` and `ofGlobalHomeomorph`.
* `TopologicalSpace.constZeroUnitInterval`, `TopologicalSpace.twoPointVerticalUnitInterval`:
  canonical separation witnesses on `unitInterval`.

## Main results

* `TopologicalSpace.CompactPartialMap.isEmbedding_graph`,
  `TopologicalSpace.CompactPartialMap.continuous_dom`,
  `TopologicalSpace.CompactPartialMap.continuous_cod`,
  `TopologicalSpace.CompactPartialMap.continuous_apply`,
  `TopologicalSpace.CompactPartialMap.ofContinuous_toContinuousMap`: graph embedding, continuity of
  domain/codomain projections and evaluation over Hausdorff domains, and round-trip reconstruction.
* `TopologicalSpace.CompactPartialMap.isGδ_range_graph`,
  `TopologicalSpace.CompactPartialMap.instPolishSpace`,
  `TopologicalSpace.CompactPartialMap.polishSpace_of_compact_t2_secondCountable`: $G_\delta$ locus
  and Polishness of `CompactPartialMap X Y`.
* `TopologicalSpace.CompactPartialMap.tendsto_dom_of_tendsto`,
  `TopologicalSpace.CompactPartialMap.tendsto_apply_of_tendsto`,
  `TopologicalSpace.CompactPartialMap.tendsto_iff_tendsto_dom_and_apply`: Kuratowski's continuous
  convergence and sequential convergence equivalence on `CompactPartialMap X Y`.
* `TopologicalSpace.CompactPartialHomeo.isEmbedding_toCompactPartialMap`,
  `TopologicalSpace.CompactPartialHomeo.isGδ_range_toCompactPartialMap`,
  `TopologicalSpace.CompactPartialHomeo.instPolishSpace`,
  `TopologicalSpace.CompactPartialHomeo.polishSpace_of_compact_t2_secondCountable`: embedding into
  `CompactPartialMap X Y`, $G_\delta$ locus, and Polishness of `CompactPartialHomeo X Y`.
* `TopologicalSpace.CompactPartialHomeo.range_ofHomeomorph`,
  `TopologicalSpace.CompactPartialHomeo.isClosed_range_ofHomeomorph`,
  `TopologicalSpace.CompactPartialHomeo.isClosedEmbedding_ofHomeomorph`,
  `TopologicalSpace.CompactPartialHomeo.isClosedEmbedding_ofGlobalHomeomorph`,
  `TopologicalSpace.CompactPartialHomeo.isClosed_setOf_dom_eq_cod_and_mem`,
  `TopologicalSpace.CompactPartialHomeo.polishSpace_setOf_dom_eq_cod_and_mem`,
  `TopologicalSpace.CompactPartialHomeo.polishSpace_setOf_dom_eq_cod_and_mem_of_compact_t2`:
  closed embeddings of homeomorphism spaces and closed/Polish self-conjugacy loci.
* `TopologicalSpace.isClosedEmbedding_ofGlobalHomeomorph_unitInterval`,
  `TopologicalSpace.constZeroUnitInterval_notMem_range_toCompactPartialMap`,
  `TopologicalSpace.twoPointVerticalUnitInterval_notMem_range_graph`: positive embedding and
  strict separation witnesses on `unitInterval`.

## References

* K. Kuratowski, *Topology, Vol. II*, Academic Press, 1968, doi:10.1016/c2013-0-11023-9.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer-Verlag, New York, 1995, doi:10.1007/978-1-4612-4190-4.
* R. Engelking, *General Topology*, 2nd ed., Sigma Ser. Pure Math. **6**, Heldermann Verlag,
  Berlin, 1989, ISBN 3-88538-006-4.
* Paweł Krupski, *On the descriptive complexity of homogeneous continua*, arXiv:2103.01202
  (2021) (source licensed under CC BY 4.0).

## Tags

hyperspace, Vietoris topology, partial continuous map, partial homeomorphism, Polish space,
Kuratowski convergence
-/

public section

open Filter Function Set Topology TopologicalSpace

namespace TopologicalSpace

/-! ### Part 1: The Hyperspace `CompactPartialMap` of Partial Continuous Maps -/

/-- Kuratowski's hyperspace $P(X, Y)$ of partial continuous maps from a nonempty compact subset of
$X$ into $Y$, represented by a single-valued nonempty compact graph in $X \times Y$. -/
structure CompactPartialMap (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  /-- The nonempty compact graph of the partial map in $X \times Y$. -/
  graph : NonemptyCompacts (X × Y)
  /-- Single-valuedness: each point of $X$ corresponds to at most one point of $Y$ in `graph`. -/
  single_valued : ∀ ⦃x : X⦄ ⦃y₁ y₂ : Y⦄, (x, y₁) ∈ graph → (x, y₂) ∈ graph → y₁ = y₂

namespace CompactPartialMap

section Basic

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two compact partial maps are equal if their graphs in `NonemptyCompacts (X × Y)` are equal. -/
@[ext (iff := false)]
theorem ext {f g : CompactPartialMap X Y} (h : f.graph = g.graph) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact h

/-- Two compact partial maps are equal if and only if their graphs are equal. -/
theorem ext_iff {f g : CompactPartialMap X Y} : f = g ↔ f.graph = g.graph :=
  ⟨congrArg graph, ext⟩

/-- The Vietoris graph topology on `CompactPartialMap X Y`, induced from `NonemptyCompacts (X × Y)`
along `CompactPartialMap.graph`. -/
@[instance_reducible]
instance instTopologicalSpace : TopologicalSpace (CompactPartialMap X Y) :=
  TopologicalSpace.induced graph inferInstance

/-- The graph projection `CompactPartialMap.graph` is injective. -/
theorem graph_injective :
    Function.Injective (graph : CompactPartialMap X Y → NonemptyCompacts (X × Y)) :=
  fun _ _ h ↦ ext h

/-- The graph projection `CompactPartialMap.graph` is topology-inducing. -/
theorem isInducing_graph :
    IsInducing (graph : CompactPartialMap X Y → NonemptyCompacts (X × Y)) := ⟨rfl⟩

/-- The graph projection `CompactPartialMap.graph` is a topological embedding into
`NonemptyCompacts (X × Y)`. -/
theorem isEmbedding_graph :
    IsEmbedding (graph : CompactPartialMap X Y → NonemptyCompacts (X × Y)) :=
  ⟨isInducing_graph, graph_injective⟩

/-- Continuity of `CompactPartialMap.graph`. -/
@[fun_prop] theorem continuous_graph :
    Continuous (graph : CompactPartialMap X Y → NonemptyCompacts (X × Y)) :=
  isEmbedding_graph.continuous

/-- When $X$ and $Y$ are Hausdorff, `CompactPartialMap X Y` is Hausdorff. -/
instance instT2Space [T2Space X] [T2Space Y] : T2Space (CompactPartialMap X Y) :=
  isEmbedding_graph.t2Space

/-- When $X$ and $Y$ are metrizable, `CompactPartialMap X Y` is metrizable. -/
instance instMetrizableSpace [MetrizableSpace X] [MetrizableSpace Y] :
    MetrizableSpace (CompactPartialMap X Y) := isEmbedding_graph.metrizableSpace

/-- When $X$ and $Y$ are second-countable, `CompactPartialMap X Y` is second-countable. -/
instance instSecondCountableTopology [SecondCountableTopology X] [SecondCountableTopology Y] :
    SecondCountableTopology (CompactPartialMap X Y) := isEmbedding_graph.secondCountableTopology

/-- The nonempty compact domain of `f : CompactPartialMap X Y`, obtained by projecting `f.graph`
onto $X$. -/
@[expose]
def dom (f : CompactPartialMap X Y) : NonemptyCompacts X :=
  f.graph.map Prod.fst continuous_fst

/-- Definitional unfolding of `CompactPartialMap.dom`. -/
lemma dom_def (f : CompactPartialMap X Y) : f.dom = f.graph.map Prod.fst continuous_fst := rfl

/-- The underlying set of `f.dom` is `Prod.fst '' (f.graph : Set (X × Y))`. -/
@[simp, grind =] lemma coe_dom (f : CompactPartialMap X Y) :
    (f.dom : Set X) = Prod.fst '' (f.graph : Set (X × Y)) := rfl

/-- Membership characterization for `CompactPartialMap.dom`. -/
@[simp, grind =] lemma mem_dom_iff {f : CompactPartialMap X Y} {x : X} :
    x ∈ f.dom ↔ ∃ y : Y, (x, y) ∈ f.graph := by
  refine ⟨?_, fun ⟨y, hy⟩ ↦ ⟨(x, y), hy, rfl⟩⟩
  rintro ⟨⟨x', y⟩, hxy, rfl⟩; exact ⟨y, hxy⟩

/-- The domain projection `CompactPartialMap.dom` is continuous. -/
@[fun_prop] theorem continuous_dom :
    Continuous (dom : CompactPartialMap X Y → NonemptyCompacts X) :=
  continuous_fst.nonemptyCompacts_map.comp continuous_graph

/-- The nonempty compact image (codomain) of `f : CompactPartialMap X Y`, obtained by projecting
`f.graph` onto $Y$. -/
@[expose]
def cod (f : CompactPartialMap X Y) : NonemptyCompacts Y :=
  f.graph.map Prod.snd continuous_snd

/-- Definitional unfolding of `CompactPartialMap.cod`. -/
lemma cod_def (f : CompactPartialMap X Y) : f.cod = f.graph.map Prod.snd continuous_snd := rfl

/-- The underlying set of `f.cod` is `Prod.snd '' (f.graph : Set (X × Y))`. -/
@[simp, grind =] lemma coe_cod (f : CompactPartialMap X Y) :
    (f.cod : Set Y) = Prod.snd '' (f.graph : Set (X × Y)) := rfl

/-- Membership characterization for `CompactPartialMap.cod`. -/
@[simp, grind =] lemma mem_cod_iff {f : CompactPartialMap X Y} {y : Y} :
    y ∈ f.cod ↔ ∃ x : X, (x, y) ∈ f.graph := by
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨(x, y), hx, rfl⟩⟩
  rintro ⟨⟨x, y'⟩, hxy, rfl⟩; exact ⟨x, hxy⟩

/-- The image projection `CompactPartialMap.cod` is continuous. -/
@[fun_prop] theorem continuous_cod :
    Continuous (cod : CompactPartialMap X Y → NonemptyCompacts Y) :=
  continuous_snd.nonemptyCompacts_map.comp continuous_graph

/-- Guarded evaluation of `f : CompactPartialMap X Y` at a domain point `x : f.dom`. -/
@[expose]
noncomputable def apply (f : CompactPartialMap X Y) (x : f.dom) : Y :=
  (mem_dom_iff.mp x.property).choose

/-- Every evaluated pair `(x, f.apply x)` belongs to `f.graph`. -/
theorem mem_graph_apply (f : CompactPartialMap X Y) (x : f.dom) :
    ((x : X), f.apply x) ∈ f.graph := (mem_dom_iff.mp x.property).choose_spec

/-- Every value `f.apply x` belongs to `f.cod`. -/
theorem apply_mem_cod (f : CompactPartialMap X Y) (x : f.dom) : f.apply x ∈ f.cod :=
  mem_cod_iff.mpr ⟨x.val, f.mem_graph_apply x⟩

/-- If `(x, y) ∈ f.graph` for `x : f.dom`, then `f.apply x = y`. -/
theorem apply_eq_of_mem_graph {f : CompactPartialMap X Y} {x : f.dom} {y : Y}
    (h : ((x : X), y) ∈ f.graph) : f.apply x = y :=
  f.single_valued (f.mem_graph_apply x) h

/-- Characterization of graph membership in terms of domain membership and
`CompactPartialMap.apply`. -/
theorem mem_graph_iff {f : CompactPartialMap X Y} {x : X} {y : Y} :
    (x, y) ∈ f.graph ↔ ∃ hx : x ∈ f.dom, f.apply ⟨x, hx⟩ = y :=
  ⟨fun h ↦ ⟨mem_dom_iff.mpr ⟨y, h⟩, f.apply_eq_of_mem_graph h⟩,
    fun ⟨hx, hy⟩ ↦ hy ▸ f.mem_graph_apply ⟨x, hx⟩⟩

/-- Convergence in `CompactPartialMap X Y` implies Vietoris convergence of the domains in
`NonemptyCompacts X`. -/
theorem tendsto_dom_of_tendsto {ι : Type*} {l : Filter ι} {f : ι → CompactPartialMap X Y}
    {f₀ : CompactPartialMap X Y} (hf : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun i ↦ (f i).dom) l (𝓝 f₀.dom) := (continuous_dom.tendsto f₀).comp hf

/-- Convergence in `CompactPartialMap X Y` implies Vietoris convergence of the images in
`NonemptyCompacts Y`. -/
theorem tendsto_cod_of_tendsto {ι : Type*} {l : Filter ι} {f : ι → CompactPartialMap X Y}
    {f₀ : CompactPartialMap X Y} (hf : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun i ↦ (f i).cod) l (𝓝 f₀.cod) := (continuous_cod.tendsto f₀).comp hf

/-- Continuous convergence along a converging net or filter of partial maps into a Hausdorff domain:
if `f` converges to `f₀` in `CompactPartialMap X Y` and `x i ∈ (f i).dom` converges to
`x₀ ∈ f₀.dom`, then `(f i).apply ⟨x i, hx i⟩` converges to `f₀.apply ⟨x₀, hx₀⟩`. -/
theorem tendsto_apply_of_tendsto [T2Space X] {ι : Type*} {l : Filter ι}
    {f : ι → CompactPartialMap X Y} {f₀ : CompactPartialMap X Y} (hf : Tendsto f l (𝓝 f₀))
    {x : ι → X} (hx : ∀ i, x i ∈ (f i).dom) {x₀ : X} (hx_tend : Tendsto x l (𝓝 x₀))
    (hx₀ : x₀ ∈ f₀.dom) :
    Tendsto (fun i ↦ (f i).apply ⟨x i, hx i⟩) l (𝓝 (f₀.apply ⟨x₀, hx₀⟩)) := by
  rw [(nhds_basis_opens (f₀.apply ⟨x₀, hx₀⟩)).tendsto_right_iff]
  rintro V ⟨hy₀V, hVo⟩
  -- Step 1: Separate `x₀` from the compact projection of `f₀.graph \ (univ ×ˢ V)`.
  let K : Set (X × Y) := (f₀.graph : Set (X × Y)) \ (Set.univ ×ˢ V)
  have hK_comp : IsCompact K := f₀.graph.isCompact.diff (isOpen_univ.prod hVo)
  have hx₀_not : x₀ ∉ Prod.fst '' K := by
    rintro ⟨⟨a, b⟩, ⟨habG, habV⟩, ha⟩
    dsimp only at ha
    have hb : b = f₀.apply ⟨x₀, hx₀⟩ := (f₀.apply_eq_of_mem_graph (ha ▸ habG)).symm
    exact habV ⟨trivial, hb ▸ hy₀V⟩
  obtain ⟨UK, Wx, hUKo, hWxo, hKUK, hx₀Wx, hdisj⟩ :=
    (hK_comp.image continuous_fst).separation_of_notMem hx₀_not
  -- Step 2: Enclose `f₀.graph` in the open set `Ω = (UK ×ˢ univ) ∪ (univ ×ˢ V)`.
  let Ω : Set (X × Y) := (UK ×ˢ univ) ∪ (univ ×ˢ V)
  have hΩo : IsOpen Ω := (hUKo.prod isOpen_univ).union (isOpen_univ.prod hVo)
  have hf₀Ω : (f₀.graph : Set (X × Y)) ⊆ Ω := by
    rintro ⟨a, b⟩ hab
    by_cases hbV : b ∈ V
    · exact Or.inr ⟨trivial, hbV⟩
    · exact Or.inl ⟨hKUK ⟨(a, b), ⟨hab, fun h ↦ hbV h.2⟩, rfl⟩, trivial⟩
  -- Step 3: Eventually `(f i).graph ⊆ Ω` and `x i ∈ Wx`, forcing `(f i).apply (x i) ∈ V`.
  have hG_ev : ∀ᶠ i in l, (f i).graph ∈ NonemptyCompacts.vietorisUpper Ω :=
    (continuous_graph.tendsto f₀ |>.comp hf).eventually
      ((NonemptyCompacts.isOpen_vietorisUpper hΩo).mem_nhds hf₀Ω)
  filter_upwards [hG_ev, hx_tend.eventually (hWxo.mem_nhds hx₀Wx)] with i hiG hix
  rcases hiG ((f i).mem_graph_apply ⟨x i, hx i⟩) with ⟨hxUK, -⟩ | ⟨-, hyV⟩
  · exact False.elim (hdisj.notMem_of_mem_left hxUK hix)
  · exact hyV

/-- When $X$ is Hausdorff, `f.apply : f.dom → Y` is continuous for every
`f : CompactPartialMap X Y`. -/
@[fun_prop] theorem continuous_apply [T2Space X] (f : CompactPartialMap X Y) : Continuous f.apply :=
  continuous_iff_continuousAt.mpr fun x ↦
    tendsto_apply_of_tendsto tendsto_const_nhds
        (fun y : f.dom ↦ y.property) continuousAt_subtypeVal x.property

/-- Bundled continuous map `C(f.dom, Y)` associated with `f : CompactPartialMap X Y` over a
Hausdorff domain $X$. -/
@[expose]
noncomputable def toContinuousMap [T2Space X] (f : CompactPartialMap X Y) : C(f.dom, Y) :=
  ⟨f.apply, f.continuous_apply⟩

/-- Definitional unfolding of `CompactPartialMap.toContinuousMap`. -/
lemma toContinuousMap_def [T2Space X] (f : CompactPartialMap X Y) :
    f.toContinuousMap = ⟨f.apply, f.continuous_apply⟩ := rfl

/-- Evaluating `f.toContinuousMap` agrees with `f.apply`. -/
@[simp, grind =] theorem toContinuousMap_apply [T2Space X] (f : CompactPartialMap X Y)
    (x : f.dom) : f.toContinuousMap x = f.apply x := rfl

/-- Constructs a `CompactPartialMap X Y` from a continuous map `g : C(Z, Y)` on a nonempty
compact subset `Z : NonemptyCompacts X`. -/
@[expose]
def ofContinuous {Z : NonemptyCompacts X} (g : C(Z, Y)) : CompactPartialMap X Y where
  graph := ⟨⟨Set.range (fun z : Z ↦ ((z : X), g z)),
    isCompact_range (continuous_subtypeVal.prodMk g.continuous)⟩, Set.range_nonempty _⟩
  single_valued := by
    rintro x y₁ y₂ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    have hz12 : z₁ = z₂ := Subtype.ext ((congrArg Prod.fst hz₁).trans (congrArg Prod.fst hz₂).symm)
    calc y₁ = g z₁ := (congrArg Prod.snd hz₁).symm
      _ = g z₂ := congrArg g hz12
      _ = y₂ := congrArg Prod.snd hz₂

/-- Definitional characterization of the graph of `CompactPartialMap.ofContinuous g`. -/
@[simp, grind =] theorem graph_ofContinuous {Z : NonemptyCompacts X} (g : C(Z, Y)) :
    ((ofContinuous g).graph : Set (X × Y)) = Set.range (fun z : Z ↦ ((z : X), g z)) := rfl

/-- The domain of `CompactPartialMap.ofContinuous g` equals `Z`. -/
@[simp, grind =] theorem dom_ofContinuous {Z : NonemptyCompacts X} (g : C(Z, Y)) :
    (ofContinuous g).dom = Z := by
  refine SetLike.ext fun x ↦ ?_
  rw [mem_dom_iff]
  change (∃ y : Y, (x, y) ∈ ((ofContinuous g).graph : Set (X × Y))) ↔ x ∈ Z
  rw [graph_ofContinuous]
  refine ⟨?_, fun hx ↦ ⟨g ⟨x, hx⟩, ⟨x, hx⟩, rfl⟩⟩
  rintro ⟨y, z, hz⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
  exact z.property

/-- Evaluating `CompactPartialMap.ofContinuous g` agrees with `g`. -/
theorem apply_ofContinuous {Z : NonemptyCompacts X} (g : C(Z, Y)) {x : X}
    (hx : x ∈ (ofContinuous g).dom) (hxZ : x ∈ Z) :
    (ofContinuous g).apply ⟨x, hx⟩ = g ⟨x, hxZ⟩ := by
  apply apply_eq_of_mem_graph
  change (x, g ⟨x, hxZ⟩) ∈ ((ofContinuous g).graph : Set (X × Y))
  rw [graph_ofContinuous]
  exact ⟨⟨x, hxZ⟩, rfl⟩

/-- Reconstructing a `CompactPartialMap` from `f.toContinuousMap` recovers `f`. -/
@[simp] theorem ofContinuous_toContinuousMap [T2Space X] (f : CompactPartialMap X Y) :
    ofContinuous f.toContinuousMap = f := by
  ext1; apply NonemptyCompacts.ext; ext ⟨x, y⟩
  change (x, y) ∈ ((ofContinuous f.toContinuousMap).graph : Set (X × Y)) ↔ (x, y) ∈ f.graph
  rw [graph_ofContinuous, Set.mem_range, mem_graph_iff]
  refine ⟨?_, fun ⟨hx, hy⟩ ↦ ⟨⟨x, hx⟩, Prod.ext rfl hy⟩⟩
  rintro ⟨z, hz⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
  exact ⟨z.property, rfl⟩

end Basic

section PolishAndConvergence

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- When $X$ is compact Hausdorff and $Y$ is a compact Polish space, the image of
`CompactPartialMap.graph` is a $G_\delta$ subset of `NonemptyCompacts (X × Y)`. -/
theorem isGδ_range_graph [CompactSpace X] [CompactSpace Y] [T2Space X] [PolishSpace Y] :
    IsGδ (Set.range (graph : CompactPartialMap X Y → NonemptyCompacts (X × Y))) := by
  -- Step 1: Fix a complete metric on `Y` and form the closed non-injective-fiber relations `S n`.
  let : MetricSpace Y := TopologicalSpace.completelyMetrizableMetric Y
  let S : ℕ → Set (NonemptyCompacts (X × Y) × (X × Y × Y)) := fun n ↦
    {p | (p.2.1, p.2.2.1) ∈ p.1} ∩ {p | (p.2.1, p.2.2.2) ∈ p.1} ∩
      {p | 1 / ((n : ℝ) + 1) ≤ dist p.2.2.1 p.2.2.2}
  let F : ℕ → Set (NonemptyCompacts (X × Y)) := fun n ↦ Prod.fst '' S n
  have hS_closed : ∀ n : ℕ, IsClosed (S n) := fun n ↦ by
    have h1 : IsClosed {p : NonemptyCompacts (X × Y) × (X × Y × Y) | (p.2.1, p.2.2.1) ∈ p.1} :=
      NonemptyCompacts.isClosed_incidenceSet.preimage
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd |>.prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd))))
    have h2 : IsClosed {p : NonemptyCompacts (X × Y) × (X × Y × Y) | (p.2.1, p.2.2.2) ∈ p.1} :=
      NonemptyCompacts.isClosed_incidenceSet.preimage
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd |>.prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    have h3 : IsClosed {p : NonemptyCompacts (X × Y) × (X × Y × Y) |
        1 / ((n : ℝ) + 1) ≤ dist p.2.2.1 p.2.2.2} :=
      isClosed_Ici.preimage <|
        (continuous_fst.comp (continuous_snd.comp continuous_snd)).dist
          (continuous_snd.comp (continuous_snd.comp continuous_snd))
    exact (h1.inter h2).inter h3
  -- Step 2: Project `S n` along compact `X × Y × Y` to get closed obstructions `F n`.
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦
    isClosedMap_fst_of_compactSpace (S n) (hS_closed n)
  -- Step 3: Identify `Set.range graph` as `⋂ n, (F n)ᶜ`.
  have h_eq : Set.range (graph : CompactPartialMap X Y → NonemptyCompacts (X × Y)) =
      ⋂ n : ℕ, (F n)ᶜ := by
    ext G
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · rintro ⟨f, rfl⟩ n ⟨⟨G', x, y₁, y₂⟩, ⟨⟨h1, h2⟩, hdist⟩, hfst⟩
      dsimp only at hfst; subst hfst
      have hy : y₁ = y₂ := f.single_valued h1 h2
      change 1 / ((n : ℝ) + 1) ≤ dist y₁ y₂ at hdist
      rw [hy, dist_self] at hdist
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hG
      refine ⟨⟨G, fun x y₁ y₂ h1 h2 ↦ ?_⟩, rfl⟩
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
      exact hG n ⟨(G, x, y₁, y₂), ⟨⟨h1, h2⟩, hn.le⟩, rfl⟩
  rw [h_eq]
  exact IsGδ.iInter_of_isOpen fun n ↦ (hF_closed n).isOpen_compl

/-- When $X$ and $Y$ are compact Polish spaces, `CompactPartialMap X Y` is a Polish space. -/
instance instPolishSpace [CompactSpace X] [CompactSpace Y] [PolishSpace X] [PolishSpace Y] :
    PolishSpace (CompactPartialMap X Y) := by
  have : PolishSpace (Set.range (graph : CompactPartialMap X Y → NonemptyCompacts (X × Y))) :=
    isGδ_range_graph.polishSpace
  exact (isEmbedding_graph (X := X) (Y := Y)).toHomeomorph.isClosedEmbedding.polishSpace

/-- When $X$ and $Y$ are compact Hausdorff second-countable spaces, `CompactPartialMap X Y` is a
Polish space. -/
theorem polishSpace_of_compact_t2_secondCountable [CompactSpace X] [CompactSpace Y] [T2Space X]
    [SecondCountableTopology X] [T2Space Y] [SecondCountableTopology Y] :
    PolishSpace (CompactPartialMap X Y) := by
  have : PolishSpace X := TopologicalSpace.polishSpace_of_compact_t2_secondCountable X
  have : PolishSpace Y := TopologicalSpace.polishSpace_of_compact_t2_secondCountable Y
  exact instPolishSpace

private lemma mem_seqSetLiminf_of_tendsto {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {K : ℕ → NonemptyCompacts Z} {L : NonemptyCompacts Z} (hKL : Tendsto K atTop (𝓝 L))
    {z : Z} (hz : z ∈ L) : z ∈ seqSetLiminf (fun n ↦ (K n : Set Z)) := by
  have hKL_c : Tendsto (fun n ↦ (K n).toCompacts) atTop (𝓝 L.toCompacts) :=
    NonemptyCompacts.continuous_toCompacts.continuousAt.tendsto.comp hKL
  rw [show (fun n ↦ (K n : Set Z)) = fun n ↦ ((K n).toCompacts : Set Z) from rfl,
    Compacts.seqSetLiminf_eq_of_tendsto hKL_c]
  exact hz

private lemma exists_tendsto_mem_dom [T2Space X] [FirstCountableTopology X]
    {f : ℕ → CompactPartialMap X Y} {f₀ : CompactPartialMap X Y}
    (hdom : Tendsto (fun k ↦ (f k).dom) atTop (𝓝 f₀.dom)) {x₀ : X} (hx₀ : x₀ ∈ f₀.dom) :
    ∃ x : ℕ → X, (∀ k, x k ∈ (f k).dom) ∧ Tendsto x atTop (𝓝 x₀) := by
  classical
  have hx₀_liminf : x₀ ∈ seqSetLiminf (fun k ↦ ((f k).dom : Set X)) :=
    mem_seqSetLiminf_of_tendsto hdom hx₀
  obtain ⟨u, hu_tend, hu_ev⟩ := mem_seqSetLiminf_iff_exists_tendsto.mp hx₀_liminf
  refine ⟨fun k ↦ if u k ∈ (f k).dom then u k else (f k).dom.nonempty.some, fun k ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact h
    · exact (f k).dom.nonempty.some_mem
  · refine hu_tend.congr' ?_
    filter_upwards [hu_ev] with k hk
    split_ifs with h
    · rfl
    · exact absurd hk h

/-- **Kuratowski's sequential convergence criterion**: when $X$ and $Y$ are compact Hausdorff
second-countable spaces, a sequence `f : ℕ → CompactPartialMap X Y` converges to `f₀` in
`CompactPartialMap X Y` if and only if `(f k).dom → f₀.dom` in `NonemptyCompacts X` and for every
sequence `x k ∈ (f k).dom` converging to `x₀ ∈ f₀.dom`, `(f k).apply ⟨x k, hx k⟩` converges to
`f₀.apply ⟨x₀, hx₀⟩`. -/
theorem tendsto_iff_tendsto_dom_and_apply [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {f : ℕ → CompactPartialMap X Y} {f₀ : CompactPartialMap X Y} :
    Tendsto f atTop (𝓝 f₀) ↔
      Tendsto (fun k ↦ (f k).dom) atTop (𝓝 f₀.dom) ∧
        ∀ (x : ℕ → X) (hx : ∀ k, x k ∈ (f k).dom) (x₀ : X) (hx₀ : x₀ ∈ f₀.dom),
          Tendsto x atTop (𝓝 x₀) →
            Tendsto (fun k ↦ (f k).apply ⟨x k, hx k⟩) atTop (𝓝 (f₀.apply ⟨x₀, hx₀⟩)) := by
  refine ⟨fun hf ↦ ⟨tendsto_dom_of_tendsto hf, fun x hx x₀ hx₀ hx_tend ↦
    tendsto_apply_of_tendsto hf hx hx_tend hx₀⟩, ?_⟩
  rintro ⟨hdom, happly⟩
  classical
  -- Step 1: By compactness of `NonemptyCompacts (X × Y)`, extract a subsequence `f ∘ η → L ≠ f₀`.
  rw [isEmbedding_graph.tendsto_nhds_iff]
  by_contra hnot
  rw [Filter.tendsto_def] at hnot
  push Not at hnot
  obtain ⟨U, hU_mem, hU_ev⟩ := hnot
  obtain ⟨V, hVU, hVo, hf₀V⟩ := mem_nhds_iff.mp hU_mem
  have hfreqV : ∃ᶠ k in atTop, (f k).graph ∈ Vᶜ :=
    fun h ↦ hU_ev (h.mono fun k hk ↦ hVU (by simpa using hk))
  obtain ⟨φ, hφ_mono, hφ_mem⟩ := extraction_of_frequently_atTop hfreqV
  obtain ⟨L, hLVc, ψ, hψ_mono, hL_tend⟩ := hVo.isClosed_compl.isCompact.tendsto_subseq hφ_mem
  let η : ℕ → ℕ := φ ∘ ψ
  have hη_mono : StrictMono η := hφ_mono.comp hψ_mono
  have hL_ne : L ≠ f₀.graph := fun h ↦ hLVc (h ▸ hf₀V)
  apply hL_ne
  apply NonemptyCompacts.ext
  apply Set.Subset.antisymm
  · -- Step 2: Show `L ⊆ f₀.graph` by splicing a graph sequence into `exists_tendsto_mem_dom`.
    rintro ⟨x₀, y₀⟩ hxyL
    have hxy_liminf : (x₀, y₀) ∈ seqSetLiminf (fun n ↦ ((f (η n)).graph : Set (X × Y))) :=
      mem_seqSetLiminf_of_tendsto hL_tend hxyL
    obtain ⟨p, hp_tend, hp_ev⟩ := mem_seqSetLiminf_iff_exists_tendsto.mp hxy_liminf
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hp_ev
    have hx₀ : x₀ ∈ f₀.dom :=
      NonemptyCompacts.mem_of_clusterPt_of_tendsto
        (ClusterPt.of_le_nhds (hdom.comp hη_mono.tendsto_atTop))
        (hp_ev.mono fun n hn ↦ mem_dom_iff.mpr ⟨(p n).2, hn⟩)
        (continuous_fst.continuousAt.tendsto.comp hp_tend)
    obtain ⟨u', hu'_dom, hu'_tend⟩ := exists_tendsto_mem_dom hdom hx₀
    let x : ℕ → X := fun k ↦
      if h : ∃ n, N₀ ≤ n ∧ η n = k then (p h.choose).1 else u' k
    have hx_dom : ∀ k, x k ∈ (f k).dom := fun k ↦ by
      dsimp only [x]
      split_ifs with h
      · refine mem_dom_iff.mpr ⟨(p h.choose).2, ?_⟩
        have hp : p h.choose ∈ (f (η h.choose)).graph := hN₀ h.choose h.choose_spec.1
        rw [h.choose_spec.2] at hp; exact hp
      · exact hu'_dom k
    have hx_tend : Tendsto x atTop (𝓝 x₀) := by
      rw [tendsto_atTop_nhds]
      intro W hxo hWo
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hu'_tend.eventually (hWo.mem_nhds hxo))
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        ((continuous_fst.continuousAt.tendsto.comp hp_tend).eventually (hWo.mem_nhds hxo))
      refine ⟨max K₁ (η N₁), fun k hk ↦ ?_⟩
      dsimp only [x]
      split_ifs with h
      · have hle_n : N₁ ≤ h.choose := by
          by_contra hlt
          exact absurd (h.choose_spec.2 ▸ hη_mono (Nat.lt_of_not_ge hlt))
            (not_lt_of_ge (le_trans (le_max_right _ _) hk))
        exact hN₁ h.choose hle_n
      · exact hK₁ k (le_trans (le_max_left _ _) hk)
    have happ := (happly x hx_dom x₀ hx₀ hx_tend).comp hη_mono.tendsto_atTop
    have happ_eq : ∀ n ≥ N₀, (f (η n)).apply ⟨x (η n), hx_dom (η n)⟩ = (p n).2 := fun n hn ↦ by
      have hpx : x (η n) = (p n).1 := by
        dsimp only [x]
        split_ifs with h
        · exact congrArg (fun m ↦ (p m).1) (hη_mono.injective h.choose_spec.2)
        · exact absurd ⟨n, hn, rfl⟩ h
      apply apply_eq_of_mem_graph
      change (x (η n), (p n).2) ∈ (f (η n)).graph
      rw [hpx]; exact hN₀ n hn
    have hp2_tend : Tendsto (fun n ↦ (p n).2) atTop (𝓝 (f₀.apply ⟨x₀, hx₀⟩)) :=
      happ.congr' (eventually_ge_atTop N₀ |>.mono fun n hn ↦ happ_eq n hn)
    have hy₀ : y₀ = f₀.apply ⟨x₀, hx₀⟩ :=
      tendsto_nhds_unique (continuous_snd.continuousAt.tendsto.comp hp_tend) hp2_tend
    exact hy₀ ▸ f₀.mem_graph_apply ⟨x₀, hx₀⟩
  · -- Step 3: Show `f₀.graph ⊆ L` by approximating `x₀ ∈ f₀.dom` along `f (η n)`.
    rintro ⟨x₀, y₀⟩ hxy0
    have hx₀ : x₀ ∈ f₀.dom := mem_dom_iff.mpr ⟨y₀, hxy0⟩
    have hy₀ : y₀ = f₀.apply ⟨x₀, hx₀⟩ := (f₀.apply_eq_of_mem_graph hxy0).symm
    obtain ⟨x, hx_dom, hx_tend⟩ := exists_tendsto_mem_dom hdom hx₀
    have hy_tend : Tendsto (fun k ↦ (f k).apply ⟨x k, hx_dom k⟩) atTop (𝓝 y₀) := by
      rw [hy₀]; exact happly x hx_dom x₀ hx₀ hx_tend
    have hp_tend :
        Tendsto (fun n ↦ (x (η n), (f (η n)).apply ⟨x (η n), hx_dom (η n)⟩)) atTop
          (𝓝 (x₀, y₀)) :=
      (hx_tend.comp hη_mono.tendsto_atTop).prodMk_nhds (hy_tend.comp hη_mono.tendsto_atTop)
    exact NonemptyCompacts.mem_of_clusterPt_of_tendsto (ClusterPt.of_le_nhds hL_tend)
      (Eventually.of_forall fun n ↦ (f (η n)).mem_graph_apply ⟨x (η n), hx_dom (η n)⟩) hp_tend

end PolishAndConvergence

end CompactPartialMap

/-! ### Part 2: The Hyperspace `CompactPartialHomeo` of Partial Homeomorphisms -/

/-- Kuratowski's hyperspace $H_p(X, Y)$ of partial homeomorphisms between nonempty compact subsets
of $X$ and $Y$, represented by a `CompactPartialMap X Y` that is additionally injective on its
domain. -/
structure CompactPartialHomeo (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  /-- The underlying compact partial continuous map. -/
  toCompactPartialMap : CompactPartialMap X Y
  /-- Injectivity on the domain, expressed via unique preimages in the graph. -/
  inj_on : ∀ ⦃x₁ x₂ : X⦄ ⦃y : Y⦄,
    (x₁, y) ∈ toCompactPartialMap.graph → (x₂, y) ∈ toCompactPartialMap.graph → x₁ = x₂

namespace CompactPartialHomeo

section Basic

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two compact partial homeomorphisms are equal if their underlying partial maps are equal. -/
@[ext (iff := false)]
theorem ext {h₁ h₂ : CompactPartialHomeo X Y}
    (h : h₁.toCompactPartialMap = h₂.toCompactPartialMap) : h₁ = h₂ := by
  cases h₁; cases h₂; simp only [mk.injEq]; exact h

/-- Two compact partial homeomorphisms are equal if and only if their underlying partial maps are
equal. -/
theorem ext_iff {h₁ h₂ : CompactPartialHomeo X Y} :
    h₁ = h₂ ↔ h₁.toCompactPartialMap = h₂.toCompactPartialMap :=
  ⟨congrArg toCompactPartialMap, ext⟩

/-- The nonempty compact graph of `h : CompactPartialHomeo X Y` in $X \times Y$. -/
@[expose]
def graph (h : CompactPartialHomeo X Y) : NonemptyCompacts (X × Y) := h.toCompactPartialMap.graph

/-- Definitional unfolding of `CompactPartialHomeo.graph`. -/
lemma graph_def (h : CompactPartialHomeo X Y) : h.graph = h.toCompactPartialMap.graph := rfl

/-- The nonempty compact domain of `h : CompactPartialHomeo X Y`. -/
@[expose]
def dom (h : CompactPartialHomeo X Y) : NonemptyCompacts X := h.toCompactPartialMap.dom

/-- Definitional unfolding of `CompactPartialHomeo.dom`. -/
lemma dom_def (h : CompactPartialHomeo X Y) : h.dom = h.toCompactPartialMap.dom := rfl

/-- The underlying set of `h.dom` is `Prod.fst '' (h.graph : Set (X × Y))`. -/
@[simp, grind =] lemma coe_dom (h : CompactPartialHomeo X Y) :
    (h.dom : Set X) = Prod.fst '' (h.graph : Set (X × Y)) := rfl

/-- Membership characterization for `CompactPartialHomeo.dom`. -/
@[simp, grind =] lemma mem_dom_iff {h : CompactPartialHomeo X Y} {x : X} :
    x ∈ h.dom ↔ ∃ y : Y, (x, y) ∈ h.graph := CompactPartialMap.mem_dom_iff

/-- The nonempty compact image (codomain) of `h : CompactPartialHomeo X Y`. -/
@[expose]
def cod (h : CompactPartialHomeo X Y) : NonemptyCompacts Y := h.toCompactPartialMap.cod

/-- Definitional unfolding of `CompactPartialHomeo.cod`. -/
lemma cod_def (h : CompactPartialHomeo X Y) : h.cod = h.toCompactPartialMap.cod := rfl

/-- The underlying set of `h.cod` is `Prod.snd '' (h.graph : Set (X × Y))`. -/
@[simp, grind =] lemma coe_cod (h : CompactPartialHomeo X Y) :
    (h.cod : Set Y) = Prod.snd '' (h.graph : Set (X × Y)) := rfl

/-- Membership characterization for `CompactPartialHomeo.cod`. -/
@[simp, grind =] lemma mem_cod_iff {h : CompactPartialHomeo X Y} {y : Y} :
    y ∈ h.cod ↔ ∃ x : X, (x, y) ∈ h.graph := CompactPartialMap.mem_cod_iff

/-- Guarded evaluation of `h : CompactPartialHomeo X Y` at a domain point `x : h.dom`. -/
@[expose]
noncomputable def apply (h : CompactPartialHomeo X Y) (x : h.dom) : Y :=
  h.toCompactPartialMap.apply x

/-- Every evaluated pair `(x, h.apply x)` belongs to `h.graph`. -/
theorem mem_graph_apply (h : CompactPartialHomeo X Y) (x : h.dom) :
    ((x : X), h.apply x) ∈ h.graph := h.toCompactPartialMap.mem_graph_apply x

/-- Every value `h.apply x` belongs to `h.cod`. -/
theorem apply_mem_cod (h : CompactPartialHomeo X Y) (x : h.dom) : h.apply x ∈ h.cod :=
  h.toCompactPartialMap.apply_mem_cod x

/-- If `(x, y) ∈ h.graph` for `x : h.dom`, then `h.apply x = y`. -/
theorem apply_eq_of_mem_graph {h : CompactPartialHomeo X Y} {x : h.dom} {y : Y}
    (hmem : ((x : X), y) ∈ h.graph) : h.apply x = y :=
  h.toCompactPartialMap.apply_eq_of_mem_graph hmem

/-- Characterization of graph membership in terms of `CompactPartialHomeo.apply`. -/
theorem mem_graph_iff {h : CompactPartialHomeo X Y} {x : X} {y : Y} :
    (x, y) ∈ h.graph ↔ ∃ hx : x ∈ h.dom, h.apply ⟨x, hx⟩ = y :=
  CompactPartialMap.mem_graph_iff

/-- The inverse partial homeomorphism `h.symm : CompactPartialHomeo Y X`, obtained by swapping
coordinates of the graph. -/
@[expose]
def symm (h : CompactPartialHomeo X Y) : CompactPartialHomeo Y X where
  toCompactPartialMap :=
    { graph := h.graph.map Prod.swap continuous_swap
      single_valued := fun _ _ _ h1 h2 ↦ by
        rcases h1 with ⟨⟨x₁, y₁⟩, hm1, heq1⟩
        rcases h2 with ⟨⟨x₂, y₂⟩, hm2, heq2⟩
        have hy1 : y₁ = y₂ := (congrArg Prod.fst heq1).trans (congrArg Prod.fst heq2).symm
        have hx12 : x₁ = x₂ := h.inj_on hm1 (hy1 ▸ hm2)
        exact (congrArg Prod.snd heq1).symm.trans (hx12 ▸ congrArg Prod.snd heq2) }
  inj_on := fun _ _ _ h1 h2 ↦ by
    rcases h1 with ⟨⟨x₁, y₁⟩, hm1, heq1⟩
    rcases h2 with ⟨⟨x₂, y₂⟩, hm2, heq2⟩
    have hx1 : x₁ = x₂ := (congrArg Prod.snd heq1).trans (congrArg Prod.snd heq2).symm
    have hy12 : y₁ = y₂ := h.toCompactPartialMap.single_valued hm1 (hx1 ▸ hm2)
    exact (congrArg Prod.fst heq1).symm.trans (hy12 ▸ congrArg Prod.fst heq2)

/-- The graph of `h.symm` is `h.graph.map Prod.swap continuous_swap`. -/
@[grind =] theorem graph_symm (h : CompactPartialHomeo X Y) :
    h.symm.graph = h.graph.map Prod.swap continuous_swap := rfl

/-- Membership in `h.symm.graph` swaps coordinates in `h.graph`. -/
@[simp, grind =] theorem mem_graph_symm_iff {h : CompactPartialHomeo X Y} {y : Y} {x : X} :
    (y, x) ∈ h.symm.graph ↔ (x, y) ∈ h.graph := by
  refine ⟨?_, fun hxy ↦ ⟨(x, y), hxy, rfl⟩⟩
  rintro ⟨⟨a, b⟩, hab, heq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact hab

/-- The domain of `h.symm` equals `h.cod`. -/
@[simp, grind =] theorem dom_symm (h : CompactPartialHomeo X Y) : h.symm.dom = h.cod := by
  refine SetLike.ext fun y ↦ ?_; rw [mem_dom_iff, mem_cod_iff]; simp only [mem_graph_symm_iff]

/-- The codomain of `h.symm` equals `h.dom`. -/
@[simp, grind =] theorem cod_symm (h : CompactPartialHomeo X Y) : h.symm.cod = h.dom := by
  refine SetLike.ext fun x ↦ ?_; rw [mem_cod_iff, mem_dom_iff]; simp only [mem_graph_symm_iff]

/-- Double inversion recovers the original partial homeomorphism. -/
@[simp, grind =] theorem symm_symm (h : CompactPartialHomeo X Y) : h.symm.symm = h := by
  ext1; ext1; apply NonemptyCompacts.ext; ext ⟨x, y⟩
  change (x, y) ∈ h.symm.symm.graph ↔ (x, y) ∈ h.graph
  exact mem_graph_symm_iff.trans mem_graph_symm_iff

/-- The Vietoris topology on `CompactPartialHomeo X Y`, induced from `CompactPartialMap X Y`
along `CompactPartialHomeo.toCompactPartialMap`. -/
@[instance_reducible]
instance instTopologicalSpace : TopologicalSpace (CompactPartialHomeo X Y) :=
  TopologicalSpace.induced toCompactPartialMap inferInstance

/-- The forgetful map `CompactPartialHomeo.toCompactPartialMap` is injective. -/
theorem toCompactPartialMap_injective :
    Function.Injective (toCompactPartialMap : CompactPartialHomeo X Y → CompactPartialMap X Y) :=
  fun _ _ h ↦ ext h

/-- `CompactPartialHomeo.toCompactPartialMap` is topology-inducing. -/
theorem isInducing_toCompactPartialMap :
    IsInducing (toCompactPartialMap : CompactPartialHomeo X Y → CompactPartialMap X Y) := ⟨rfl⟩

/-- `CompactPartialHomeo.toCompactPartialMap` is a topological embedding into
`CompactPartialMap X Y`. -/
theorem isEmbedding_toCompactPartialMap :
    IsEmbedding (toCompactPartialMap : CompactPartialHomeo X Y → CompactPartialMap X Y) :=
  ⟨isInducing_toCompactPartialMap, toCompactPartialMap_injective⟩

/-- Continuity of `CompactPartialHomeo.toCompactPartialMap`. -/
@[fun_prop] theorem continuous_toCompactPartialMap :
    Continuous (toCompactPartialMap : CompactPartialHomeo X Y → CompactPartialMap X Y) :=
  isEmbedding_toCompactPartialMap.continuous

/-- The graph projection `CompactPartialHomeo.graph` is injective. -/
theorem graph_injective :
    Function.Injective (graph : CompactPartialHomeo X Y → NonemptyCompacts (X × Y)) :=
  CompactPartialMap.graph_injective.comp toCompactPartialMap_injective

/-- The graph projection `CompactPartialHomeo.graph` is topology-inducing. -/
theorem isInducing_graph :
    IsInducing (graph : CompactPartialHomeo X Y → NonemptyCompacts (X × Y)) :=
  CompactPartialMap.isInducing_graph.comp isInducing_toCompactPartialMap

/-- The graph projection `CompactPartialHomeo.graph` is a topological embedding into
`NonemptyCompacts (X × Y)`. -/
theorem isEmbedding_graph :
    IsEmbedding (graph : CompactPartialHomeo X Y → NonemptyCompacts (X × Y)) :=
  CompactPartialMap.isEmbedding_graph.comp isEmbedding_toCompactPartialMap

/-- Continuity of `CompactPartialHomeo.graph`. -/
@[fun_prop] theorem continuous_graph :
    Continuous (graph : CompactPartialHomeo X Y → NonemptyCompacts (X × Y)) :=
  isEmbedding_graph.continuous

/-- Continuity of `CompactPartialHomeo.dom`. -/
@[fun_prop] theorem continuous_dom :
    Continuous (dom : CompactPartialHomeo X Y → NonemptyCompacts X) :=
  CompactPartialMap.continuous_dom.comp continuous_toCompactPartialMap

/-- Continuity of `CompactPartialHomeo.cod`. -/
@[fun_prop] theorem continuous_cod :
    Continuous (cod : CompactPartialHomeo X Y → NonemptyCompacts Y) :=
  CompactPartialMap.continuous_cod.comp continuous_toCompactPartialMap

/-- Continuity of `h.apply : h.dom → Y` when $X$ is Hausdorff. -/
@[fun_prop] theorem continuous_apply [T2Space X] (h : CompactPartialHomeo X Y) :
    Continuous h.apply := h.toCompactPartialMap.continuous_apply

/-- When $X$ and $Y$ are Hausdorff, `CompactPartialHomeo X Y` is Hausdorff. -/
instance instT2Space [T2Space X] [T2Space Y] : T2Space (CompactPartialHomeo X Y) :=
  isEmbedding_toCompactPartialMap.t2Space

/-- When $X$ and $Y$ are metrizable, `CompactPartialHomeo X Y` is metrizable. -/
instance instMetrizableSpace [MetrizableSpace X] [MetrizableSpace Y] :
    MetrizableSpace (CompactPartialHomeo X Y) := isEmbedding_toCompactPartialMap.metrizableSpace

/-- When $X$ and $Y$ are second-countable, `CompactPartialHomeo X Y` is second-countable. -/
instance instSecondCountableTopology [SecondCountableTopology X] [SecondCountableTopology Y] :
    SecondCountableTopology (CompactPartialHomeo X Y) :=
  isEmbedding_toCompactPartialMap.secondCountableTopology

/-- Continuity of inversion `CompactPartialHomeo.symm`. -/
@[fun_prop] theorem continuous_symm :
    Continuous (symm : CompactPartialHomeo X Y → CompactPartialHomeo Y X) := by
  rw [isInducing_graph.continuous_iff]
  exact continuous_swap.nonemptyCompacts_map.comp continuous_graph

/-- Inversion `h ↦ h.symm` as an involutive homeomorphism
`CompactPartialHomeo X Y ≃ₜ CompactPartialHomeo Y X`. -/
@[expose]
def symmHomeomorph : CompactPartialHomeo X Y ≃ₜ CompactPartialHomeo Y X where
  toFun := symm
  invFun := symm
  left_inv := symm_symm
  right_inv := symm_symm
  continuous_toFun := continuous_symm
  continuous_invFun := continuous_symm

/-- Definitional unfolding of `CompactPartialHomeo.symmHomeomorph`. -/
lemma symmHomeomorph_def :
    (symmHomeomorph : CompactPartialHomeo X Y → CompactPartialHomeo Y X) = symm := rfl

/-- Evaluating `CompactPartialHomeo.symmHomeomorph` yields `h.symm`. -/
@[simp, grind =] theorem symmHomeomorph_apply (h : CompactPartialHomeo X Y) :
    symmHomeomorph h = h.symm := rfl

/-- The inverse of `CompactPartialHomeo.symmHomeomorph` is `symmHomeomorph`. -/
@[simp, grind =] theorem symmHomeomorph_symm :
    (symmHomeomorph : CompactPartialHomeo X Y ≃ₜ CompactPartialHomeo Y X).symm =
      symmHomeomorph := rfl

/-- `CompactPartialHomeo.symmHomeomorph` is an involution under `Homeomorph.trans`. -/
@[simp] theorem symmHomeomorph_trans_symmHomeomorph :
    (symmHomeomorph : CompactPartialHomeo X Y ≃ₜ CompactPartialHomeo Y X).trans
      symmHomeomorph = Homeomorph.refl (CompactPartialHomeo X Y) := by ext h; simp

/-- When $X$ and $Y$ are Hausdorff, every `h : CompactPartialHomeo X Y` induces a homeomorphism
`h.dom ≃ₜ h.cod`. -/
@[expose]
noncomputable def toHomeomorph [T2Space X] [T2Space Y] (h : CompactPartialHomeo X Y) :
    h.dom ≃ₜ h.cod where
  toFun x := ⟨h.apply x, h.apply_mem_cod x⟩
  invFun y :=
    ⟨h.symm.apply ⟨y.val, (le_of_eq h.dom_symm.symm) y.property⟩,
      (le_of_eq h.cod_symm)
        (h.symm.apply_mem_cod ⟨y.val, (le_of_eq h.dom_symm.symm) y.property⟩)⟩
  left_inv x := Subtype.ext <|
    h.symm.apply_eq_of_mem_graph
      (x := ⟨h.apply x, (le_of_eq h.dom_symm.symm) (h.apply_mem_cod x)⟩)
      (mem_graph_symm_iff.mpr (h.mem_graph_apply x))
  right_inv y := Subtype.ext <|
    h.apply_eq_of_mem_graph
      (x := ⟨h.symm.apply ⟨y.val, (le_of_eq h.dom_symm.symm) y.property⟩,
        (le_of_eq h.cod_symm)
          (h.symm.apply_mem_cod ⟨y.val, (le_of_eq h.dom_symm.symm) y.property⟩)⟩)
      (mem_graph_symm_iff.mp
        (h.symm.mem_graph_apply ⟨y.val, (le_of_eq h.dom_symm.symm) y.property⟩))
  continuous_toFun := h.continuous_apply.subtype_mk _
  continuous_invFun :=
    ((h.symm.continuous_apply.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _)

/-- Evaluating `h.toHomeomorph` agrees with `h.apply`. -/
@[simp, grind =] theorem coe_toHomeomorph_apply [T2Space X] [T2Space Y]
    (h : CompactPartialHomeo X Y) (x : h.dom) : (h.toHomeomorph x : Y) = h.apply x := rfl

/-- Evaluating `(h.toHomeomorph).symm` agrees with `h.symm.apply`. -/
@[simp, grind =] theorem coe_toHomeomorph_symm_apply [T2Space X] [T2Space Y]
    (h : CompactPartialHomeo X Y) (y : h.cod) :
    ((h.toHomeomorph).symm y : X) =
      h.symm.apply ⟨y.val, (le_of_eq h.dom_symm.symm) y.property⟩ := rfl

end Basic

section PolishAndClosedEmbeddings

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- When $X$ is a compact Polish space and $Y$ is compact Hausdorff, the range of
`CompactPartialHomeo.toCompactPartialMap` is a $G_\delta$ subset of `CompactPartialMap X Y`. -/
theorem isGδ_range_toCompactPartialMap [CompactSpace X] [CompactSpace Y] [PolishSpace X]
    [T2Space Y] :
    IsGδ (Set.range (toCompactPartialMap : CompactPartialHomeo X Y → CompactPartialMap X Y)) := by
  let swapNC : NonemptyCompacts (X × Y) → NonemptyCompacts (Y × X) :=
    NonemptyCompacts.map Prod.swap continuous_swap
  have h_eq :
      Set.range (toCompactPartialMap : CompactPartialHomeo X Y → CompactPartialMap X Y) =
        (swapNC ∘ CompactPartialMap.graph) ⁻¹'
          Set.range
            (CompactPartialMap.graph : CompactPartialMap Y X → NonemptyCompacts (Y × X)) := by
    ext f
    simp only [Set.mem_range, Set.mem_preimage, Function.comp_apply]
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨⟨swapNC h.graph, fun y x₁ x₂ h1 h2 ↦ ?_⟩, rfl⟩
      have ofSwap : ∀ ⦃x : X⦄ ⦃y : Y⦄, (y, x) ∈ swapNC h.graph → (x, y) ∈ h.graph := by
        rintro x y ⟨⟨a, b⟩, hab, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact hab
      exact h.inj_on (ofSwap h1) (ofSwap h2)
    · rintro ⟨g, hg⟩
      refine ⟨⟨f, fun x₁ x₂ y h1 h2 ↦ ?_⟩, rfl⟩
      have h1' : (y, x₁) ∈ g.graph := by rw [hg]; exact ⟨(x₁, y), h1, rfl⟩
      have h2' : (y, x₂) ∈ g.graph := by rw [hg]; exact ⟨(x₂, y), h2, rfl⟩
      exact g.single_valued h1' h2'
  rw [h_eq]
  exact CompactPartialMap.isGδ_range_graph.preimage
    (continuous_swap.nonemptyCompacts_map.comp CompactPartialMap.continuous_graph)

/-- When $X$ and $Y$ are compact Polish spaces, `CompactPartialHomeo X Y` is a Polish space. -/
instance instPolishSpace [CompactSpace X] [CompactSpace Y] [PolishSpace X] [PolishSpace Y] :
    PolishSpace (CompactPartialHomeo X Y) := by
  have : PolishSpace
      (Set.range (toCompactPartialMap : CompactPartialHomeo X Y → CompactPartialMap X Y)) :=
    isGδ_range_toCompactPartialMap.polishSpace
  exact (isEmbedding_toCompactPartialMap (X := X) (Y := Y)).toHomeomorph
    |>.isClosedEmbedding.polishSpace

/-- When $X$ and $Y$ are compact Hausdorff second-countable spaces, `CompactPartialHomeo X Y` is
a Polish space. -/
theorem polishSpace_of_compact_t2_secondCountable [CompactSpace X] [CompactSpace Y] [T2Space X]
    [SecondCountableTopology X] [T2Space Y] [SecondCountableTopology Y] :
    PolishSpace (CompactPartialHomeo X Y) := by
  have : PolishSpace X := TopologicalSpace.polishSpace_of_compact_t2_secondCountable X
  have : PolishSpace Y := TopologicalSpace.polishSpace_of_compact_t2_secondCountable Y
  exact instPolishSpace

/-- Embeds a homeomorphism `h : Z ≃ₜ W` between nonempty compact subsets `Z : NonemptyCompacts X`
and `W : NonemptyCompacts Y` as a `CompactPartialHomeo X Y`. -/
@[expose]
def ofHomeomorph {Z : NonemptyCompacts X} {W : NonemptyCompacts Y} (h : Z ≃ₜ W) :
    CompactPartialHomeo X Y where
  toCompactPartialMap :=
    CompactPartialMap.ofContinuous ⟨Subtype.val ∘ h, continuous_subtypeVal.comp h.continuous⟩
  inj_on := by
    rintro x₁ x₂ y ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    have hz_eq : z₁ = z₂ :=
      h.injective (Subtype.ext ((congrArg Prod.snd hz₁).trans (congrArg Prod.snd hz₂).symm))
    exact (congrArg Prod.fst hz₁).symm.trans (hz_eq ▸ congrArg Prod.fst hz₂)

/-- The domain of `CompactPartialHomeo.ofHomeomorph h` equals `Z`. -/
@[simp, grind =] theorem dom_ofHomeomorph {Z : NonemptyCompacts X} {W : NonemptyCompacts Y}
    (h : Z ≃ₜ W) : (ofHomeomorph h).dom = Z := CompactPartialMap.dom_ofContinuous _

/-- The codomain of `CompactPartialHomeo.ofHomeomorph h` equals `W`. -/
@[simp, grind =] theorem cod_ofHomeomorph {Z : NonemptyCompacts X} {W : NonemptyCompacts Y}
    (h : Z ≃ₜ W) : (ofHomeomorph h).cod = W := by
  refine SetLike.ext fun y ↦ ?_
  rw [mem_cod_iff]
  change (∃ x : X, (x, y) ∈ ((ofHomeomorph h).toCompactPartialMap.graph : Set (X × Y))) ↔ y ∈ W
  simp only [ofHomeomorph, CompactPartialMap.graph_ofContinuous, Set.mem_range,
    ContinuousMap.coe_mk, Function.comp_apply, Prod.mk.injEq]
  refine ⟨?_, fun hy ↦ ⟨(h.symm ⟨y, hy⟩ : X), h.symm ⟨y, hy⟩, rfl, by simp⟩⟩
  rintro ⟨x, z, rfl, rfl⟩; exact (h z).property

/-- Evaluating `(ofHomeomorph h).toHomeomorph` agrees with `h` on any point of `Z`. -/
theorem coe_toHomeomorph_ofHomeomorph [T2Space X] [T2Space Y]
    {Z : NonemptyCompacts X} {W : NonemptyCompacts Y} (h : Z ≃ₜ W) {x : X}
    (hx : x ∈ (ofHomeomorph h).dom) (hxZ : x ∈ Z) :
    ((ofHomeomorph h).toHomeomorph ⟨x, hx⟩ : Y) = (h ⟨x, hxZ⟩ : Y) := by
  change (ofHomeomorph h).apply ⟨x, hx⟩ = _
  exact CompactPartialMap.apply_ofContinuous _ hx hxZ

/-- When $X$ and $Y$ are Hausdorff, the range of `ofHomeomorph : (Z ≃ₜ W) → CompactPartialHomeo X Y`
consists precisely of all partial homeomorphisms with domain `Z` and codomain `W`. -/
theorem range_ofHomeomorph [T2Space X] [T2Space Y]
    {Z : NonemptyCompacts X} {W : NonemptyCompacts Y} :
    Set.range (ofHomeomorph : (Z ≃ₜ W) → CompactPartialHomeo X Y) =
      {h : CompactPartialHomeo X Y | h.dom = Z ∧ h.cod = W} := by
  ext h
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨e, he⟩ ↦ he ▸ ⟨dom_ofHomeomorph e, cod_ofHomeomorph e⟩, fun ⟨hdom, hcod⟩ ↦ ?_⟩
  -- Step 1: Conjugate `h.toHomeomorph` across `h.dom = Z` and `h.cod = W` to obtain `e : Z ≃ₜ W`.
  let eZ : Z ≃ₜ h.dom := Homeomorph.setCongr (congrArg SetLike.coe hdom.symm)
  let eW : h.cod ≃ₜ W := Homeomorph.setCongr (congrArg SetLike.coe hcod)
  let e : Z ≃ₜ W := (eZ.trans h.toHomeomorph).trans eW
  refine ⟨e, ?_⟩
  -- Step 2: Match the graphs of `ofHomeomorph e` and `h` pointwise.
  ext1; ext1; apply NonemptyCompacts.ext; ext ⟨x, y⟩
  change (x, y) ∈ ((ofHomeomorph e).toCompactPartialMap.graph : Set (X × Y)) ↔
    (x, y) ∈ h.graph
  rw [ofHomeomorph, CompactPartialMap.graph_ofContinuous, Set.mem_range]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
    have h1 : ((eZ z : h.dom) : X) = (z : X) := rfl
    have h2 : (e z : Y) = h.apply (eZ z) := rfl
    change ((z : X), (e z : Y)) ∈ h.graph
    rw [← h1, h2]; exact h.mem_graph_apply (eZ z)
  · intro hxy
    have hx : x ∈ h.dom := mem_dom_iff.mpr ⟨y, hxy⟩
    refine ⟨⟨x, hdom ▸ hx⟩, Prod.ext rfl ?_⟩
    change h.apply (eZ ⟨x, hdom ▸ hx⟩) = y
    have heZ : eZ ⟨x, hdom ▸ hx⟩ = ⟨x, hx⟩ := Subtype.ext rfl
    rw [heZ]
    exact h.apply_eq_of_mem_graph (x := ⟨x, hx⟩) hxy

/-- When $X$ and $Y$ are Hausdorff, the range of `ofHomeomorph : (Z ≃ₜ W) → CompactPartialHomeo X Y`
is closed in `CompactPartialHomeo X Y`. -/
theorem isClosed_range_ofHomeomorph [T2Space X] [T2Space Y]
    {Z : NonemptyCompacts X} {W : NonemptyCompacts Y} :
    IsClosed (Set.range (ofHomeomorph : (Z ≃ₜ W) → CompactPartialHomeo X Y)) := by
  rw [range_ofHomeomorph]
  change IsClosed ((dom ⁻¹' {Z}) ∩ (cod ⁻¹' {W}))
  exact (isClosed_singleton.preimage continuous_dom).inter
    (isClosed_singleton.preimage continuous_cod)

/-- When $X$ and $Y$ are Hausdorff, `ofHomeomorph : (Z ≃ₜ W) → CompactPartialHomeo X Y` is a
closed topological embedding. -/
theorem isClosedEmbedding_ofHomeomorph [T2Space X] [T2Space Y]
    {Z : NonemptyCompacts X} {W : NonemptyCompacts Y} :
    Topology.IsClosedEmbedding (ofHomeomorph : (Z ≃ₜ W) → CompactPartialHomeo X Y) := by
  -- Step 1: Injectivity from graph comparison.
  have hinj : Function.Injective (ofHomeomorph : (Z ≃ₜ W) → CompactPartialHomeo X Y) := by
    intro e₁ e₂ he
    ext z
    have hmem : ((z : X), (e₁ z : Y)) ∈ (ofHomeomorph e₂).graph := by rw [← he]; exact ⟨z, rfl⟩
    rcases hmem with ⟨z', hz'⟩
    obtain ⟨hzx, hzy⟩ := Prod.mk.inj hz'
    obtain rfl : z' = z := Subtype.ext hzx
    exact congrArg Subtype.val (Subtype.ext hzy.symm)
  -- Step 2: Continuity via joint evaluation on compact Hausdorff `Z`.
  have hcont : Continuous (ofHomeomorph : (Z ≃ₜ W) → CompactPartialHomeo X Y) := by
    rw [isInducing_graph.continuous_iff]
    have h_eq : (fun e : Z ≃ₜ W ↦ (ofHomeomorph e).graph) =
        fun e ↦ (⊤ : NonemptyCompacts Z).map (fun z : Z ↦ ((z : X), (e z : Y)))
          (by fun_prop) := by
      funext e; apply NonemptyCompacts.ext; ext ⟨x, y⟩
      simp only [graph_def, ofHomeomorph, CompactPartialMap.graph_ofContinuous, Set.mem_range,
        ContinuousMap.coe_mk, Function.comp_apply, NonemptyCompacts.coe_map,
        NonemptyCompacts.coe_top, Set.image_univ]
    change Continuous (fun e : Z ≃ₜ W ↦ (ofHomeomorph e).graph)
    rw [h_eq]
    have : LocallyCompactSpace Z := inferInstance
    exact Continuous.nonemptyCompacts_map' continuous_const
      ((continuous_subtypeVal.comp continuous_snd).prodMk
        (continuous_subtypeVal.comp continuous_eval))
  -- Step 3: Inducing via pullback of Vietoris upper subbasic opens, then conclude closed range.
  have hind : Topology.IsInducing (ofHomeomorph : (Z ≃ₜ W) → CompactPartialHomeo X Y) := by
    refine ⟨le_antisymm hcont.le_induced ?_⟩
    change induced ofHomeomorph inferInstance ≤ Homeomorph.bilateralCompactOpen
    rw [Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_compact_t2,
      Homeomorph.forwardCompactOpen_eq_generateFrom]
    refine le_generateFrom ?_
    rintro s ⟨K, hK, U, hU, rfl⟩
    obtain ⟨V', hV'o, rfl⟩ := isOpen_induced_iff.mp hU
    let Ω : Set (X × Y) := ((Subtype.val '' K)ᶜ ×ˢ univ) ∪ (univ ×ˢ V')
    have hΩo : IsOpen Ω :=
      (((hK.image continuous_subtypeVal).isClosed.isOpen_compl).prod isOpen_univ).union
        (isOpen_univ.prod hV'o)
    refine ⟨graph ⁻¹' NonemptyCompacts.vietorisUpper Ω,
      (NonemptyCompacts.isOpen_vietorisUpper hΩo).preimage continuous_graph, ?_⟩
    ext e
    simp only [Set.mem_preimage, NonemptyCompacts.mem_vietorisUpper_iff, graph_def, ofHomeomorph,
      CompactPartialMap.graph_ofContinuous, Set.range_subset_iff, Set.mem_ofPred_eq, Set.MapsTo, Ω]
    constructor
    · intro he z hzK
      rcases he z with ⟨hxK, -⟩ | ⟨-, hyV⟩
      · exact False.elim (hxK ⟨z, hzK, rfl⟩)
      · exact hyV
    · intro he z
      by_cases hzK : z ∈ K
      · exact Or.inr ⟨trivial, he hzK⟩
      · exact Or.inl ⟨fun ⟨z', hz'K, hzz'⟩ ↦ hzK ((Subtype.ext hzz') ▸ hz'K), trivial⟩
  exact ⟨⟨hind, hinj⟩, isClosed_range_ofHomeomorph⟩

/-- Embeds a global homeomorphism `h : X ≃ₜ Y` between nonempty compact spaces as a
`CompactPartialHomeo X Y`. -/
@[expose]
def ofGlobalHomeomorph [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    (h : X ≃ₜ Y) : CompactPartialHomeo X Y :=
  let eX : (⊤ : NonemptyCompacts X) ≃ₜ X :=
    (Homeomorph.setCongr NonemptyCompacts.coe_top).trans (Homeomorph.Set.univ X)
  let eY : (⊤ : NonemptyCompacts Y) ≃ₜ Y :=
    (Homeomorph.setCongr NonemptyCompacts.coe_top).trans (Homeomorph.Set.univ Y)
  ofHomeomorph ((eX.trans h).trans eY.symm)

private lemma continuous_arrowConj {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D]
    [LocallyCompactSpace C] [LocallyCompactSpace D] (α : A ≃ₜ C) (β : D ≃ₜ B) :
    Continuous (fun φ : C ≃ₜ D ↦ (α.trans φ).trans β) := by
  rw [Homeomorph.isInducing_bilateralEmbedding.continuous_iff]
  have h_eq : (fun φ : C ≃ₜ D ↦ Homeomorph.bilateralEmbedding ((α.trans φ).trans β)) =
      fun φ ↦ ((β.toContinuousMap.comp φ.toContinuousMap).comp α.toContinuousMap,
        (α.symm.toContinuousMap.comp φ.symm.toContinuousMap).comp β.symm.toContinuousMap) := by
    funext φ; ext1 <;> (ext z; simp)
  change Continuous (fun φ : C ≃ₜ D ↦ Homeomorph.bilateralEmbedding ((α.trans φ).trans β))
  rw [h_eq]
  refine Continuous.prodMk
    (((continuous_const : Continuous fun _ : C ≃ₜ D ↦ β.toContinuousMap).compCM
      Homeomorph.continuous_toContinuousMap).compCM continuous_const)
    (((continuous_const : Continuous fun _ : C ≃ₜ D ↦ α.symm.toContinuousMap).compCM
      (Homeomorph.continuous_toContinuousMap.comp Homeomorph.continuous_symm_bilateral)).compCM
        continuous_const)

/-- When $X$ and $Y$ are nonempty compact Hausdorff spaces,
`ofGlobalHomeomorph : (X ≃ₜ Y) → CompactPartialHomeo X Y` is a closed topological embedding. -/
theorem isClosedEmbedding_ofGlobalHomeomorph [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] [T2Space X] [T2Space Y] :
    Topology.IsClosedEmbedding (ofGlobalHomeomorph : (X ≃ₜ Y) → CompactPartialHomeo X Y) := by
  have : LocallyCompactSpace X := inferInstance
  have : LocallyCompactSpace Y := inferInstance
  let eX : (⊤ : NonemptyCompacts X) ≃ₜ X :=
    (Homeomorph.setCongr NonemptyCompacts.coe_top).trans (Homeomorph.Set.univ X)
  let eY : (⊤ : NonemptyCompacts Y) ≃ₜ Y :=
    (Homeomorph.setCongr NonemptyCompacts.coe_top).trans (Homeomorph.Set.univ Y)
  let Φ : (X ≃ₜ Y) ≃ₜ ((⊤ : NonemptyCompacts X) ≃ₜ (⊤ : NonemptyCompacts Y)) :=
    { toFun := fun h ↦ (eX.trans h).trans eY.symm
      invFun := fun k ↦ (eX.symm.trans k).trans eY
      left_inv := fun h ↦ by ext x; simp
      right_inv := fun k ↦ by ext z; simp
      continuous_toFun := continuous_arrowConj eX eY.symm
      continuous_invFun := continuous_arrowConj eX.symm eY }
  exact isClosedEmbedding_ofHomeomorph.comp Φ.isClosedEmbedding

/-- For any Hausdorff space $X$ and closed family `S : Set (NonemptyCompacts X)`, the locus
`{h : CompactPartialHomeo X X | h.dom = h.cod ∧ h.dom ∈ S}` is closed in
`CompactPartialHomeo X X`. -/
theorem isClosed_setOf_dom_eq_cod_and_mem [T2Space X] {S : Set (NonemptyCompacts X)}
    (hS : IsClosed S) :
    IsClosed {h : CompactPartialHomeo X X | h.dom = h.cod ∧ h.dom ∈ S} := by
  have h_eq : {h : CompactPartialHomeo X X | h.dom = h.cod ∧ h.dom ∈ S} =
      ((fun h : CompactPartialHomeo X X ↦ (h.dom, h.cod)) ⁻¹' Set.diagonal (NonemptyCompacts X)) ∩
        (dom ⁻¹' S) := by
    ext h; simp [Set.mem_diagonal_iff]
  rw [h_eq]
  exact (isClosed_diagonal.preimage (continuous_dom.prodMk continuous_cod)).inter
    (hS.preimage continuous_dom)

/-- When $X$ is a compact Polish space and `S : Set (NonemptyCompacts X)` is closed, the subspace
`{h : CompactPartialHomeo X X | h.dom = h.cod ∧ h.dom ∈ S}` is a Polish space. -/
theorem polishSpace_setOf_dom_eq_cod_and_mem [CompactSpace X] [PolishSpace X]
    {S : Set (NonemptyCompacts X)} (hS : IsClosed S) :
    PolishSpace {h : CompactPartialHomeo X X | h.dom = h.cod ∧ h.dom ∈ S} :=
  (isClosed_setOf_dom_eq_cod_and_mem hS).polishSpace

/-- When $X$ is compact Hausdorff second-countable and `S : Set (NonemptyCompacts X)` is closed,
`{h : CompactPartialHomeo X X | h.dom = h.cod ∧ h.dom ∈ S}` is a Polish space. -/
theorem polishSpace_setOf_dom_eq_cod_and_mem_of_compact_t2 [CompactSpace X]
    [T2Space X] [SecondCountableTopology X] {S : Set (NonemptyCompacts X)} (hS : IsClosed S) :
    PolishSpace {h : CompactPartialHomeo X X | h.dom = h.cod ∧ h.dom ∈ S} :=
  have : PolishSpace X := TopologicalSpace.polishSpace_of_compact_t2_secondCountable X
  polishSpace_setOf_dom_eq_cod_and_mem hS

end PolishAndClosedEmbeddings

end CompactPartialHomeo

/-! ### Part 3: Domain-Authentic Positive and Sharpness Witnesses on `unitInterval` -/

section UnitIntervalWitnesses

open scoped unitInterval

/-- Positive witness on `unitInterval`: the global homeomorphism group
`unitInterval ≃ₜ unitInterval` embeds as a closed subspace of the Polish space
`CompactPartialHomeo unitInterval unitInterval`. -/
theorem isClosedEmbedding_ofGlobalHomeomorph_unitInterval :
    Topology.IsClosedEmbedding
      (CompactPartialHomeo.ofGlobalHomeomorph :
        (unitInterval ≃ₜ unitInterval) → CompactPartialHomeo unitInterval unitInterval) ∧
      PolishSpace (CompactPartialHomeo unitInterval unitInterval) := by
  have : PolishSpace unitInterval :=
    TopologicalSpace.polishSpace_of_compact_t2_secondCountable unitInterval
  exact ⟨CompactPartialHomeo.isClosedEmbedding_ofGlobalHomeomorph, inferInstance⟩

/-- Constant zero map on `unitInterval` viewed as an element of
`CompactPartialMap unitInterval unitInterval`. -/
@[expose]
noncomputable def constZeroUnitInterval : CompactPartialMap unitInterval unitInterval :=
  CompactPartialMap.ofContinuous
    (Z := (⊤ : NonemptyCompacts unitInterval)) (ContinuousMap.const _ (0 : unitInterval))

/-- `constZeroUnitInterval` is a compact partial continuous map on `unitInterval` that does not
belong to the range of `CompactPartialHomeo.toCompactPartialMap`. -/
theorem constZeroUnitInterval_notMem_range_toCompactPartialMap :
    constZeroUnitInterval ∉
      Set.range (CompactPartialHomeo.toCompactPartialMap :
        CompactPartialHomeo unitInterval unitInterval →
          CompactPartialMap unitInterval unitInterval) := by
  rintro ⟨h, hh⟩
  have h0 : ((0 : unitInterval), (0 : unitInterval)) ∈ h.graph := by
    change ((0 : unitInterval), (0 : unitInterval)) ∈ h.toCompactPartialMap.graph
    rw [hh]; exact ⟨⟨0, Set.mem_univ _⟩, rfl⟩
  have h1 : ((1 : unitInterval), (0 : unitInterval)) ∈ h.graph := by
    change ((1 : unitInterval), (0 : unitInterval)) ∈ h.toCompactPartialMap.graph
    rw [hh]; exact ⟨⟨1, Set.mem_univ _⟩, rfl⟩
  exact zero_ne_one (congrArg Subtype.val (h.inj_on h0 h1))

/-- The two-point vertical fiber `{(0, 0), (0, 1)}` in
`NonemptyCompacts (unitInterval × unitInterval)`. -/
@[expose]
noncomputable def twoPointVerticalUnitInterval :
    NonemptyCompacts (unitInterval × unitInterval) :=
  ({((0 : unitInterval), (0 : unitInterval))} : NonemptyCompacts (unitInterval × unitInterval)) ⊔
    {((0 : unitInterval), (1 : unitInterval))}

/-- `twoPointVerticalUnitInterval` belongs to `NonemptyCompacts (unitInterval × unitInterval)`
outside the range of `CompactPartialMap.graph`, separating the partial-map hyperspace from the
ambient nonempty compact hyperspace. -/
theorem twoPointVerticalUnitInterval_notMem_range_graph :
    twoPointVerticalUnitInterval ∉
      Set.range (CompactPartialMap.graph :
        CompactPartialMap unitInterval unitInterval →
          NonemptyCompacts (unitInterval × unitInterval)) := by
  rintro ⟨f, hf⟩
  have h0 : ((0 : unitInterval), (0 : unitInterval)) ∈ f.graph := by rw [hf]; exact Or.inl rfl
  have h1 : ((0 : unitInterval), (1 : unitInterval)) ∈ f.graph := by rw [hf]; exact Or.inr rfl
  exact zero_ne_one (congrArg Subtype.val (f.single_valued h0 h1))

end UnitIntervalWitnesses

end TopologicalSpace
