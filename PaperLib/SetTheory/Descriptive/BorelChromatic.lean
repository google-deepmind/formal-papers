module

public import PaperLib.SetTheory.Descriptive.BorelDigraph
public import PaperLib.SetTheory.Descriptive.BoundedDegreeColoring
public import TauCeti.SetTheory.Descriptive.GSGraph

import TauCeti.SetTheory.Descriptive.GZeroDichotomy
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Borel Chromatic Numbers and Homomorphism Relations for Simple Graphs

This module develops continuous and Borel homomorphisms, continuous homomorphic equivalence, and
the Kechris–Solecki–Todorcevic Borel chromatic number for undirected simple graphs (`SimpleGraph`),
bridging `PaperLib.SetTheory.Descriptive.BorelDigraph`,
`PaperLib.SetTheory.Descriptive.BoundedDegreeColoring`, and
`TauCeti.SetTheory.Descriptive.GZeroDichotomy`:

1. **Continuous and Borel homomorphism relations (`SimpleGraph`)**:
   `SimpleGraph.HasContinuousHom`, `SimpleGraph.HasBorelHom`, and
   `SimpleGraph.ContinuouslyHomEquiv`, their preorder and equivalence laws, compatibility with
   subgraph inclusion and induced subgraphs, and bridges to `Descriptive.RelDigraph.ofSimpleGraph`
   and `SimpleGraph.IsBorelProperColoring`.
2. **Undirected Borel chromatic number (`SimpleGraph.borelChromaticNumber`)**:
   monotonicity along Borel and continuous homomorphisms, invariance under continuous homomorphic
   equivalence, subgraph and induced-subgraph monotonicity, finite and countable coloring
   characterizations (`≤ k`, `≤ 2`, `< ℵ₀`, `≤ ℵ₀`), the Kechris–Solecki–Todorcevic bounded-degree
   bound `χ_B(G) ≤ k + 1` on standard Borel and Polish Borel spaces, and the `G₀` dichotomy
   reformulation (`SimpleGraph.borelChromaticNumber_le_aleph0_xor_hasContinuousHom_gZero`).
3. **Domain-authentic witnesses**:
   exact evaluations on empty graphs (`⊥` on empty and nonempty spaces) and the `1`-regular
   matching graph `Descriptive.matchingGraph` (`χ_B = 2`), together with uncountability of the Borel
   chromatic number of `TauCeti.gZero` (`ℵ₀ < TauCeti.gZero.borelChromaticNumber`).

## Main declarations

- `SimpleGraph.borelChromaticNumber`, `SimpleGraph.HasContinuousHom`, `SimpleGraph.HasBorelHom`,
  `SimpleGraph.ContinuouslyHomEquiv`: Borel chromatic number, continuous and Borel homomorphism
  relations, and continuous homomorphic equivalence on `SimpleGraph`.
- `SimpleGraph.hasContinuousHom_ofSimpleGraph_iff`, `SimpleGraph.hasBorelHom_ofSimpleGraph_iff`,
  `SimpleGraph.isBorelColoring_ofSimpleGraph_iff`, `SimpleGraph.HasContinuousHom.hasBorelHom`:
  bridges between `SimpleGraph` and `Descriptive.RelDigraph.ofSimpleGraph`.
- `SimpleGraph.borelChromaticNumber_le_of_hasBorelHom`,
  `SimpleGraph.borelChromaticNumber_le_of_hasContinuousHom`,
  `SimpleGraph.ContinuouslyHomEquiv.borelChromaticNumber_eq`,
  `SimpleGraph.borelChromaticNumber_mono`, `SimpleGraph.borelChromaticNumber_induce_le`:
  homomorphism and subgraph monotonicity of `SimpleGraph.borelChromaticNumber`.
- `SimpleGraph.borelChromaticNumber_le_natCast_iff`,
  `SimpleGraph.borelChromaticNumber_le_two_iff`,
  `SimpleGraph.borelChromaticNumber_le_two_iff_exists_measurableSet_isIndepSet`,
  `SimpleGraph.borelChromaticNumber_lt_aleph0_iff`,
  `SimpleGraph.borelChromaticNumber_le_aleph0_iff`,
  `SimpleGraph.IsBorelGraph.borelChromaticNumber_le_succ_of_hasBoundedDegree`,
  `SimpleGraph.IsBorelGraph.borelChromaticNumber_le_succ_of_polish`,
  `SimpleGraph.borelChromaticNumber_le_aleph0_xor_hasContinuousHom_gZero`: finite and countable
  coloring characterizations, the KST `(k + 1)`-bound, and the `G₀` dichotomy.
- `SimpleGraph.borelChromaticNumber_bot_of_isEmpty`, `SimpleGraph.borelChromaticNumber_bot`,
  `SimpleGraph.two_le_borelChromaticNumber_iff_ne_bot`,
  `SimpleGraph.borelChromaticNumber_matchingGraph`,
  `SimpleGraph.borelChromaticNumber_gZero_gt_aleph0`: exact evaluations and `G₀` lower bound.

## References

* Tonatiuh Matos-Wiederhold, *A Concise Proof of the $L_0$ Dichotomy*, arXiv:2604.02589 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Cardinal MeasureTheory Set

namespace SimpleGraph

section HomRelations

/-- Existence of a continuous graph homomorphism `H →g G` between simple graphs on topological
spaces (`H.HasContinuousHom G`). -/
def HasContinuousHom {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : SimpleGraph X) (G : SimpleGraph Y) : Prop :=
  ∃ f : H →g G, Continuous f

lemma hasContinuousHom_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : SimpleGraph X) (G : SimpleGraph Y) :
    H.HasContinuousHom G = ∃ f : H →g G, Continuous f :=
  rfl

@[simp, grind =]
lemma hasContinuousHom_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {H : SimpleGraph X} {G : SimpleGraph Y} :
    H.HasContinuousHom G ↔ ∃ f : H →g G, Continuous f :=
  Iff.rfl

/-- Reflexivity of `SimpleGraph.HasContinuousHom`. -/
@[refl]
protected theorem HasContinuousHom.refl {X : Type*} [TopologicalSpace X] (G : SimpleGraph X) :
    G.HasContinuousHom G :=
  ⟨Hom.id, continuous_id⟩

protected theorem HasContinuousHom.rfl {X : Type*} [TopologicalSpace X] {G : SimpleGraph X} :
    G.HasContinuousHom G :=
  .refl G

/-- Transitivity of `SimpleGraph.HasContinuousHom`. -/
@[trans]
protected theorem HasContinuousHom.trans {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {H : SimpleGraph X} {G : SimpleGraph Y} {K : SimpleGraph Z}
    (h₁ : H.HasContinuousHom G) (h₂ : G.HasContinuousHom K) : H.HasContinuousHom K := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨g.comp f, hg.comp hf⟩

/-- Any subgraph `G₁ ≤ G₂` admits the identity as a continuous graph homomorphism into `G₂`. -/
lemma hasContinuousHom_of_le {X : Type*} [TopologicalSpace X] {G₁ G₂ : SimpleGraph X}
    (hle : G₁ ≤ G₂) : G₁.HasContinuousHom G₂ :=
  ⟨Hom.ofLE hle, continuous_id⟩

/-- Every induced subgraph `G.induce s` admits a continuous homomorphism into `G` via subtype
inclusion. -/
lemma hasContinuousHom_induce {X : Type*} [TopologicalSpace X] (G : SimpleGraph X) (s : Set X) :
    (G.induce s).HasContinuousHom G :=
  ⟨Hom.comap (Function.Embedding.subtype _) G, continuous_subtypeVal⟩

/-- Existence of a Borel-measurable graph homomorphism `H →g G` between simple graphs on measurable
spaces (`H.HasBorelHom G`). -/
def HasBorelHom {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (H : SimpleGraph X) (G : SimpleGraph Y) : Prop :=
  ∃ f : H →g G, Measurable f

lemma hasBorelHom_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (H : SimpleGraph X) (G : SimpleGraph Y) :
    H.HasBorelHom G = ∃ f : H →g G, Measurable f :=
  rfl

@[simp, grind =]
lemma hasBorelHom_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {H : SimpleGraph X} {G : SimpleGraph Y} :
    H.HasBorelHom G ↔ ∃ f : H →g G, Measurable f :=
  Iff.rfl

/-- Reflexivity of `SimpleGraph.HasBorelHom`. -/
@[refl]
protected theorem HasBorelHom.refl {X : Type*} [MeasurableSpace X] (G : SimpleGraph X) :
    G.HasBorelHom G :=
  ⟨Hom.id, measurable_id⟩

protected theorem HasBorelHom.rfl {X : Type*} [MeasurableSpace X] {G : SimpleGraph X} :
    G.HasBorelHom G :=
  .refl G

/-- Transitivity of `SimpleGraph.HasBorelHom`. -/
@[trans]
protected theorem HasBorelHom.trans {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {H : SimpleGraph X} {G : SimpleGraph Y} {K : SimpleGraph Z}
    (h₁ : H.HasBorelHom G) (h₂ : G.HasBorelHom K) : H.HasBorelHom K := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨g.comp f, hg.comp hf⟩

/-- Any subgraph `G₁ ≤ G₂` admits the identity as a Borel graph homomorphism into `G₂`. -/
lemma hasBorelHom_of_le {X : Type*} [MeasurableSpace X] {G₁ G₂ : SimpleGraph X}
    (hle : G₁ ≤ G₂) : G₁.HasBorelHom G₂ :=
  ⟨Hom.ofLE hle, measurable_id⟩

/-- Every induced subgraph `G.induce s` admits a Borel homomorphism into `G` via subtype
inclusion. -/
lemma hasBorelHom_induce {X : Type*} [MeasurableSpace X] (G : SimpleGraph X) (s : Set X) :
    (G.induce s).HasBorelHom G :=
  ⟨Hom.comap (Function.Embedding.subtype _) G, measurable_subtypeVal⟩

/-- When `X` has measurable open sets and `Y` carries its Borel σ-algebra, every continuous graph
homomorphism from `H` to `G` is a Borel graph homomorphism. -/
theorem HasContinuousHom.hasBorelHom {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {H : SimpleGraph X} {G : SimpleGraph Y} (h : H.HasContinuousHom G) : H.HasBorelHom G := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.measurable⟩

/-- Two simple graphs `H` and `G` on topological spaces are **continuously homomorphically
equivalent** (`H.ContinuouslyHomEquiv G`) if each admits a continuous graph homomorphism into the
other. -/
def ContinuouslyHomEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : SimpleGraph X) (G : SimpleGraph Y) : Prop :=
  H.HasContinuousHom G ∧ G.HasContinuousHom H

lemma continuouslyHomEquiv_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : SimpleGraph X) (G : SimpleGraph Y) :
    H.ContinuouslyHomEquiv G = (H.HasContinuousHom G ∧ G.HasContinuousHom H) :=
  rfl

@[simp, grind =]
lemma continuouslyHomEquiv_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {H : SimpleGraph X} {G : SimpleGraph Y} :
    H.ContinuouslyHomEquiv G ↔ H.HasContinuousHom G ∧ G.HasContinuousHom H :=
  Iff.rfl

/-- Reflexivity of `SimpleGraph.ContinuouslyHomEquiv`. -/
@[refl]
protected theorem ContinuouslyHomEquiv.refl {X : Type*} [TopologicalSpace X] (G : SimpleGraph X) :
    G.ContinuouslyHomEquiv G :=
  ⟨.rfl, .rfl⟩

protected theorem ContinuouslyHomEquiv.rfl {X : Type*} [TopologicalSpace X] {G : SimpleGraph X} :
    G.ContinuouslyHomEquiv G :=
  .refl G

/-- Symmetry of `SimpleGraph.ContinuouslyHomEquiv`. -/
@[symm]
protected theorem ContinuouslyHomEquiv.symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {H : SimpleGraph X} {G : SimpleGraph Y} (h : H.ContinuouslyHomEquiv G) :
    G.ContinuouslyHomEquiv H :=
  ⟨h.2, h.1⟩

/-- Symmetry of `SimpleGraph.ContinuouslyHomEquiv` as an equivalence of propositions. -/
theorem continuouslyHomEquiv_comm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {H : SimpleGraph X} {G : SimpleGraph Y} :
    H.ContinuouslyHomEquiv G ↔ G.ContinuouslyHomEquiv H :=
  ⟨.symm, .symm⟩

/-- Transitivity of `SimpleGraph.ContinuouslyHomEquiv`. -/
@[trans]
protected theorem ContinuouslyHomEquiv.trans {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {H : SimpleGraph X} {G : SimpleGraph Y}
    {K : SimpleGraph Z} (h₁ : H.ContinuouslyHomEquiv G) (h₂ : G.ContinuouslyHomEquiv K) :
    H.ContinuouslyHomEquiv K :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Continuous homomorphic equivalence on the left preserves `SimpleGraph.HasContinuousHom`. -/
lemma ContinuouslyHomEquiv.hasContinuousHom_iff_left {X₁ X₂ Y : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace Y] {H₁ : SimpleGraph X₁} {H₂ : SimpleGraph X₂}
    {G : SimpleGraph Y} (h : H₁.ContinuouslyHomEquiv H₂) :
    H₁.HasContinuousHom G ↔ H₂.HasContinuousHom G :=
  ⟨h.2.trans, h.1.trans⟩

/-- Continuous homomorphic equivalence on the right preserves `SimpleGraph.HasContinuousHom`. -/
lemma ContinuouslyHomEquiv.hasContinuousHom_iff_right {X Y₁ Y₂ : Type*} [TopologicalSpace X]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] {H : SimpleGraph X} {G₁ : SimpleGraph Y₁}
    {G₂ : SimpleGraph Y₂} (h : G₁.ContinuouslyHomEquiv G₂) :
    H.HasContinuousHom G₁ ↔ H.HasContinuousHom G₂ :=
  ⟨fun h₁ ↦ h₁.trans h.1, fun h₂ ↦ h₂.trans h.2⟩

end HomRelations

section DigraphBridges

/-- Bridge between `Descriptive.RelDigraph.HasContinuousHom` on `ofSimpleGraph` and
`SimpleGraph.HasContinuousHom`. -/
@[simp high, grind =]
theorem hasContinuousHom_ofSimpleGraph_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {H : SimpleGraph X} {G : SimpleGraph Y} :
    (Descriptive.RelDigraph.ofSimpleGraph H).HasContinuousHom
      (Descriptive.RelDigraph.ofSimpleGraph G) ↔ H.HasContinuousHom G := by
  rw [Descriptive.RelDigraph.hasContinuousHom_iff, hasContinuousHom_iff]
  refine ⟨fun ⟨f, hf_cont, hf_hom⟩ ↦ ⟨⟨f, ?_⟩, hf_cont⟩,
    fun ⟨f, hf_cont⟩ ↦ ⟨f, hf_cont, ?_⟩⟩
  · intro x y hadj
    rw [← Descriptive.RelDigraph.adj_ofSimpleGraph_iff] at hadj ⊢
    exact Descriptive.RelDigraph.isHom_iff.mp hf_hom hadj
  · rw [Descriptive.RelDigraph.isHom_iff]
    intro x y hadj
    rw [Descriptive.RelDigraph.adj_ofSimpleGraph_iff] at hadj ⊢
    exact f.map_adj hadj

/-- Bridge between `Descriptive.RelDigraph.HasBorelHom` on `ofSimpleGraph` and
`SimpleGraph.HasBorelHom`. -/
@[simp high, grind =]
theorem hasBorelHom_ofSimpleGraph_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {H : SimpleGraph X} {G : SimpleGraph Y} :
    (Descriptive.RelDigraph.ofSimpleGraph H).HasBorelHom
      (Descriptive.RelDigraph.ofSimpleGraph G) ↔ H.HasBorelHom G := by
  rw [Descriptive.RelDigraph.hasBorelHom_iff, hasBorelHom_iff]
  refine ⟨fun ⟨f, hf_meas, hf_hom⟩ ↦ ⟨⟨f, ?_⟩, hf_meas⟩,
    fun ⟨f, hf_meas⟩ ↦ ⟨f, hf_meas, ?_⟩⟩
  · intro x y hadj
    rw [← Descriptive.RelDigraph.adj_ofSimpleGraph_iff] at hadj ⊢
    exact Descriptive.RelDigraph.isHom_iff.mp hf_hom hadj
  · rw [Descriptive.RelDigraph.isHom_iff]
    intro x y hadj
    rw [Descriptive.RelDigraph.adj_ofSimpleGraph_iff] at hadj ⊢
    exact f.map_adj hadj

/-- Bridge between `Descriptive.RelDigraph.IsBorelColoring` on `ofSimpleGraph G` and
`SimpleGraph.IsBorelProperColoring` on `G`. -/
@[simp high, grind =]
theorem isBorelColoring_ofSimpleGraph_iff {X α : Type*} [MeasurableSpace X] [MeasurableSpace α]
    {G : SimpleGraph X} {c : X → α} :
    (Descriptive.RelDigraph.ofSimpleGraph G).IsBorelColoring c ↔ G.IsBorelProperColoring c := by
  rw [Descriptive.RelDigraph.isBorelColoring_iff, Descriptive.RelDigraph.isColoring_iff,
    isBorelProperColoring_iff]
  simp only [Descriptive.RelDigraph.adj_ofSimpleGraph_iff]

/-- Bridge between `Descriptive.RelDigraph.IsBorel` on `ofSimpleGraph G` and
`SimpleGraph.IsBorelGraph`. -/
@[grind =]
theorem isBorel_ofSimpleGraph_iff_isBorelGraph {X : Type*} [MeasurableSpace X]
    {G : SimpleGraph X} :
    (Descriptive.RelDigraph.ofSimpleGraph G).IsBorel ↔ G.IsBorelGraph := by
  rw [Descriptive.RelDigraph.isBorel_ofSimpleGraph_iff, isBorelGraph_iff]

/-- `Descriptive.RelDigraph.ofSimpleGraph` sends `⊥ : SimpleGraph X` to
`Descriptive.RelDigraph.empty X`. -/
@[simp, grind =]
lemma ofSimpleGraph_bot (X : Type*) :
    Descriptive.RelDigraph.ofSimpleGraph (⊥ : SimpleGraph X) = Descriptive.RelDigraph.empty X :=
  Descriptive.RelDigraph.ext_adj fun x y ↦ by
    simp only [Descriptive.RelDigraph.adj_ofSimpleGraph_iff, bot_adj,
      Descriptive.RelDigraph.not_adj_empty]

end DigraphBridges

section BorelChromaticNumber

/-- The **Borel chromatic number** `χ_B(G)` of an undirected simple graph `G : SimpleGraph X` on a
measurable space `X`, defined as the Borel chromatic number of the associated symmetric directed
graph `Descriptive.RelDigraph.ofSimpleGraph G`. -/
noncomputable def borelChromaticNumber {X : Type*} [MeasurableSpace X] (G : SimpleGraph X) :
    Cardinal.{0} :=
  (Descriptive.RelDigraph.ofSimpleGraph G).borelChromaticNumber

lemma borelChromaticNumber_def {X : Type*} [MeasurableSpace X] (G : SimpleGraph X) :
    G.borelChromaticNumber = (Descriptive.RelDigraph.ofSimpleGraph G).borelChromaticNumber :=
  rfl

/-- Rewrite `G.borelChromaticNumber` as the digraph Borel chromatic number of
`Descriptive.RelDigraph.ofSimpleGraph G`. -/
theorem borelChromaticNumber_eq_ofSimpleGraph {X : Type*} [MeasurableSpace X] (G : SimpleGraph X) :
    G.borelChromaticNumber = (Descriptive.RelDigraph.ofSimpleGraph G).borelChromaticNumber :=
  rfl

@[simp, grind =]
lemma borelChromaticNumber_ofSimpleGraph {X : Type*} [MeasurableSpace X] (G : SimpleGraph X) :
    (Descriptive.RelDigraph.ofSimpleGraph G).borelChromaticNumber = G.borelChromaticNumber :=
  rfl

/-- **Monotonicity of `borelChromaticNumber` along Borel homomorphisms**: if `H.HasBorelHom G`,
then `H.borelChromaticNumber ≤ G.borelChromaticNumber`. -/
theorem borelChromaticNumber_le_of_hasBorelHom {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {H : SimpleGraph X} {G : SimpleGraph Y} (h : H.HasBorelHom G) :
    H.borelChromaticNumber ≤ G.borelChromaticNumber :=
  Descriptive.RelDigraph.borelChromaticNumber_le_of_hasBorelHom
    (hasBorelHom_ofSimpleGraph_iff.mpr h)

/-- **Monotonicity of `borelChromaticNumber` along continuous homomorphisms**: when `X` has
measurable open sets and `Y` carries its Borel σ-algebra, `H.HasContinuousHom G` implies
`H.borelChromaticNumber ≤ G.borelChromaticNumber`. -/
theorem borelChromaticNumber_le_of_hasContinuousHom {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {H : SimpleGraph X} {G : SimpleGraph Y} (h : H.HasContinuousHom G) :
    H.borelChromaticNumber ≤ G.borelChromaticNumber :=
  borelChromaticNumber_le_of_hasBorelHom h.hasBorelHom

/-- Continuously homomorphically equivalent simple graphs on Borel spaces have equal Borel
chromatic numbers. -/
theorem ContinuouslyHomEquiv.borelChromaticNumber_eq {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {H : SimpleGraph X} {G : SimpleGraph Y} (h : H.ContinuouslyHomEquiv G) :
    H.borelChromaticNumber = G.borelChromaticNumber :=
  le_antisymm (borelChromaticNumber_le_of_hasContinuousHom h.1)
    (borelChromaticNumber_le_of_hasContinuousHom h.2)

/-- Monotonicity of `SimpleGraph.borelChromaticNumber` under subgraph inclusion `G₁ ≤ G₂`. -/
theorem borelChromaticNumber_mono {X : Type*} [MeasurableSpace X] {G₁ G₂ : SimpleGraph X}
    (hle : G₁ ≤ G₂) : G₁.borelChromaticNumber ≤ G₂.borelChromaticNumber :=
  borelChromaticNumber_le_of_hasBorelHom (hasBorelHom_of_le hle)

/-- For every subset `s : Set X`, `(G.induce s).borelChromaticNumber ≤ G.borelChromaticNumber`. -/
theorem borelChromaticNumber_induce_le {X : Type*} [MeasurableSpace X] (G : SimpleGraph X)
    (s : Set X) : (G.induce s).borelChromaticNumber ≤ G.borelChromaticNumber :=
  borelChromaticNumber_le_of_hasBorelHom (hasBorelHom_induce G s)

/-- For every `k : ℕ`, `G.borelChromaticNumber ≤ k` if and only if `G` admits a Borel proper
coloring `c : X → Fin k`. -/
theorem borelChromaticNumber_le_natCast_iff {X : Type*} [MeasurableSpace X] {G : SimpleGraph X}
    {k : ℕ} :
    G.borelChromaticNumber ≤ (k : Cardinal.{0}) ↔ ∃ c : X → Fin k, G.IsBorelProperColoring c := by
  rw [borelChromaticNumber_def, Descriptive.RelDigraph.borelChromaticNumber_le_natCast_iff]
  exact exists_congr fun _ ↦ isBorelColoring_ofSimpleGraph_iff

/-- For every `k : ℕ`, `G.borelChromaticNumber ≤ k` if and only if `G` admits a Borel homomorphism
into the complete graph `⊤ : SimpleGraph (Fin k)`. -/
theorem borelChromaticNumber_le_natCast_iff_hasBorelHom_top {X : Type*} [MeasurableSpace X]
    {G : SimpleGraph X} {k : ℕ} :
    G.borelChromaticNumber ≤ (k : Cardinal.{0}) ↔ G.HasBorelHom (⊤ : SimpleGraph (Fin k)) := by
  rw [borelChromaticNumber_le_natCast_iff, hasBorelHom_iff]
  exact ⟨fun ⟨_, hc⟩ ↦ ⟨hc.toColoring, hc.measurable⟩,
    fun ⟨f, hf⟩ ↦ ⟨f, (isBorelProperColoring_coe_iff f).mpr hf⟩⟩

/-- `G.borelChromaticNumber ≤ 2` if and only if `G` admits a Borel proper `2`-coloring
`c : X → Fin 2`. -/
theorem borelChromaticNumber_le_two_iff {X : Type*} [MeasurableSpace X] {G : SimpleGraph X} :
    G.borelChromaticNumber ≤ 2 ↔ ∃ c : X → Fin 2, G.IsBorelProperColoring c := by
  simpa using borelChromaticNumber_le_natCast_iff (G := G) (k := 2)

/-- `G.borelChromaticNumber ≤ 2` if and only if `X` admits a measurable bipartition `X = I ∪ Iᶜ`
into two `G`-independent sets. -/
theorem borelChromaticNumber_le_two_iff_exists_measurableSet_isIndepSet {X : Type*}
    [MeasurableSpace X] {G : SimpleGraph X} :
    G.borelChromaticNumber ≤ 2 ↔
      ∃ I : Set X, MeasurableSet I ∧ G.IsIndepSet I ∧ G.IsIndepSet Iᶜ := by
  rw [borelChromaticNumber_le_two_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c ⁻¹' {0}, hc.measurableSet_preimage_singleton 0,
      hc.isIndepSet_preimage_singleton 0, ?_⟩
    have hcompl : (c ⁻¹' {0})ᶜ = c ⁻¹' {1} := by
      ext x
      simp only [mem_compl_iff, mem_preimage, mem_singleton_iff, Fin.ext_iff, Fin.val_zero,
        Fin.val_one]
      have hlt := (c x).isLt
      omega
    rw [hcompl]
    exact hc.isIndepSet_preimage_singleton 1
  · rintro ⟨I, hI_meas, hI_ind, hIc_ind⟩
    classical
    refine ⟨fun x ↦ if x ∈ I then 0 else 1,
      Measurable.ite hI_meas measurable_const measurable_const, fun x y hadj heq ↦ ?_⟩
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
    · exact hI_ind hx hy (G.ne_of_adj hadj) hadj
    · simp [hx, hy] at heq
    · simp [hx, hy] at heq
    · exact hIc_ind hx hy (G.ne_of_adj hadj) hadj

/-- `G.borelChromaticNumber < ℵ₀` if and only if `G` admits a Borel proper `k`-coloring
`c : X → Fin k` for some `k : ℕ`. -/
theorem borelChromaticNumber_lt_aleph0_iff {X : Type*} [MeasurableSpace X] {G : SimpleGraph X} :
    G.borelChromaticNumber < ℵ₀ ↔ ∃ (k : ℕ) (c : X → Fin k), G.IsBorelProperColoring c := by
  rw [borelChromaticNumber_def, Descriptive.RelDigraph.borelChromaticNumber_lt_aleph0_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ isBorelColoring_ofSimpleGraph_iff

/-- `G.borelChromaticNumber ≤ ℵ₀` if and only if `G` admits a countable Borel proper coloring
`c : X → ℕ`. -/
theorem borelChromaticNumber_le_aleph0_iff {X : Type*} [MeasurableSpace X] {G : SimpleGraph X} :
    G.borelChromaticNumber ≤ ℵ₀ ↔ ∃ c : X → ℕ, G.IsBorelProperColoring c := by
  rw [borelChromaticNumber_def, Descriptive.RelDigraph.borelChromaticNumber_le_aleph0_iff]
  exact exists_congr fun _ ↦ isBorelColoring_ofSimpleGraph_iff

/-- Bridge between `G.borelChromaticNumber ≤ ℵ₀` and existence of a measurable `G.Coloring ℕ`. -/
theorem borelChromaticNumber_le_aleph0_iff_exists_measurable_coloring {X : Type*}
    [MeasurableSpace X] {G : SimpleGraph X} :
    G.borelChromaticNumber ≤ ℵ₀ ↔ ∃ C : G.Coloring ℕ, Measurable C := by
  rw [borelChromaticNumber_le_aleph0_iff]
  exact ⟨fun ⟨_, hc⟩ ↦ ⟨hc.toColoring, hc.measurable⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, (isBorelProperColoring_coe_iff C).mpr hC⟩⟩

/-- **Kechris–Solecki–Todorcevic bounded-degree Borel chromatic bound**: every Borel graph `G` of
bounded degree `k` on a standard Borel space `X` satisfies `G.borelChromaticNumber ≤ k + 1`. -/
theorem IsBorelGraph.borelChromaticNumber_le_succ_of_hasBoundedDegree {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {k : ℕ} (hk : G.HasBoundedDegree k) :
    G.borelChromaticNumber ≤ (k + 1 : Cardinal.{0}) := by
  exact_mod_cast borelChromaticNumber_le_natCast_iff.mpr
    (hG.exists_isBorelProperColoring_fin hk)

/-- Polish-space specialization of the Kechris–Solecki–Todorcevic bounded-degree Borel chromatic
bound: every Borel graph `G` of bounded degree `k` on a Polish Borel space `X` satisfies
`G.borelChromaticNumber ≤ k + 1`. -/
theorem IsBorelGraph.borelChromaticNumber_le_succ_of_polish {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : SimpleGraph X} (hG : G.IsBorelGraph) {k : ℕ} (hk : G.HasBoundedDegree k) :
    G.borelChromaticNumber ≤ (k + 1 : Cardinal.{0}) :=
  hG.borelChromaticNumber_le_succ_of_hasBoundedDegree hk

/-- Reformulation of the **Kechris–Solecki–Todorcevic `G₀` dichotomy** (`SimpleGraph.g0_dichotomy`)
in terms of `SimpleGraph.borelChromaticNumber` and `SimpleGraph.HasContinuousHom`: any simple graph
`G` with analytic edge relation on a Polish Borel space `X` satisfies either
`G.borelChromaticNumber ≤ ℵ₀` or `TauCeti.gZero.HasContinuousHom G`, and not both. -/
theorem borelChromaticNumber_le_aleph0_xor_hasContinuousHom_gZero {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (G : SimpleGraph X)
    (hG : AnalyticSet {p : X × X | G.Adj p.1 p.2}) :
    Xor (G.borelChromaticNumber ≤ ℵ₀) (TauCeti.gZero.HasContinuousHom G) := by
  rw [borelChromaticNumber_le_aleph0_iff_exists_measurable_coloring, hasContinuousHom_iff]
  exact G.g0_dichotomy hG

end BorelChromaticNumber

section Witnesses

/-- On an empty measurable space `X`, every simple graph `G` has Borel chromatic number `0`. -/
theorem borelChromaticNumber_eq_zero_of_isEmpty {X : Type*} [MeasurableSpace X] [IsEmpty X]
    (G : SimpleGraph X) : G.borelChromaticNumber = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  simpa using borelChromaticNumber_le_natCast_iff (G := G) (k := 0) |>.mpr
    ⟨isEmptyElim, fun _ _ ↦ by convert MeasurableSet.empty; ext x; exact isEmptyElim x,
      fun x ↦ isEmptyElim x⟩

/-- `G.borelChromaticNumber = 0` if and only if the vertex space `X` is empty. -/
theorem borelChromaticNumber_eq_zero_iff {X : Type*} [MeasurableSpace X] {G : SimpleGraph X} :
    G.borelChromaticNumber = 0 ↔ IsEmpty X := by
  refine ⟨fun h0 ↦ ⟨fun x ↦ ?_⟩, fun _ ↦ borelChromaticNumber_eq_zero_of_isEmpty G⟩
  have hle : G.borelChromaticNumber ≤ (0 : ℕ) := by simp [h0]
  obtain ⟨c, -⟩ := borelChromaticNumber_le_natCast_iff.mp hle
  exact Fin.elim0 (c x)

/-- On an empty measurable space `X`, `(⊥ : SimpleGraph X).borelChromaticNumber = 0`. -/
@[simp, grind =]
theorem borelChromaticNumber_bot_of_isEmpty {X : Type*} [MeasurableSpace X] [IsEmpty X] :
    (⊥ : SimpleGraph X).borelChromaticNumber = 0 :=
  borelChromaticNumber_eq_zero_of_isEmpty ⊥

/-- On any nonempty measurable space `X`, `(⊥ : SimpleGraph X).borelChromaticNumber = 1`. -/
@[simp, grind =]
theorem borelChromaticNumber_bot {X : Type*} [MeasurableSpace X] [Nonempty X] :
    (⊥ : SimpleGraph X).borelChromaticNumber = 1 := by
  rw [borelChromaticNumber_def, ofSimpleGraph_bot,
    Descriptive.RelDigraph.borelChromaticNumber_empty]

/-- Any simple graph containing at least one edge `G.Adj x y` satisfies
`2 ≤ G.borelChromaticNumber`. -/
theorem two_le_borelChromaticNumber_of_adj {X : Type*} [MeasurableSpace X] {G : SimpleGraph X}
    {x y : X} (hadj : G.Adj x y) : 2 ≤ G.borelChromaticNumber := by
  by_contra! hlt
  have hle1 : G.borelChromaticNumber ≤ (1 : ℕ) := by
    rcases Cardinal.lt_aleph0.mp (hlt.trans (by norm_num : (2 : Cardinal.{0}) < ℵ₀)) with
      ⟨k, hk_eq⟩
    rw [hk_eq] at hlt ⊢
    have hk2 : k < 2 := by exact_mod_cast hlt
    have hk1 : k ≤ 1 := by omega
    exact_mod_cast hk1
  obtain ⟨c, hc⟩ := borelChromaticNumber_le_natCast_iff.mp hle1
  exact hc.ne_of_adj hadj (Subsingleton.elim (c x) (c y))

/-- A simple graph `G` satisfies `2 ≤ G.borelChromaticNumber` if and only if `G ≠ ⊥`. -/
theorem two_le_borelChromaticNumber_iff_ne_bot {X : Type*} [MeasurableSpace X]
    {G : SimpleGraph X} :
    2 ≤ G.borelChromaticNumber ↔ G ≠ ⊥ := by
  refine ⟨fun hle hbot ↦ ?_, fun hne ↦ ?_⟩
  · subst hbot
    rcases isEmpty_or_nonempty X with _ | _
    · simp only [borelChromaticNumber_bot_of_isEmpty] at hle
      norm_num at hle
    · simp only [borelChromaticNumber_bot] at hle
      norm_num at hle
  · obtain ⟨_, _, hadj⟩ := ne_bot_iff_exists_adj.mp hne
    exact two_le_borelChromaticNumber_of_adj hadj

/-- The `1`-regular Borel matching graph `Descriptive.matchingGraph` on `ℕ` has Borel chromatic
number `2`. -/
theorem borelChromaticNumber_matchingGraph :
    Descriptive.matchingGraph.borelChromaticNumber = 2 := by
  apply le_antisymm
  · have hbound :=
      Descriptive.isBorelGraph_matchingGraph.borelChromaticNumber_le_succ_of_hasBoundedDegree
        Descriptive.hasBoundedDegree_matchingGraph
    simpa only [Nat.cast_one, one_add_one_eq_two] using hbound
  · exact two_le_borelChromaticNumber_of_adj (x := 0) (y := 1)
      (Descriptive.matchingGraph_adj.mpr ⟨by decide, by decide⟩)

/-- The Kechris–Solecki–Todorcevic graph `TauCeti.gZero` on Cantor space `ℕ → Bool` is a Borel
graph. -/
theorem isBorelGraph_gZero : TauCeti.gZero.IsBorelGraph := by
  rw [isBorelGraph_iff]
  have heq : {p : (ℕ → Bool) × (ℕ → Bool) | TauCeti.gZero.Adj p.1 p.2} =
      {p : (ℕ → Bool) × (ℕ → Bool) | (TauCeti.gSGraph TauCeti.canonicalWords).Adj p.1 p.2} := by
    ext ⟨a, b⟩
    simp
  rw [heq]
  exact TauCeti.measurableSet_gSGraph TauCeti.canonicalWords

/-- The Kechris–Solecki–Todorcevic graph `TauCeti.gZero` on Cantor space `ℕ → Bool` has uncountable
Borel chromatic number: `ℵ₀ < TauCeti.gZero.borelChromaticNumber`. -/
theorem borelChromaticNumber_gZero_gt_aleph0 :
    ℵ₀ < TauCeti.gZero.borelChromaticNumber := by
  have hxor := borelChromaticNumber_le_aleph0_xor_hasContinuousHom_gZero TauCeti.gZero
    isBorelGraph_gZero.measurableSet_adj.analyticSet
  have hnot : ¬ TauCeti.gZero.borelChromaticNumber ≤ ℵ₀ :=
    (xor_iff_not_iff'.mp hxor).mpr (.refl TauCeti.gZero)
  exact lt_of_not_ge hnot

end Witnesses

end SimpleGraph
