module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Topological Realization of Simple Graphs, Thick Embeddings, and Controlled Growth

This module develops the topological and metric-measure foundations for coarse wiring of graphs
and thick topological embeddings:

1. **Topological realization (`SimpleGraph.TopRealization`)**: the 1D CW complex obtained from the
   disjoint union of vertices `V` (discrete) and closed unit edges `Γ.edgeSet × [0, 1]` by
   gluing `(e, 0)` to `edgeFst e` and `(e, 1)` to `edgeSnd e`, together with its quotient topology,
   cell decomposition, universal property (`lift`, `continuous_lift`, `lift_injective`),
   Hausdorffness, compactness for finite vertex sets, and functoriality on graph homomorphisms
   (`mapHom`).
2. **Thick topological embeddings (`SimpleGraph.IsThickEmbedding`)**: topological embeddings of
   `TopRealization Γ` into a pseudo-metric space `Z` separating distinct vertices, vertices from
   non-incident edges, and vertex-disjoint edges by at least `ε`, along with embedding diameter
   (`embeddingDiam`), extended/real 1-neighborhood volumes (`embeddingEVol`, `embeddingVol`),
   ball-cover upper bounds, and Euclidean rescaling bounds.
3. **Controlled measure growth (`MeasureTheory.HasControlledGrowth`)**: metric measure spaces
   whose open `r`-balls have uniform positive lower and finite upper measure bounds for every
   `r > 0`, including homogeneous spaces, products (`X × Y` and `WithLp 2 (X × Y)`), Euclidean
   spaces `EuclideanSpace ℝ (Fin n)`, and the unit interval `[0, 1]`.

## Main declarations

- `SimpleGraph.TopRealization`: 1D CW topological realization of a simple graph `Γ`.
- `SimpleGraph.TopRealization.vertex`, `SimpleGraph.TopRealization.edgeMap`,
  `SimpleGraph.TopRealization.edgeImage`: vertex inclusion, edge characteristic maps, and closed
  edge images.
- `SimpleGraph.TopRealization.lift`, `SimpleGraph.TopRealization.continuous_lift`,
  `SimpleGraph.TopRealization.lift_injective`: universal property and injectivity criterion.
- `SimpleGraph.TopRealization.instCompactSpace`, `SimpleGraph.TopRealization.instT2Space`,
  `SimpleGraph.TopRealization.isEmbedding_of_continuous_injective`: compactness and separation.
- `SimpleGraph.TopRealization.mapHom`: functoriality on graph homomorphisms.
- `SimpleGraph.IsThickEmbedding`, `SimpleGraph.embeddingDiam`, `SimpleGraph.embeddingEVol`,
  `SimpleGraph.embeddingVol`: thick embeddings and their metric/volume invariants.
- `MeasureTheory.HasControlledGrowth`, `MeasureTheory.hasControlledGrowth_euclideanSpace`,
  `MeasureTheory.hasControlledGrowth_Icc_zero_one`: controlled measure growth and examples.
-/

@[expose] public section

open scoped Topology unitInterval ENNReal Pointwise
open Set Filter

universe u v w

namespace SimpleGraph

/-! ### Topological Realization of Simple Graphs -/

section TopRealizationDefs

variable {V : Type u} (Γ : SimpleGraph V)

/-- Canonical ordered pair of distinct endpoints for an edge `e ∈ Γ.edgeSet`. -/
noncomputable def edgeEndpoints (e : Γ.edgeSet) : { p : V × V // s(p.1, p.2) = e.val } :=
  ⟨(e.val.out : V × V), e.val.out_eq⟩

/-- Canonical first endpoint of an edge `e ∈ Γ.edgeSet`. -/
noncomputable def edgeFst (e : Γ.edgeSet) : V :=
  (edgeEndpoints Γ e).val.1

/-- Canonical second endpoint of an edge `e ∈ Γ.edgeSet`. -/
noncomputable def edgeSnd (e : Γ.edgeSet) : V :=
  (edgeEndpoints Γ e).val.2

@[simp]
lemma mk_edgeFst_edgeSnd (e : Γ.edgeSet) : s(edgeFst Γ e, edgeSnd Γ e) = e.val :=
  (edgeEndpoints Γ e).property

lemma edgeFst_adj_edgeSnd (e : Γ.edgeSet) : Γ.Adj (edgeFst Γ e) (edgeSnd Γ e) := by
  have h : s(edgeFst Γ e, edgeSnd Γ e) ∈ Γ.edgeSet := by
    rw [mk_edgeFst_edgeSnd]
    exact e.property
  exact h

lemma edgeFst_ne_edgeSnd (e : Γ.edgeSet) : edgeFst Γ e ≠ edgeSnd Γ e :=
  (edgeFst_adj_edgeSnd Γ e).ne

lemma edgeFst_mem (e : Γ.edgeSet) : edgeFst Γ e ∈ e.val := by
  rw [← mk_edgeFst_edgeSnd]
  exact Sym2.mem_mk_left _ _

lemma edgeSnd_mem (e : Γ.edgeSet) : edgeSnd Γ e ∈ e.val := by
  rw [← mk_edgeFst_edgeSnd]
  exact Sym2.mem_mk_right _ _

/-- Raw disjoint union `V ⊕ (Γ.edgeSet × [0, 1])` prior to gluing edge endpoints to vertices. -/
abbrev TopRealizationPre : Type u :=
  V ⊕ (Γ.edgeSet × Set.Icc (0 : ℝ) 1)

/-- Vertex represented by a point in `TopRealizationPre Γ`, if it is a vertex or edge endpoint. -/
noncomputable def topRealizationVertex? : TopRealizationPre Γ → Option V
  | .inl v => some v
  | .inr (e, t) =>
      if t.val = 0 then some (edgeFst Γ e)
      else if t.val = 1 then some (edgeSnd Γ e)
      else none

/-- Equivalence relation on `V ⊕ (Γ.edgeSet × [0, 1])` gluing `(e, 0)` to `edgeFst Γ e` and
`(e, 1)` to `edgeSnd Γ e`. -/
def topRealizationRel (x y : TopRealizationPre Γ) : Prop :=
  x = y ∨ ∃ v : V, topRealizationVertex? Γ x = some v ∧ topRealizationVertex? Γ y = some v

/-- The setoid defining the 1D CW topological realization of `Γ`. -/
def topRealizationSetoid : Setoid (TopRealizationPre Γ) where
  r := topRealizationRel Γ
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun
        | Or.inl h => Or.inl h.symm
        | Or.inr ⟨v, hx, hy⟩ => Or.inr ⟨v, hy, hx⟩
      trans := fun
        | Or.inl rfl, h2 => h2
        | h1, Or.inl rfl => h1
        | Or.inr ⟨v, hx, hy⟩, Or.inr ⟨w, hy', hz⟩ => by
            have hvw : v = w := Option.some.inj (hy.symm.trans hy')
            exact Or.inr ⟨v, hx, hvw ▸ hz⟩ }

/-- The 1D CW topological realization `|Γ|` of a simple graph `Γ`, constructed as the quotient of
`V ⊕ (Γ.edgeSet × [0, 1])` identifying `(e, 0)` with `edgeFst Γ e` and `(e, 1)` with
`edgeSnd Γ e`. -/
def TopRealization : Type u :=
  Quotient (topRealizationSetoid Γ)

end TopRealizationDefs

namespace TopRealization

variable {V : Type u} {Γ : SimpleGraph V}

/-- Discrete-on-cells topology on `TopRealizationPre Γ = V ⊕ (Γ.edgeSet × [0, 1])`. -/
@[instance_reducible]
def preTopology (Γ : SimpleGraph V) : TopologicalSpace (TopRealizationPre Γ) :=
  let _ : TopologicalSpace V := ⊥
  let _ : TopologicalSpace Γ.edgeSet := ⊥
  instTopologicalSpaceSum

/-- Quotient CW topology on `TopRealization Γ`. -/
instance instTopologicalSpace : TopologicalSpace (TopRealization Γ) :=
  @instTopologicalSpaceQuotient _ (topRealizationSetoid Γ) (preTopology Γ)

/-- Quotient projection `TopRealizationPre Γ → TopRealization Γ`. -/
def mk : TopRealizationPre Γ → TopRealization Γ :=
  Quotient.mk (topRealizationSetoid Γ)

/-- Canonical inclusion of vertices `V → TopRealization Γ`. -/
def vertex (v : V) : TopRealization Γ :=
  mk (.inl v)

/-- Characteristic map `[0, 1] → TopRealization Γ` of an edge `e ∈ Γ.edgeSet`. -/
def edgeMap (e : Γ.edgeSet) (t : Set.Icc (0 : ℝ) 1) : TopRealization Γ :=
  mk (.inr (e, t))

/-- Closed edge image `edgeMap e '' [0, 1]` inside `TopRealization Γ`. -/
def edgeImage (e : Γ.edgeSet) : Set (TopRealization Γ) :=
  Set.range (edgeMap e)

lemma mk_eq_iff {x y : TopRealizationPre Γ} :
    (mk x : TopRealization Γ) = mk y ↔ topRealizationRel Γ x y :=
  Quotient.eq (r := topRealizationSetoid Γ)

@[simp]
lemma edgeMap_zero (e : Γ.edgeSet) :
    edgeMap e 0 = vertex (edgeFst Γ e) := by
  refine mk_eq_iff.mpr (Or.inr ⟨edgeFst Γ e, ?_, rfl⟩)
  simp [topRealizationVertex?]

@[simp]
lemma edgeMap_one (e : Γ.edgeSet) :
    edgeMap e 1 = vertex (edgeSnd Γ e) := by
  refine mk_eq_iff.mpr (Or.inr ⟨edgeSnd Γ e, ?_, rfl⟩)
  simp [topRealizationVertex?]

/-- Vertices inject into `TopRealization Γ`. -/
lemma vertex_injective : Function.Injective (vertex (Γ := Γ)) := by
  intro u v h
  rcases mk_eq_iff.mp h with h | ⟨w, hu, hv⟩
  · exact Sum.inl.inj h
  · simp only [topRealizationVertex?, Option.some.injEq] at hu hv
    exact hu.trans hv.symm

@[simp]
lemma vertex_inj {u v : V} : (vertex u : TopRealization Γ) = vertex v ↔ u = v :=
  vertex_injective.eq_iff

private lemma topRealizationVertex?_inr_eq_none {e : Γ.edgeSet} {t : Set.Icc (0 : ℝ) 1}
    (ht : t.val ∈ Set.Ioo (0 : ℝ) 1) :
    topRealizationVertex? Γ (.inr (e, t)) = none := by
  have h0 : t.val ≠ 0 := ne_of_gt ht.1
  have h1 : t.val ≠ 1 := ne_of_lt ht.2
  simp [topRealizationVertex?, h0, h1]

/-- Each edge characteristic map `edgeMap e : [0, 1] → TopRealization Γ` is injective. -/
lemma edgeMap_injective (e : Γ.edgeSet) : Function.Injective (edgeMap e) := by
  intro t₁ t₂ h
  rcases mk_eq_iff.mp h with h | ⟨v, h1, h2⟩
  · exact congrArg Prod.snd (Sum.inr.inj h)
  · simp only [topRealizationVertex?] at h1 h2
    by_cases ht10 : t₁.val = 0
    · by_cases ht20 : t₂.val = 0
      · exact Subtype.ext (ht10.trans ht20.symm)
      · by_cases ht21 : t₂.val = 1
        · simp only [ht10, ↓reduceIte, Option.some.injEq] at h1
          simp only [ht21, ↓reduceIte, one_ne_zero, Option.some.injEq] at h2
          exact absurd (h1.trans h2.symm) (edgeFst_ne_edgeSnd Γ e)
        · simp [ht20, ht21] at h2
    · by_cases ht11 : t₁.val = 1
      · by_cases ht20 : t₂.val = 0
        · simp only [ht11, ↓reduceIte, one_ne_zero, Option.some.injEq] at h1
          simp only [ht20, ↓reduceIte, Option.some.injEq] at h2
          exact absurd (h2.trans h1.symm) (edgeFst_ne_edgeSnd Γ e)
        · by_cases ht21 : t₂.val = 1
          · exact Subtype.ext (ht11.trans ht21.symm)
          · simp [ht20, ht21] at h2
      · simp [ht10, ht11] at h1

/-- Restriction of `edgeMap e` to the open unit interval `(0, 1)` is injective. -/
lemma edgeMap_injective_on_Ioo (e : Γ.edgeSet) :
    Set.InjOn (edgeMap e) { t : Set.Icc (0 : ℝ) 1 | t.val ∈ Set.Ioo (0 : ℝ) 1 } :=
  (edgeMap_injective e).injOn

/-- Vertices are disjoint from open edges. -/
lemma vertex_ne_edgeMap_of_mem_Ioo (v : V) (e : Γ.edgeSet) {t : Set.Icc (0 : ℝ) 1}
    (ht : t.val ∈ Set.Ioo (0 : ℝ) 1) :
    vertex v ≠ edgeMap e t := by
  intro h
  rcases mk_eq_iff.mp h with h | ⟨w, _, he⟩
  · cases h
  · rw [topRealizationVertex?_inr_eq_none ht] at he
    cases he

/-- Open edges of distinct graph edges are pairwise disjoint. -/
lemma edgeMap_ne_edgeMap_of_ne_of_mem_Ioo {e₁ e₂ : Γ.edgeSet} (hne : e₁ ≠ e₂)
    {t₁ t₂ : Set.Icc (0 : ℝ) 1} (ht₁ : t₁.val ∈ Set.Ioo (0 : ℝ) 1) :
    edgeMap e₁ t₁ ≠ edgeMap e₂ t₂ := by
  intro h
  rcases mk_eq_iff.mp h with h | ⟨w, h1, _⟩
  · exact hne (congrArg Prod.fst (Sum.inr.inj h))
  · rw [topRealizationVertex?_inr_eq_none ht₁] at h1
    cases h1

/-- Every point of `TopRealization Γ` is either a vertex or lies in a unique open edge. -/
lemma eq_vertex_or_edgeMap_Ioo (x : TopRealization Γ) :
    (∃ v : V, x = vertex v) ∨
      ∃ (e : Γ.edgeSet) (t : Set.Icc (0 : ℝ) 1), t.val ∈ Set.Ioo (0 : ℝ) 1 ∧ x = edgeMap e t := by
  induction x using Quotient.ind with
  | _ p =>
    cases p with
    | inl v => exact Or.inl ⟨v, rfl⟩
    | inr et =>
      rcases et with ⟨e, t⟩
      by_cases h0 : t.val = 0
      · left
        refine ⟨edgeFst Γ e, ?_⟩
        have ht : t = ⟨0, by norm_num⟩ := Subtype.ext h0
        rw [ht]
        exact edgeMap_zero e
      · by_cases h1 : t.val = 1
        · left
          refine ⟨edgeSnd Γ e, ?_⟩
          have ht : t = ⟨1, by norm_num⟩ := Subtype.ext h1
          rw [ht]
          exact edgeMap_one e
        · right
          refine ⟨e, t, ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0), lt_of_le_of_ne t.property.2 h1⟩,
            rfl⟩

lemma continuous_mk :
    @Continuous (TopRealizationPre Γ) (TopRealization Γ) (preTopology Γ) _ mk :=
  @continuous_quot_mk _ (preTopology Γ) (topRealizationSetoid Γ)

/-- Every edge characteristic map `edgeMap e : [0, 1] → TopRealization Γ` is continuous. -/
lemma continuous_edgeMap (e : Γ.edgeSet) : Continuous (edgeMap e) := by
  let _ : TopologicalSpace V := ⊥
  let _ : TopologicalSpace Γ.edgeSet := ⊥
  have h1 : @Continuous (Set.Icc (0 : ℝ) 1) (TopRealizationPre Γ) _ (preTopology Γ)
      (fun t ↦ Sum.inr (e, t)) :=
    continuous_inr.comp (continuous_const.prodMk continuous_id)
  exact continuous_mk.comp h1

/-- A subset of `TopRealization Γ` is open iff its preimage under every `edgeMap e` is open in
`[0, 1]`. -/
lemma isOpen_iff {U : Set (TopRealization Γ)} :
    IsOpen U ↔ ∀ e : Γ.edgeSet, IsOpen (edgeMap e ⁻¹' U) := by
  let _ : TopologicalSpace V := ⊥
  let _ : TopologicalSpace Γ.edgeSet := ⊥
  constructor
  · intro hU e
    exact hU.preimage (continuous_edgeMap e)
  · intro hU
    change @IsOpen (TopRealizationPre Γ) (preTopology Γ) (mk ⁻¹' U)
    change IsOpen (Sum.inl ⁻¹' (mk ⁻¹' U)) ∧ IsOpen (Sum.inr ⁻¹' (mk ⁻¹' U))
    refine ⟨trivial, ?_⟩
    rw [isOpen_prod_iff]
    intro e t hp
    refine ⟨{e}, edgeMap e ⁻¹' U, trivial, hU e, rfl, hp, ?_⟩
    rintro ⟨e', t'⟩ ⟨he', ht'⟩
    cases he'
    exact ht'

/-- Universal property of `TopRealization Γ`: a map on vertices and compatible maps on closed
edges descend uniquely to a map `TopRealization Γ → Z`. -/
def lift {Z : Type*} (fV : V → Z) (fE : Γ.edgeSet → Set.Icc (0 : ℝ) 1 → Z)
    (h0 : ∀ e, fE e ⟨0, by norm_num⟩ = fV (edgeFst Γ e))
    (h1 : ∀ e, fE e ⟨1, by norm_num⟩ = fV (edgeSnd Γ e)) :
    TopRealization Γ → Z :=
  Quotient.lift (fun p : TopRealizationPre Γ ↦
    match p with
    | .inl v => fV v
    | .inr (e, t) => fE e t) (by
      intro x y hxy
      rcases hxy with rfl | ⟨v, hx, hy⟩
      · rfl
      · have eval : ∀ p : TopRealizationPre Γ, topRealizationVertex? Γ p = some v →
            (match p with | .inl u => fV u | .inr (e, t) => fE e t) = fV v := by
          intro p hp
          cases p with
          | inl u =>
            simp only [topRealizationVertex?, Option.some.injEq] at hp
            rw [hp]
          | inr et =>
            rcases et with ⟨e, t⟩
            simp only [topRealizationVertex?] at hp
            by_cases ht0 : t.val = 0
            · simp only [ht0, ↓reduceIte, Option.some.injEq] at hp
              have ht : t = ⟨0, by norm_num⟩ := Subtype.ext ht0
              rw [ht]
              exact (h0 e).trans (congrArg fV hp)
            · by_cases ht1 : t.val = 1
              · simp only [ht1, ↓reduceIte, one_ne_zero, Option.some.injEq] at hp
                have ht : t = ⟨1, by norm_num⟩ := Subtype.ext ht1
                rw [ht]
                exact (h1 e).trans (congrArg fV hp)
              · simp [ht0, ht1] at hp
        exact (eval x hx).trans (eval y hy).symm)

@[simp]
lemma lift_vertex {Z : Type*} (fV : V → Z) (fE : Γ.edgeSet → Set.Icc (0 : ℝ) 1 → Z)
    (h0 : ∀ e, fE e ⟨0, by norm_num⟩ = fV (edgeFst Γ e))
    (h1 : ∀ e, fE e ⟨1, by norm_num⟩ = fV (edgeSnd Γ e)) (v : V) :
    lift fV fE h0 h1 (vertex v) = fV v :=
  rfl

@[simp]
lemma lift_edgeMap {Z : Type*} (fV : V → Z) (fE : Γ.edgeSet → Set.Icc (0 : ℝ) 1 → Z)
    (h0 : ∀ e, fE e ⟨0, by norm_num⟩ = fV (edgeFst Γ e))
    (h1 : ∀ e, fE e ⟨1, by norm_num⟩ = fV (edgeSnd Γ e))
    (e : Γ.edgeSet) (t : Set.Icc (0 : ℝ) 1) :
    lift fV fE h0 h1 (edgeMap e t) = fE e t :=
  rfl

/-- A map out of `TopRealization Γ` is continuous iff its composition with every `edgeMap e` is
continuous. -/
lemma continuous_iff {Z : Type*} [TopologicalSpace Z] {f : TopRealization Γ → Z} :
    Continuous f ↔ ∀ e : Γ.edgeSet, Continuous (f ∘ edgeMap e) := by
  constructor
  · intro hf e
    exact hf.comp (continuous_edgeMap e)
  · intro hf
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff]
    intro e
    exact (hf e).isOpen_preimage U hU

/-- Continuity criterion for `TopRealization.lift`: only continuity on each edge is needed. -/
lemma continuous_lift {Z : Type*} [TopologicalSpace Z]
    (fV : V → Z) (fE : Γ.edgeSet → Set.Icc (0 : ℝ) 1 → Z)
    (h0 : ∀ e, fE e ⟨0, by norm_num⟩ = fV (edgeFst Γ e))
    (h1 : ∀ e, fE e ⟨1, by norm_num⟩ = fV (edgeSnd Γ e))
    (hc : ∀ e, Continuous (fE e)) :
    Continuous (lift fV fE h0 h1) :=
  continuous_iff.mpr hc

/-- Injectivity criterion for `TopRealization.lift`. -/
lemma lift_injective {Z : Type*}
    (fV : V → Z) (fE : Γ.edgeSet → Set.Icc (0 : ℝ) 1 → Z)
    (h0 : ∀ e, fE e ⟨0, by norm_num⟩ = fV (edgeFst Γ e))
    (h1 : ∀ e, fE e ⟨1, by norm_num⟩ = fV (edgeSnd Γ e))
    (hV : Function.Injective fV)
    (hE : ∀ e, Function.Injective (fE e))
    (hVE : ∀ v e (t : Set.Icc (0 : ℝ) 1), t.val ∈ Set.Ioo (0 : ℝ) 1 → fV v ≠ fE e t)
    (hEE : ∀ e₁ e₂, e₁ ≠ e₂ → ∀ (t₁ t₂ : Set.Icc (0 : ℝ) 1),
      t₁.val ∈ Set.Ioo (0 : ℝ) 1 → t₂.val ∈ Set.Ioo (0 : ℝ) 1 → fE e₁ t₁ ≠ fE e₂ t₂) :
    Function.Injective (lift fV fE h0 h1) := by
  intro x y hxy
  rcases eq_vertex_or_edgeMap_Ioo x with ⟨u, rfl⟩ | ⟨e₁, t₁, ht₁, rfl⟩ <;>
    rcases eq_vertex_or_edgeMap_Ioo y with ⟨v, rfl⟩ | ⟨e₂, t₂, ht₂, rfl⟩
  · simp only [lift_vertex] at hxy
    rw [hV hxy]
  · simp only [lift_vertex, lift_edgeMap] at hxy
    exact absurd hxy (hVE u e₂ t₂ ht₂)
  · simp only [lift_vertex, lift_edgeMap] at hxy
    exact absurd hxy.symm (hVE v e₁ t₁ ht₁)
  · simp only [lift_edgeMap] at hxy
    by_cases he : e₁ = e₂
    · subst he
      rw [hE e₁ hxy]
    · exact absurd hxy (hEE e₁ e₂ he t₁ t₂ ht₁ ht₂)

/-- The topological realization of a finite graph is compact. -/
instance instCompactSpace [Finite V] : CompactSpace (TopRealization Γ) := by
  have : Finite Γ.edgeSet := Subtype.finite
  rw [← isCompact_univ_iff]
  have huniv : (Set.univ : Set (TopRealization Γ)) =
      (⋃ v : V, {vertex v}) ∪ (⋃ e : Γ.edgeSet, edgeImage e) := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff, true_iff]
    rcases eq_vertex_or_edgeMap_Ioo x with ⟨v, hv⟩ | ⟨e, t, _, ht⟩
    · exact Or.inl ⟨v, hv⟩
    · exact Or.inr ⟨e, ⟨t, ht.symm⟩⟩
  rw [huniv]
  refine (isCompact_iUnion fun _ ↦ isCompact_singleton).union (isCompact_iUnion fun e ↦ ?_)
  exact isCompact_range (continuous_edgeMap e)

/-- Helper continuous separation function `TopRealization Γ → ℝ` peaking at a chosen vertex `v`. -/
private noncomputable def vertexSepFun (v : V) : TopRealization Γ → ℝ := by
  classical
  let fV : V → ℝ := fun w ↦ if w = v then 1 else 0
  let fE : Γ.edgeSet → Set.Icc (0 : ℝ) 1 → ℝ :=
    fun e t ↦ (1 - t.val) * fV (edgeFst Γ e) + t.val * fV (edgeSnd Γ e)
  refine lift fV fE ?_ ?_
  · intro e; simp [fE]
  · intro e; simp [fE]

private lemma continuous_vertexSepFun (v : V) : Continuous (vertexSepFun (Γ := Γ) v) := by
  classical
  rw [continuous_iff]
  intro e
  change Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
    (1 - t.val) * (if edgeFst Γ e = v then (1 : ℝ) else 0) +
      t.val * (if edgeSnd Γ e = v then (1 : ℝ) else 0))
  fun_prop

/-- Helper continuous tent function on a single open edge `e₁` peaking at `t₁ ∈ (0, 1)`. -/
private noncomputable def edgeSepFun (e₁ : Γ.edgeSet) (t₁ : Set.Icc (0 : ℝ) 1)
    (ht₁ : t₁.val ∈ Set.Ioo (0 : ℝ) 1) : TopRealization Γ → ℝ := by
  classical
  let fV : V → ℝ := fun _ ↦ 0
  let fE : Γ.edgeSet → Set.Icc (0 : ℝ) 1 → ℝ := fun e t ↦
    if e = e₁ then min (t.val / t₁.val) ((1 - t.val) / (1 - t₁.val)) else 0
  refine lift fV fE ?_ ?_
  · intro e
    by_cases he : e = e₁
    · subst he
      simp only [fE, fV, ↓reduceIte, zero_div, sub_zero, min_eq_left_iff]
      exact div_nonneg zero_le_one (sub_pos.mpr ht₁.2).le
    · simp [fE, fV, he]
  · intro e
    by_cases he : e = e₁
    · subst he
      simp only [fE, fV, ↓reduceIte, sub_self, zero_div, min_eq_right_iff]
      exact div_nonneg zero_le_one ht₁.1.le
    · simp [fE, fV, he]

private lemma continuous_edgeSepFun (e₁ : Γ.edgeSet) (t₁ : Set.Icc (0 : ℝ) 1)
    (ht₁ : t₁.val ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (edgeSepFun (Γ := Γ) e₁ t₁ ht₁) := by
  classical
  rw [continuous_iff]
  intro e
  change Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
    if e = e₁ then min (t.val / t₁.val) ((1 - t.val) / (1 - t₁.val)) else 0)
  by_cases he : e = e₁
  · simp only [he, ↓reduceIte]
    fun_prop
  · simp only [he, ↓reduceIte]
    exact continuous_const

/-- The topological realization of any simple graph is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (TopRealization Γ) := by
  classical
  refine ⟨fun x y hxy ↦ ?_⟩
  suffices ∃ f : TopRealization Γ → ℝ, Continuous f ∧ f x ≠ f y by
    rcases this with ⟨f, hf, hne⟩
    rcases t2_separation hne with ⟨u, v, hu, hv, hxu, hyv, huv⟩
    exact ⟨f ⁻¹' u, f ⁻¹' v, hu.preimage hf, hv.preimage hf, hxu, hyv, huv.preimage f⟩
  rcases eq_vertex_or_edgeMap_Ioo x with ⟨u, rfl⟩ | ⟨e₁, t₁, ht₁, rfl⟩
  · refine ⟨vertexSepFun u, continuous_vertexSepFun u, ?_⟩
    have hx : vertexSepFun (Γ := Γ) u (vertex u) = 1 := by simp [vertexSepFun]
    rw [hx]
    rcases eq_vertex_or_edgeMap_Ioo y with ⟨v, rfl⟩ | ⟨e, t, ht, rfl⟩
    · have huv : v ≠ u := fun h ↦ hxy (h ▸ rfl)
      simp [vertexSepFun, huv]
    · have hlt : vertexSepFun (Γ := Γ) u (edgeMap e t) < 1 := by
        simp only [vertexSepFun, lift_edgeMap]
        by_cases h1 : edgeFst Γ e = u
        · have h2 : edgeSnd Γ e ≠ u := fun h2 ↦ edgeFst_ne_edgeSnd Γ e (h1.trans h2.symm)
          simp only [h1, h2, ↓reduceIte]
          linarith [ht.1]
        · by_cases h2 : edgeSnd Γ e = u
          · simp only [h1, h2, ↓reduceIte]
            linarith [ht.2]
          · simp only [h1, h2, ↓reduceIte]
            norm_num
      exact ne_of_gt hlt
  · refine ⟨edgeSepFun e₁ t₁ ht₁, continuous_edgeSepFun e₁ t₁ ht₁, ?_⟩
    have hx : edgeSepFun (Γ := Γ) e₁ t₁ ht₁ (edgeMap e₁ t₁) = 1 := by
      have h1 : t₁.val ≠ 0 := ne_of_gt ht₁.1
      have h2 : 1 - t₁.val ≠ 0 := ne_of_gt (sub_pos.mpr ht₁.2)
      simp [edgeSepFun, div_self h1, div_self h2]
    rw [hx]
    rcases eq_vertex_or_edgeMap_Ioo y with ⟨v, rfl⟩ | ⟨e₂, t₂, ht₂, rfl⟩
    · simp [edgeSepFun]
    · by_cases he : e₂ = e₁
      · subst he
        have htne : t₂.val ≠ t₁.val := fun h ↦ hxy (congrArg (edgeMap e₂) (Subtype.ext h.symm))
        have hlt : edgeSepFun (Γ := Γ) e₂ t₁ ht₁ (edgeMap e₂ t₂) < 1 := by
          simp only [edgeSepFun, lift_edgeMap, ↓reduceIte, min_lt_iff]
          rcases lt_or_gt_of_ne htne with hlt | hgt
          · left
            exact (div_lt_one ht₁.1).mpr hlt
          · right
            exact (div_lt_one (sub_pos.mpr ht₁.2)).mpr (by linarith)
        exact ne_of_gt hlt
      · simp [edgeSepFun, he]

/-- Any continuous injection from the realization of a finite graph into a Hausdorff space is a
topological embedding. -/
lemma isEmbedding_of_continuous_injective [Finite V] {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {g : TopRealization Γ → Z} (hc : Continuous g) (hi : Function.Injective g) :
    Topology.IsEmbedding g :=
  (hc.isClosedEmbedding hi).isEmbedding

/-! ### Functoriality on Graph Homomorphisms -/

section Functoriality

variable {W : Type v} {Γ' : SimpleGraph W}

/-- Image of an edge `e ∈ Γ.edgeSet` under a graph homomorphism `φ : Γ.Hom Γ'`. -/
noncomputable def mapEdge (φ : Γ.Hom Γ') (e : Γ.edgeSet) : Γ'.edgeSet :=
  ⟨s(φ (edgeFst Γ e), φ (edgeSnd Γ e)), φ.map_rel (edgeFst_adj_edgeSnd Γ e)⟩

lemma mapEdge_val (φ : Γ.Hom Γ') (e : Γ.edgeSet) :
    (mapEdge φ e).val = e.val.map φ := by
  simp only [mapEdge, ← mk_edgeFst_edgeSnd Γ e]
  rfl

lemma mapEdge_injective {φ : Γ.Hom Γ'} (hφ : Function.Injective φ) :
    Function.Injective (mapEdge φ) := by
  intro e₁ e₂ h
  apply Subtype.ext
  have h1 : e₁.val.map φ = e₂.val.map φ := by
    rw [← mapEdge_val, ← mapEdge_val, h]
  exact Sym2.map.injective hφ h1

/-- Induced continuous map `TopRealization Γ → TopRealization Γ'` of a graph homomorphism
`φ : Γ.Hom Γ'`. -/
noncomputable def mapHom (φ : Γ.Hom Γ') : TopRealization Γ → TopRealization Γ' := by
  classical
  let fV : V → TopRealization Γ' := fun v ↦ vertex (φ v)
  let fE : Γ.edgeSet → Set.Icc (0 : ℝ) 1 → TopRealization Γ' := fun e t ↦
    if edgeFst Γ' (mapEdge φ e) = φ (edgeFst Γ e) then edgeMap (mapEdge φ e) t
    else edgeMap (mapEdge φ e) (unitInterval.symm t)
  refine lift fV fE ?_ ?_
  · intro e
    by_cases h : edgeFst Γ' (mapEdge φ e) = φ (edgeFst Γ e)
    · simp only [fE, fV, h, ↓reduceIte, Set.Icc.mk_zero, edgeMap_zero]
    · have heq : s(edgeFst Γ' (mapEdge φ e), edgeSnd Γ' (mapEdge φ e)) =
          s(φ (edgeFst Γ e), φ (edgeSnd Γ e)) := mk_edgeFst_edgeSnd Γ' (mapEdge φ e)
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 h
      · simp only [fE, fV, h, ↓reduceIte]
        have hsymm : unitInterval.symm ⟨0, by norm_num⟩ = 1 := by
          ext; simp [unitInterval.symm]
        rw [hsymm, edgeMap_one, h2]
  · intro e
    by_cases h : edgeFst Γ' (mapEdge φ e) = φ (edgeFst Γ e)
    · have heq : s(edgeFst Γ' (mapEdge φ e), edgeSnd Γ' (mapEdge φ e)) =
          s(φ (edgeFst Γ e), φ (edgeSnd Γ e)) := mk_edgeFst_edgeSnd Γ' (mapEdge φ e)
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · simp only [fE, fV, h, ↓reduceIte, Set.Icc.mk_one, edgeMap_one, h2]
      · have hne : φ (edgeFst Γ e) ≠ φ (edgeSnd Γ e) :=
          (φ.map_rel (edgeFst_adj_edgeSnd Γ e)).ne
        exact absurd (h.symm.trans h1) hne
    · simp only [fE, fV, h, ↓reduceIte]
      have hsymm : unitInterval.symm ⟨1, by norm_num⟩ = 0 := by
        ext; simp [unitInterval.symm]
      have heq : s(edgeFst Γ' (mapEdge φ e), edgeSnd Γ' (mapEdge φ e)) =
          s(φ (edgeFst Γ e), φ (edgeSnd Γ e)) := mk_edgeFst_edgeSnd Γ' (mapEdge φ e)
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 h
      · rw [hsymm, edgeMap_zero, h1]

@[simp]
lemma mapHom_vertex (φ : Γ.Hom Γ') (v : V) :
    mapHom φ (vertex v) = vertex (φ v) :=
  rfl

/-- `mapHom φ` sends each closed edge `edgeMap e t` onto the edge `mapEdge φ e` (up to orientation
reversal `unitInterval.symm`). -/
lemma mapHom_edgeMap_eq (φ : Γ.Hom Γ') (e : Γ.edgeSet) (t : Set.Icc (0 : ℝ) 1) :
    ∃ t' : Set.Icc (0 : ℝ) 1, mapHom φ (edgeMap e t) = edgeMap (mapEdge φ e) t' := by
  classical
  by_cases h : edgeFst Γ' (mapEdge φ e) = φ (edgeFst Γ e)
  · exact ⟨t, by simp [mapHom, h]⟩
  · exact ⟨unitInterval.symm t, by simp [mapHom, h]⟩

private lemma mapHom_edgeMap_Ioo_mem (φ : Γ.Hom Γ') (e : Γ.edgeSet) {t : Set.Icc (0 : ℝ) 1}
    (ht : t.val ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t' : Set.Icc (0 : ℝ) 1,
      t'.val ∈ Set.Ioo (0 : ℝ) 1 ∧ mapHom φ (edgeMap e t) = edgeMap (mapEdge φ e) t' := by
  classical
  by_cases h : edgeFst Γ' (mapEdge φ e) = φ (edgeFst Γ e)
  · exact ⟨t, ht, by simp [mapHom, h]⟩
  · refine ⟨unitInterval.symm t, ?_, by simp [mapHom, h]⟩
    rw [unitInterval.coe_symm_eq]
    exact ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩

lemma continuous_mapHom (φ : Γ.Hom Γ') : Continuous (mapHom φ) := by
  classical
  rw [continuous_iff]
  intro e
  change Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
    if edgeFst Γ' (mapEdge φ e) = φ (edgeFst Γ e) then edgeMap (mapEdge φ e) t
    else edgeMap (mapEdge φ e) (unitInterval.symm t))
  by_cases h : edgeFst Γ' (mapEdge φ e) = φ (edgeFst Γ e)
  · simp only [h, ↓reduceIte]
    exact continuous_edgeMap (mapEdge φ e)
  · simp only [h, ↓reduceIte]
    exact (continuous_edgeMap (mapEdge φ e)).comp unitInterval.continuous_symm

lemma mapHom_injective {φ : Γ.Hom Γ'} (hφ : Function.Injective φ) :
    Function.Injective (mapHom φ) := by
  classical
  intro x y hxy
  rcases eq_vertex_or_edgeMap_Ioo x with ⟨u, rfl⟩ | ⟨e₁, t₁, ht₁, rfl⟩ <;>
    rcases eq_vertex_or_edgeMap_Ioo y with ⟨v, rfl⟩ | ⟨e₂, t₂, ht₂, rfl⟩
  · simp only [mapHom_vertex] at hxy
    rw [hφ (vertex_injective hxy)]
  · rcases mapHom_edgeMap_Ioo_mem φ e₂ ht₂ with ⟨t₂', ht₂', he₂⟩
    rw [mapHom_vertex, he₂] at hxy
    exact absurd hxy (vertex_ne_edgeMap_of_mem_Ioo (φ u) (mapEdge φ e₂) ht₂')
  · rcases mapHom_edgeMap_Ioo_mem φ e₁ ht₁ with ⟨t₁', ht₁', he₁⟩
    rw [mapHom_vertex, he₁] at hxy
    exact absurd hxy.symm (vertex_ne_edgeMap_of_mem_Ioo (φ v) (mapEdge φ e₁) ht₁')
  · rcases mapHom_edgeMap_Ioo_mem φ e₁ ht₁ with ⟨t₁', ht₁', he₁⟩
    rcases mapHom_edgeMap_Ioo_mem φ e₂ ht₂ with ⟨t₂', ht₂', he₂⟩
    by_cases he : e₁ = e₂
    · subst he
      by_cases hdir : edgeFst Γ' (mapEdge φ e₁) = φ (edgeFst Γ e₁)
      · simp only [mapHom, lift_edgeMap, hdir, ↓reduceIte] at hxy
        rw [edgeMap_injective (mapEdge φ e₁) hxy]
      · simp only [mapHom, lift_edgeMap, hdir, ↓reduceIte] at hxy
        rw [unitInterval.symm_bijective.injective (edgeMap_injective (mapEdge φ e₁) hxy)]
    · rw [he₁, he₂] at hxy
      have hme : mapEdge φ e₁ ≠ mapEdge φ e₂ := fun h ↦ he (mapEdge_injective hφ h)
      exact absurd hxy (edgeMap_ne_edgeMap_of_ne_of_mem_Ioo hme ht₁')

/-- An injective graph homomorphism `φ : Γ.Hom Γ'` induces a topological embedding
`TopRealization Γ → TopRealization Γ'` (without requiring `V` to be finite). -/
lemma isEmbedding_mapHom {φ : Γ.Hom Γ'} (hφ : Function.Injective φ) :
    Topology.IsEmbedding (mapHom φ) := by
  classical
  have hcont : Continuous (mapHom φ) := continuous_mapHom φ
  have hinj : Function.Injective (mapHom φ) := mapHom_injective hφ
  refine ⟨⟨?_⟩, hinj⟩
  ext U
  constructor
  · intro hU
    let inV : W → Prop := fun w ↦ ∃ v : V, φ v = w ∧ vertex v ∈ U
    let Wset : Set (TopRealization Γ') := { y |
      (∃ v : V, y = vertex (φ v) ∧ vertex v ∈ U) ∨
      (∃ (e : Γ.edgeSet) (t : Set.Icc (0 : ℝ) 1),
        t.val ∈ Set.Ioo (0 : ℝ) 1 ∧ y = mapHom φ (edgeMap e t) ∧ edgeMap e t ∈ U) ∨
      (∃ (e' : Γ'.edgeSet) (t : Set.Icc (0 : ℝ) 1),
        (∀ e : Γ.edgeSet, mapEdge φ e ≠ e') ∧ t.val ∈ Set.Ioo (0 : ℝ) 1 ∧ y = edgeMap e' t ∧
        ((inV (edgeFst Γ' e') ∧ inV (edgeSnd Γ' e')) ∨
          (inV (edgeFst Γ' e') ∧ t.val < 1 / 2) ∨
          (inV (edgeSnd Γ' e') ∧ 1 / 2 < t.val))) }
    have hpre : mapHom φ ⁻¹' Wset = U := by
      ext x
      simp only [Set.mem_preimage, Wset, Set.mem_ofPred_eq]
      constructor
      · intro hx
        rcases hx with ⟨v, hv, hvU⟩ | ⟨e, t, _, he, heU⟩ | ⟨e', t, hne, ht, he', _⟩
        · exact (hinj (hv.trans (mapHom_vertex φ v).symm)) ▸ hvU
        · exact (hinj he) ▸ heU
        · rcases eq_vertex_or_edgeMap_Ioo x with ⟨v, rfl⟩ | ⟨e, s, hs, rfl⟩
          · rw [mapHom_vertex] at he'
            exact absurd he' (vertex_ne_edgeMap_of_mem_Ioo (φ v) e' ht)
          · rcases mapHom_edgeMap_Ioo_mem φ e hs with ⟨s', hs', hs'eq⟩
            rw [hs'eq] at he'
            exact absurd he' (edgeMap_ne_edgeMap_of_ne_of_mem_Ioo (hne e) hs')
      · intro hxU
        rcases eq_vertex_or_edgeMap_Ioo x with ⟨v, rfl⟩ | ⟨e, t, ht, rfl⟩
        · exact Or.inl ⟨v, mapHom_vertex φ v, hxU⟩
        · exact Or.inr (Or.inl ⟨e, t, ht, rfl, hxU⟩)
    refine ⟨Wset, ?_, hpre⟩
    rw [isOpen_iff]
    intro e'
    by_cases hmem : ∃ e : Γ.edgeSet, mapEdge φ e = e'
    · rcases hmem with ⟨e, rfl⟩
      have hUe : IsOpen (edgeMap e ⁻¹' U) := (isOpen_iff.mp hU) e
      by_cases hdir : edgeFst Γ' (mapEdge φ e) = φ (edgeFst Γ e)
      · have hEq : edgeMap (mapEdge φ e) ⁻¹' Wset = edgeMap e ⁻¹' U := by
          ext t
          have hm : mapHom φ (edgeMap e t) = edgeMap (mapEdge φ e) t := by simp [mapHom, hdir]
          rw [← hpre]
          simp only [Set.mem_preimage, hm]
        rw [hEq]
        exact hUe
      · have hEq : edgeMap (mapEdge φ e) ⁻¹' Wset =
            unitInterval.symm ⁻¹' (edgeMap e ⁻¹' U) := by
          ext t
          have hm : mapHom φ (edgeMap e (unitInterval.symm t)) = edgeMap (mapEdge φ e) t := by
            simp [mapHom, hdir]
          rw [← hpre]
          simp only [Set.mem_preimage, hm]
        rw [hEq]
        exact hUe.preimage unitInterval.continuous_symm
    · push Not at hmem
      have hEq : edgeMap e' ⁻¹' Wset =
          { _t : Set.Icc (0 : ℝ) 1 | inV (edgeFst Γ' e') ∧ inV (edgeSnd Γ' e') } ∪
          (({ _t : Set.Icc (0 : ℝ) 1 | inV (edgeFst Γ' e') } ∩
              { t : Set.Icc (0 : ℝ) 1 | t.val < 1 / 2 }) ∪
            ({ _t : Set.Icc (0 : ℝ) 1 | inV (edgeSnd Γ' e') } ∩
              { t : Set.Icc (0 : ℝ) 1 | 1 / 2 < t.val })) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Wset, Set.mem_ofPred_eq]
        by_cases ht0 : t.val = 0
        · have ht : t = 0 := Subtype.ext ht0
          subst ht
          rw [edgeMap_zero]
          constructor
          · rintro (⟨v, hv, hvU⟩ | ⟨e, s, hs, he, _⟩ | ⟨e'', s, _, hs, he'', _⟩)
            · have hfv : φ v = edgeFst Γ' e' := (vertex_injective hv).symm
              exact Or.inr (Or.inl ⟨⟨v, hfv, hvU⟩, by norm_num⟩)
            · rcases mapHom_edgeMap_Ioo_mem φ e hs with ⟨s', hs', hs'eq⟩
              rw [hs'eq] at he
              exact absurd he (vertex_ne_edgeMap_of_mem_Ioo _ _ hs')
            · exact absurd he'' (vertex_ne_edgeMap_of_mem_Ioo _ _ hs)
          · rintro (⟨⟨v, hfv, hvU⟩, _⟩ | ⟨⟨v, hfv, hvU⟩, _⟩ | ⟨_, hgt⟩)
            · exact Or.inl ⟨v, by rw [hfv], hvU⟩
            · exact Or.inl ⟨v, by rw [hfv], hvU⟩
            · norm_num at hgt
        · by_cases ht1 : t.val = 1
          · have ht : t = 1 := Subtype.ext ht1
            subst ht
            rw [edgeMap_one]
            constructor
            · rintro (⟨v, hv, hvU⟩ | ⟨e, s, hs, he, _⟩ | ⟨e'', s, _, hs, he'', _⟩)
              · have hfv : φ v = edgeSnd Γ' e' := (vertex_injective hv).symm
                exact Or.inr (Or.inr ⟨⟨v, hfv, hvU⟩, by norm_num⟩)
              · rcases mapHom_edgeMap_Ioo_mem φ e hs with ⟨s', hs', hs'eq⟩
                rw [hs'eq] at he
                exact absurd he (vertex_ne_edgeMap_of_mem_Ioo _ _ hs')
              · exact absurd he'' (vertex_ne_edgeMap_of_mem_Ioo _ _ hs)
            · rintro (⟨_, ⟨v, hfv, hvU⟩⟩ | ⟨_, hlt⟩ | ⟨⟨v, hfv, hvU⟩, _⟩)
              · exact Or.inl ⟨v, by rw [hfv], hvU⟩
              · norm_num at hlt
              · exact Or.inl ⟨v, by rw [hfv], hvU⟩
          · have htIoo : t.val ∈ Set.Ioo (0 : ℝ) 1 :=
              ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩
            constructor
            · rintro (⟨v, hv, _⟩ | ⟨e, s, _, he, _⟩ | ⟨e'', s, _, hs, he'', hcond⟩)
              · exact absurd hv.symm (vertex_ne_edgeMap_of_mem_Ioo (φ v) e' htIoo)
              · rcases mapHom_edgeMap_eq φ e s with ⟨s', hs'⟩
                rw [hs'] at he
                exact absurd he (edgeMap_ne_edgeMap_of_ne_of_mem_Ioo (hmem e).symm htIoo)
              · have heq : e'' = e' := by
                  by_contra hne
                  exact edgeMap_ne_edgeMap_of_ne_of_mem_Ioo (Ne.symm hne) htIoo he''
                subst heq
                have hts : s = t := (edgeMap_injective e'' he'').symm
                exact hts ▸ hcond
            · intro hcond
              exact Or.inr (Or.inr ⟨e', t, hmem, htIoo, rfl, hcond⟩)
      rw [hEq]
      refine IsOpen.union isOpen_const (IsOpen.union ?_ ?_)
      · exact isOpen_const.inter (isOpen_lt continuous_subtypeVal continuous_const)
      · exact isOpen_const.inter (isOpen_lt continuous_const continuous_subtypeVal)
  · rintro ⟨Wset, hW, rfl⟩
    exact hW.preimage hcont

end Functoriality

end TopRealization

/-! ### Thick Topological Embeddings, Diameter, and Volume -/

section ThickEmbedding

variable {V : Type u} {Γ : SimpleGraph V}

/-- A map `g : TopRealization Γ → Z` into a pseudo-metric space is an `ε`-thick topological
embedding if it is a topological embedding separating distinct vertices, vertices from
non-incident edges, and vertex-disjoint edges by at least `ε`. -/
def IsThickEmbedding {Z : Type*} [PseudoMetricSpace Z] (Γ : SimpleGraph V) (ε : ℝ)
    (g : TopRealization Γ → Z) : Prop :=
  Topology.IsEmbedding g ∧
  (∀ u v : V, u ≠ v → ε ≤ dist (g (TopRealization.vertex u)) (g (TopRealization.vertex v))) ∧
  (∀ (e : Γ.edgeSet) (t : Set.Icc (0 : ℝ) 1) (v : V), v ∉ e.val →
    ε ≤ dist (g (TopRealization.edgeMap e t)) (g (TopRealization.vertex v))) ∧
  (∀ (e₁ e₂ : Γ.edgeSet) (t₁ t₂ : Set.Icc (0 : ℝ) 1),
    (∀ v : V, ¬(v ∈ e₁.val ∧ v ∈ e₂.val)) →
    ε ≤ dist (g (TopRealization.edgeMap e₁ t₁)) (g (TopRealization.edgeMap e₂ t₂)))

lemma isThickEmbedding_def {Z : Type*} [PseudoMetricSpace Z] (Γ : SimpleGraph V) (ε : ℝ)
    (g : TopRealization Γ → Z) :
    IsThickEmbedding Γ ε g =
      (Topology.IsEmbedding g ∧
      (∀ u v : V, u ≠ v →
        ε ≤ dist (g (TopRealization.vertex u)) (g (TopRealization.vertex v))) ∧
      (∀ (e : Γ.edgeSet) (t : Set.Icc (0 : ℝ) 1) (v : V), v ∉ e.val →
        ε ≤ dist (g (TopRealization.edgeMap e t)) (g (TopRealization.vertex v))) ∧
      (∀ (e₁ e₂ : Γ.edgeSet) (t₁ t₂ : Set.Icc (0 : ℝ) 1),
        (∀ v : V, ¬(v ∈ e₁.val ∧ v ∈ e₂.val)) →
        ε ≤ dist (g (TopRealization.edgeMap e₁ t₁)) (g (TopRealization.edgeMap e₂ t₂)))) :=
  rfl

lemma isThickEmbedding_iff {Z : Type*} [PseudoMetricSpace Z] {ε : ℝ}
    {g : TopRealization Γ → Z} :
    IsThickEmbedding Γ ε g ↔
      Topology.IsEmbedding g ∧
      (∀ u v : V, u ≠ v →
        ε ≤ dist (g (TopRealization.vertex u)) (g (TopRealization.vertex v))) ∧
      (∀ (e : Γ.edgeSet) (t : Set.Icc (0 : ℝ) 1) (v : V), v ∉ e.val →
        ε ≤ dist (g (TopRealization.edgeMap e t)) (g (TopRealization.vertex v))) ∧
      (∀ (e₁ e₂ : Γ.edgeSet) (t₁ t₂ : Set.Icc (0 : ℝ) 1),
        (∀ v : V, ¬(v ∈ e₁.val ∧ v ∈ e₂.val)) →
        ε ≤ dist (g (TopRealization.edgeMap e₁ t₁)) (g (TopRealization.edgeMap e₂ t₂))) :=
  Iff.rfl

/-- Thickness is monotone downward in `ε`. -/
lemma IsThickEmbedding.mono {Z : Type*} [PseudoMetricSpace Z] {ε₁ ε₂ : ℝ}
    {g : TopRealization Γ → Z} (hg : IsThickEmbedding Γ ε₂ g) (hε : ε₁ ≤ ε₂) :
    IsThickEmbedding Γ ε₁ g :=
  ⟨hg.1,
    fun u v huv ↦ hε.trans (hg.2.1 u v huv),
    fun e t v hv ↦ hε.trans (hg.2.2.1 e t v hv),
    fun e₁ e₂ t₁ t₂ hdisj ↦ hε.trans (hg.2.2.2 e₁ e₂ t₁ t₂ hdisj)⟩

/-- Rescaling an `ε`-thick embedding into a normed space by `c > 0` yields a `(c * ε)`-thick
embedding. -/
lemma IsThickEmbedding.smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ε c : ℝ} (hc : 0 < c) {g : TopRealization Γ → E} (hg : IsThickEmbedding Γ ε g) :
    IsThickEmbedding Γ (c * ε) (fun x ↦ c • g x) := by
  have hsmul : Topology.IsEmbedding (fun y : E ↦ c • y) :=
    (Homeomorph.smulOfNeZero c (ne_of_gt hc)).isEmbedding
  refine ⟨hsmul.comp hg.1, ?_, ?_, ?_⟩
  · intro u v huv
    rw [dist_smul₀, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left (hg.2.1 u v huv) hc.le
  · intro e t v hv
    rw [dist_smul₀, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left (hg.2.2.1 e t v hv) hc.le
  · intro e₁ e₂ t₁ t₂ hdisj
    rw [dist_smul₀, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left (hg.2.2.2 e₁ e₂ t₁ t₂ hdisj) hc.le

/-- Post-composing an `ε`-thick embedding with a topological embedding `f : Z → W` that expands
distances by at least `c ≥ 0` produces a `(c * ε)`-thick embedding. -/
lemma IsThickEmbedding.comp_of_le_dist {Z W : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace W]
    {ε c : ℝ} (hc : 0 ≤ c) {g : TopRealization Γ → Z} {f : Z → W}
    (hg : IsThickEmbedding Γ ε g) (hf : Topology.IsEmbedding f)
    (hdist : ∀ z₁ z₂ : Z, c * dist z₁ z₂ ≤ dist (f z₁) (f z₂)) :
    IsThickEmbedding Γ (c * ε) (f ∘ g) :=
  ⟨hf.comp hg.1,
    fun u v huv ↦ (mul_le_mul_of_nonneg_left (hg.2.1 u v huv) hc).trans (hdist _ _),
    fun e t v hv ↦ (mul_le_mul_of_nonneg_left (hg.2.2.1 e t v hv) hc).trans (hdist _ _),
    fun e₁ e₂ t₁ t₂ hdisj ↦
      (mul_le_mul_of_nonneg_left (hg.2.2.2 e₁ e₂ t₁ t₂ hdisj) hc).trans (hdist _ _)⟩

/-- Restricting an `ε`-thick embedding of `Γ'` along an injective graph homomorphism `φ : Γ.Hom Γ'`
yields an `ε`-thick embedding of `Γ`. -/
lemma IsThickEmbedding.comp_mapHom {W : Type v} {Γ' : SimpleGraph W} {Z : Type*}
    [PseudoMetricSpace Z] {ε : ℝ} {g : TopRealization Γ' → Z}
    (hg : IsThickEmbedding Γ' ε g) {φ : Γ.Hom Γ'} (hφ : Function.Injective φ) :
    IsThickEmbedding Γ ε (g ∘ TopRealization.mapHom φ) := by
  refine ⟨hg.1.comp (TopRealization.isEmbedding_mapHom hφ), ?_, ?_, ?_⟩
  · intro u v huv
    simp only [Function.comp_apply, TopRealization.mapHom_vertex]
    exact hg.2.1 (φ u) (φ v) (fun h ↦ huv (hφ h))
  · intro e t v hv
    rcases TopRealization.mapHom_edgeMap_eq φ e t with ⟨t', ht'⟩
    simp only [Function.comp_apply, TopRealization.mapHom_vertex, ht']
    have hv' : φ v ∉ (TopRealization.mapEdge φ e).val := by
      rw [TopRealization.mapEdge_val, Sym2.mem_map]
      rintro ⟨u, hu, huv⟩
      exact hv (hφ huv ▸ hu)
    exact hg.2.2.1 (TopRealization.mapEdge φ e) t' (φ v) hv'
  · intro e₁ e₂ t₁ t₂ hdisj
    rcases TopRealization.mapHom_edgeMap_eq φ e₁ t₁ with ⟨t₁', ht₁'⟩
    rcases TopRealization.mapHom_edgeMap_eq φ e₂ t₂ with ⟨t₂', ht₂'⟩
    simp only [Function.comp_apply, ht₁', ht₂']
    refine hg.2.2.2 (TopRealization.mapEdge φ e₁) (TopRealization.mapEdge φ e₂) t₁' t₂' ?_
    rintro w ⟨hw₁, hw₂⟩
    rw [TopRealization.mapEdge_val, Sym2.mem_map] at hw₁ hw₂
    rcases hw₁ with ⟨u₁, hu₁, rfl⟩
    rcases hw₂ with ⟨u₂, hu₂, h12⟩
    exact hdisj u₁ ⟨hu₁, hφ h12 ▸ hu₂⟩

/-- Metric diameter of the image of `g : TopRealization Γ → Z`. -/
noncomputable def embeddingDiam {Z : Type*} [PseudoMetricSpace Z]
    (g : TopRealization Γ → Z) : ℝ :=
  Metric.diam (Set.range g)

lemma embeddingDiam_nonneg {Z : Type*} [PseudoMetricSpace Z] (g : TopRealization Γ → Z) :
    0 ≤ embeddingDiam g :=
  Metric.diam_nonneg

lemma embeddingDiam_le_of_forall_dist_le {Z : Type*} [PseudoMetricSpace Z]
    {g : TopRealization Γ → Z} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : TopRealization Γ, dist (g x) (g y) ≤ C) :
    embeddingDiam g ≤ C := by
  refine Metric.diam_le_of_forall_dist_le hC ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact h x y

/-- An `ε`-thick embedding of a finite graph with at least two vertices has diameter at least
`ε`. -/
lemma embeddingDiam_ge_of_isThickEmbedding [Finite V] [Nontrivial V] {Z : Type*}
    [PseudoMetricSpace Z] {ε : ℝ} {g : TopRealization Γ → Z}
    (hg : IsThickEmbedding Γ ε g) :
    ε ≤ embeddingDiam g := by
  rcases exists_pair_ne V with ⟨u, v, huv⟩
  have hbd : Bornology.IsBounded (Set.range g) :=
    (isCompact_range hg.1.continuous).isBounded
  exact (hg.2.1 u v huv).trans
    (Metric.dist_le_diam_of_mem hbd ⟨TopRealization.vertex u, rfl⟩ ⟨TopRealization.vertex v, rfl⟩)

/-- Extended (`ℝ≥0∞`-valued) volume of the open `1`-neighborhood of `Set.range g`. -/
noncomputable def embeddingEVol {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : MeasureTheory.Measure Z) (g : TopRealization Γ → Z) : ℝ≥0∞ :=
  μ (Metric.thickening 1 (Set.range g))

/-- Real-valued volume `(embeddingEVol μ g).toReal` of the open `1`-neighborhood of
`Set.range g`. -/
noncomputable def embeddingVol {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : MeasureTheory.Measure Z) (g : TopRealization Γ → Z) : ℝ :=
  (embeddingEVol μ g).toReal

lemma embeddingVol_nonneg {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : MeasureTheory.Measure Z) (g : TopRealization Γ → Z) :
    0 ≤ embeddingVol μ g :=
  ENNReal.toReal_nonneg

/-- Extended volume is monotone with respect to `Set.range g₁ ⊆ Set.range g₂`. -/
lemma embeddingEVol_mono_range {W : Type v} {Γ' : SimpleGraph W} {Z : Type*}
    [PseudoMetricSpace Z] [MeasurableSpace Z] (μ : MeasureTheory.Measure Z)
    {g₁ : TopRealization Γ → Z} {g₂ : TopRealization Γ' → Z}
    (hsub : Set.range g₁ ⊆ Set.range g₂) :
    embeddingEVol μ g₁ ≤ embeddingEVol μ g₂ :=
  MeasureTheory.measure_mono (Metric.thickening_subset_of_subset 1 hsub)

/-- Ball-cover upper bound: if `Set.range g` is covered by `r`-balls around a finite set `S` whose
`(r + 1)`-balls have measure at most `M`, then `embeddingEVol μ g ≤ S.card * M`. -/
lemma embeddingEVol_le_of_ball_cover {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : MeasureTheory.Measure Z) (g : TopRealization Γ → Z)
    (S : Finset Z) {r : ℝ} {M : ℝ≥0∞}
    (hcover : Set.range g ⊆ ⋃ z ∈ S, Metric.ball z r)
    (hM : ∀ z ∈ S, μ (Metric.ball z (r + 1)) ≤ M) :
    embeddingEVol μ g ≤ (S.card : ℝ≥0∞) * M := by
  have hsub : Metric.thickening 1 (Set.range g) ⊆ ⋃ z ∈ S, Metric.ball z (r + 1) := by
    intro y hy
    rw [Metric.mem_thickening_iff] at hy
    rcases hy with ⟨a, ha, hya⟩
    have ha' := hcover ha
    simp only [Set.mem_iUnion, Metric.mem_ball] at ha' ⊢
    rcases ha' with ⟨z, hz, haz⟩
    exact ⟨z, hz, (dist_triangle y a z).trans_lt (by linarith)⟩
  calc
    embeddingEVol μ g
        ≤ μ (⋃ z ∈ S, Metric.ball z (r + 1)) := MeasureTheory.measure_mono hsub
    _ ≤ ∑ z ∈ S, μ (Metric.ball z (r + 1)) := MeasureTheory.measure_biUnion_finset_le S _
    _ ≤ ∑ _z ∈ S, M := Finset.sum_le_sum hM
    _ = (S.card : ℝ≥0∞) * M := by simp

/-- Rescaling a map into `EuclideanSpace ℝ (Fin k)` by `c ≥ 1` increases its extended
`1`-neighborhood volume by at most `c ^ k`. -/
lemma embeddingEVol_smul_euclideanSpace_le {k : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (g : TopRealization Γ → EuclideanSpace ℝ (Fin k)) :
    embeddingEVol MeasureTheory.volume (fun x ↦ c • g x) ≤
      ENNReal.ofReal (c ^ k) * embeddingEVol MeasureTheory.volume g := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hsub : Metric.thickening 1 (Set.range (fun x ↦ c • g x)) ⊆
      c • Metric.thickening 1 (Set.range g) := by
    intro y hy
    rw [Metric.mem_thickening_iff] at hy
    rcases hy with ⟨_, ⟨x, rfl⟩, hdist⟩
    refine ⟨c⁻¹ • y, ?_, ?_⟩
    · rw [Metric.mem_thickening_iff]
      refine ⟨g x, ⟨x, rfl⟩, ?_⟩
      have hd : dist (c⁻¹ • y) (g x) = c⁻¹ * dist y (c • g x) := by
        calc
          dist (c⁻¹ • y) (g x) = dist (c⁻¹ • y) (c⁻¹ • (c • g x)) := by
            rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hc0), one_smul]
          _ = ‖c⁻¹‖ * dist y (c • g x) := dist_smul₀ c⁻¹ y (c • g x)
          _ = c⁻¹ * dist y (c • g x) := by rw [Real.norm_of_nonneg (inv_nonneg.mpr hc0.le)]
      rw [hd]
      have hinv : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
      nlinarith [dist_nonneg (x := y) (y := c • g x)]
    · dsimp only
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc0), one_smul]
  calc
    embeddingEVol MeasureTheory.volume (fun x ↦ c • g x)
        ≤ MeasureTheory.volume (c • Metric.thickening 1 (Set.range g)) :=
          MeasureTheory.measure_mono hsub
    _ = ENNReal.ofReal (c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) *
          embeddingEVol MeasureTheory.volume g :=
          MeasureTheory.Measure.addHaar_smul_of_nonneg MeasureTheory.volume hc0.le _
    _ = ENNReal.ofReal (c ^ k) * embeddingEVol MeasureTheory.volume g := by
          rw [finrank_euclideanSpace_fin]

end ThickEmbedding

end SimpleGraph

/-! ### Controlled Measure Growth -/

namespace MeasureTheory

section ControlledGrowth

/-- A pseudo-metric measure space `(X, μ)` has *controlled growth* if for every `r > 0`, the open
balls `Metric.ball x r` (`x : X`) have a uniform strictly positive lower measure bound and a
uniform finite upper measure bound. -/
def HasControlledGrowth {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) : Prop :=
  ∀ r : ℝ, 0 < r →
    (∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : X, c ≤ μ (Metric.ball x r)) ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : X, μ (Metric.ball x r) ≤ C)

lemma hasControlledGrowth_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) :
    HasControlledGrowth μ =
      (∀ r : ℝ, 0 < r →
        (∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : X, c ≤ μ (Metric.ball x r)) ∧
        (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : X, μ (Metric.ball x r) ≤ C)) :=
  rfl

lemma hasControlledGrowth_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} :
    HasControlledGrowth μ ↔
      ∀ r : ℝ, 0 < r →
        (∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : X, c ≤ μ (Metric.ball x r)) ∧
        (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : X, μ (Metric.ball x r) ≤ C) :=
  Iff.rfl

/-- Real-valued positive lower bound on open `r`-ball measures under `HasControlledGrowth`. -/
lemma HasControlledGrowth.exists_pos_lower_ball_bound {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : HasControlledGrowth μ) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : X, ENNReal.ofReal c ≤ μ (Metric.ball x r) := by
  rcases (hμ r hr).1 with ⟨c, hc0, hc⟩
  let c' : ℝ≥0∞ := min c 1
  have hc'_pos : 0 < c' := lt_min hc0 zero_lt_one
  have hc'_top : c' ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_right c 1) ENNReal.one_lt_top)
  refine ⟨c'.toReal, ENNReal.toReal_pos (ne_of_gt hc'_pos) hc'_top, fun x ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hc'_top]
  exact (min_le_left c 1).trans (hc x)

/-- Real-valued positive finite upper bound on open `r`-ball measures under
`HasControlledGrowth`. -/
lemma HasControlledGrowth.exists_pos_upper_ball_bound {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : HasControlledGrowth μ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : X, μ (Metric.ball x r) ≤ ENNReal.ofReal C := by
  rcases (hμ r hr).2 with ⟨C, hCtop, hC⟩
  let C' : ℝ≥0∞ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hC'_top : C' ≠ ⊤ := ne_of_lt (max_lt hCtop ENNReal.one_lt_top)
  refine ⟨C'.toReal, ENNReal.toReal_pos (ne_of_gt hC'_pos) hC'_top, fun x ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hC'_top]
  exact (hC x).trans (le_max_left C 1)

/-- Any pseudo-metric measure space with transitive measure-preserving isometries and positive
finite open ball measures has controlled growth. -/
lemma HasControlledGrowth.of_isometry_transitive {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    (htrans : ∀ x y : X, ∃ f : X → X, Isometry f ∧ MeasurePreserving f μ μ ∧ f x = y)
    (hpos : ∀ (x : X) (r : ℝ), 0 < r → 0 < μ (Metric.ball x r))
    (hfin : ∀ (x : X) (r : ℝ), 0 < r → μ (Metric.ball x r) < ⊤) :
    HasControlledGrowth μ := by
  intro r hr
  by_cases hne : Nonempty X
  · rcases hne with ⟨x₀⟩
    have heq : ∀ x : X, μ (Metric.ball x r) = μ (Metric.ball x₀ r) := by
      intro x
      rcases htrans x₀ x with ⟨f, hf_iso, hf_mp, hfx⟩
      have hpre : f ⁻¹' Metric.ball x r = Metric.ball x₀ r := by
        ext z
        simp only [Set.mem_preimage, Metric.mem_ball, ← hfx, hf_iso.dist_eq]
      rw [← hpre, hf_mp.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet]
    exact ⟨⟨μ (Metric.ball x₀ r), hpos x₀ r hr, fun x ↦ (heq x).ge⟩,
      ⟨μ (Metric.ball x₀ r), hfin x₀ r hr, fun x ↦ (heq x).le⟩⟩
  · refine ⟨⟨1, zero_lt_one, fun x ↦ (hne ⟨x⟩).elim⟩,
      ⟨1, ENNReal.one_lt_top, fun x ↦ (hne ⟨x⟩).elim⟩⟩

/-- Product of two controlled-growth spaces (with the `ℓ^∞` product metric and product
measure `μ.prod ν`, with `ν` `s`-finite) has controlled growth. -/
lemma HasControlledGrowth.prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite ν]
    (hμ : HasControlledGrowth μ) (hν : HasControlledGrowth ν) :
    HasControlledGrowth (μ.prod ν) := by
  intro r hr
  rcases hμ r hr with ⟨⟨cX, hcX0, hcX⟩, ⟨CX, hCXtop, hCX⟩⟩
  rcases hν r hr with ⟨⟨cY, hcY0, hcY⟩, ⟨CY, hCYtop, hCY⟩⟩
  refine ⟨⟨cX * cY, ENNReal.mul_pos (ne_of_gt hcX0) (ne_of_gt hcY0), fun p ↦ ?_⟩,
    ⟨CX * CY, ENNReal.mul_lt_top hCXtop hCYtop, fun p ↦ ?_⟩⟩
  · rw [← ball_prod_same, Measure.prod_prod]
    exact mul_le_mul' (hcX p.1) (hcY p.2)
  · rw [← ball_prod_same, Measure.prod_prod]
    exact mul_le_mul' (hCX p.1) (hCY p.2)

/-- Product of two controlled-growth spaces equipped with the `ℓ^2` product metric on
`WithLp 2 (X × Y)` and the pushforward measure `(μ.prod ν).map (WithLp.toLp 2)` has controlled
growth. -/
lemma HasControlledGrowth.prod_withLp {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology Y] {μ : Measure X} {ν : Measure Y} [SFinite ν]
    (hμ : HasControlledGrowth μ) (hν : HasControlledGrowth ν) :
    HasControlledGrowth ((μ.prod ν).map (WithLp.toLp 2)) := by
  have hmeas : Measurable (WithLp.toLp (2 : ℝ≥0∞) : X × Y → WithLp 2 (X × Y)) :=
    (WithLp.prod_continuous_toLp 2 X Y).measurable
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hdist2 : ∀ a b : WithLp 2 (X × Y),
      dist a b = Real.sqrt (dist a.fst b.fst ^ 2 + dist a.snd b.snd ^ 2) := by
    intro a b
    rw [WithLp.prod_dist_eq_add h2pos a b]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div, Real.sqrt_eq_rpow]
  intro r hr
  rcases (hμ (r / 2) (half_pos hr)).1 with ⟨cX, hcX0, hcX⟩
  rcases (hν (r / 2) (half_pos hr)).1 with ⟨cY, hcY0, hcY⟩
  rcases (hμ r hr).2 with ⟨CX, hCXtop, hCX⟩
  rcases (hν r hr).2 with ⟨CY, hCYtop, hCY⟩
  refine ⟨⟨cX * cY, ENNReal.mul_pos (ne_of_gt hcX0) (ne_of_gt hcY0), fun p ↦ ?_⟩,
    ⟨CX * CY, ENNReal.mul_lt_top hCXtop hCYtop, fun p ↦ ?_⟩⟩
  · rw [Measure.map_apply hmeas Metric.isOpen_ball.measurableSet]
    have hsub : Metric.ball p.fst (r / 2) ×ˢ Metric.ball p.snd (r / 2) ⊆
        WithLp.toLp 2 ⁻¹' Metric.ball p r := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only [Set.mem_preimage, Metric.mem_ball] at hx hy ⊢
      rw [hdist2]
      have hsq : dist x p.fst ^ 2 + dist y p.snd ^ 2 < r ^ 2 := by
        have h1 : dist x p.fst ^ 2 < (r / 2) ^ 2 :=
          sq_lt_sq' (by linarith [dist_nonneg (x := x) (y := p.fst)]) hx
        have h2 : dist y p.snd ^ 2 < (r / 2) ^ 2 :=
          sq_lt_sq' (by linarith [dist_nonneg (x := y) (y := p.snd)]) hy
        nlinarith
      exact (Real.sqrt_lt' hr).mpr hsq
    calc
      cX * cY ≤ μ (Metric.ball p.fst (r / 2)) * ν (Metric.ball p.snd (r / 2)) :=
        mul_le_mul' (hcX p.fst) (hcY p.snd)
      _ = (μ.prod ν) (Metric.ball p.fst (r / 2) ×ˢ Metric.ball p.snd (r / 2)) :=
        (Measure.prod_prod _ _).symm
      _ ≤ (μ.prod ν) (WithLp.toLp 2 ⁻¹' Metric.ball p r) := measure_mono hsub
  · rw [Measure.map_apply hmeas Metric.isOpen_ball.measurableSet]
    have hsub : WithLp.toLp 2 ⁻¹' Metric.ball p r ⊆ Metric.ball p.fst r ×ˢ Metric.ball p.snd r := by
      rintro ⟨x, y⟩ hxy
      simp only [Set.mem_preimage, Metric.mem_ball] at hxy
      rw [hdist2] at hxy
      have hsq : dist x p.fst ^ 2 + dist y p.snd ^ 2 < r ^ 2 := (Real.sqrt_lt' hr).mp hxy
      refine ⟨?_, ?_⟩
      · have h1 : dist x p.fst ^ 2 < r ^ 2 := by nlinarith [sq_nonneg (dist y p.snd)]
        exact (abs_lt_of_sq_lt_sq' (by nlinarith) hr.le).2
      · have h2 : dist y p.snd ^ 2 < r ^ 2 := by nlinarith [sq_nonneg (dist x p.fst)]
        exact (abs_lt_of_sq_lt_sq' (by nlinarith) hr.le).2
    calc
      (μ.prod ν) (WithLp.toLp 2 ⁻¹' Metric.ball p r)
          ≤ (μ.prod ν) (Metric.ball p.fst r ×ˢ Metric.ball p.snd r) := measure_mono hsub
      _ = μ (Metric.ball p.fst r) * ν (Metric.ball p.snd r) := Measure.prod_prod _ _
      _ ≤ CX * CY := mul_le_mul' (hCX p.fst) (hCY p.snd)

/-- Euclidean space `EuclideanSpace ℝ (Fin n)` with Lebesgue volume has controlled growth for every
dimension `n : ℕ`. -/
theorem hasControlledGrowth_euclideanSpace (n : ℕ) :
    HasControlledGrowth (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  refine HasControlledGrowth.of_isometry_transitive ?_
    (fun x _ hr ↦ Metric.measure_ball_pos volume x hr)
    (fun _ _ _ ↦ measure_ball_lt_top)
  intro x y
  refine ⟨fun z ↦ (y - x) + z, isometry_add_left (y - x),
    measurePreserving_add_left volume (y - x), by abel_nf⟩

/-- The compact unit interval `Set.Icc (0 : ℝ) 1` equipped with restricted Lebesgue measure has
controlled growth. -/
theorem hasControlledGrowth_Icc_zero_one :
    HasControlledGrowth (volume : Measure (Set.Icc (0 : ℝ) 1)) := by
  intro r hr
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδpos : 0 < δ := lt_min (half_pos hr) (by norm_num)
  refine ⟨⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδpos, fun x ↦ ?_⟩,
    ⟨1, ENNReal.one_lt_top, fun x ↦ by
      have hle : (volume : Measure (Set.Icc (0 : ℝ) 1)) (Metric.ball x r) ≤ volume Set.univ :=
        measure_mono (Set.subset_univ _)
      simpa using hle⟩⟩
  by_cases hx : x.val ≤ 1 / 2
  · have hsub : Set.Icc x.val (x.val + δ) ⊆ Subtype.val '' Metric.ball x r := by
      intro t ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨x.property.1.trans ht.1, ht.2.trans (by linarith [min_le_right (r / 2) (1 / 2)])⟩
      refine ⟨⟨t, ht_mem⟩, ?_, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hδr : δ ≤ r / 2 := min_le_left _ _
      constructor <;> linarith [ht.1, ht.2]
    rw [unitInterval.volume_apply]
    calc
      ENNReal.ofReal δ = volume (Set.Icc x.val (x.val + δ)) := by
        rw [Real.volume_Icc, add_sub_cancel_left]
      _ ≤ volume (Subtype.val '' Metric.ball x r) := measure_mono hsub
  · have hsub : Set.Icc (x.val - δ) x.val ⊆ Subtype.val '' Metric.ball x r := by
      intro t ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(by linarith [min_le_right (r / 2) (1 / 2)] : (0 : ℝ) ≤ x.val - δ).trans ht.1,
          ht.2.trans x.property.2⟩
      refine ⟨⟨t, ht_mem⟩, ?_, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hδr : δ ≤ r / 2 := min_le_left _ _
      constructor <;> linarith [ht.1, ht.2]
    rw [unitInterval.volume_apply]
    calc
      ENNReal.ofReal δ = volume (Set.Icc (x.val - δ) x.val) := by
        rw [Real.volume_Icc, sub_sub_cancel]
      _ ≤ volume (Subtype.val '' Metric.ball x r) := measure_mono hsub

/-- Counterexample: the zero measure on `ℝ` does not have controlled growth. -/
theorem not_hasControlledGrowth_zero :
    ¬ HasControlledGrowth (0 : Measure ℝ) := by
  intro h
  rcases (h 1 zero_lt_one).1 with ⟨c, hc0, hc⟩
  have hle : c ≤ 0 := by simpa using hc 0
  exact not_lt_of_ge hle hc0

/-- Counterexample: a Dirac point mass on `ℝ` does not have controlled growth. -/
theorem not_hasControlledGrowth_dirac (x₀ : ℝ) :
    ¬ HasControlledGrowth (Measure.dirac x₀) := by
  intro h
  rcases (h 1 zero_lt_one).1 with ⟨c, hc0, hc⟩
  have hmem : x₀ ∉ Metric.ball (x₀ + 2) 1 := by
    rw [Metric.mem_ball, Real.dist_eq]
    norm_num
  have hzero : Measure.dirac x₀ (Metric.ball (x₀ + 2) 1) = 0 := by
    rw [Measure.dirac_apply' x₀ Metric.isOpen_ball.measurableSet, Set.indicator_of_notMem hmem]
  have hle : c ≤ 0 := hzero ▸ hc (x₀ + 2)
  exact not_lt_of_ge hle hc0

end ControlledGrowth

end MeasureTheory

/-! ### Non-Vacuity Witnesses -/

namespace SimpleGraph

/-- Concrete `1`-thick topological embedding of the complete graph `K₂ = (⊤ : SimpleGraph (Fin 2))`
into `ℝ` sending vertex `0 ↦ 0`, vertex `1 ↦ 1`, and the unique edge linearly onto `[0, 1]`. -/
theorem exists_one_thick_embedding_K2 :
    ∃ g : TopRealization (⊤ : SimpleGraph (Fin 2)) → ℝ,
      IsThickEmbedding (⊤ : SimpleGraph (Fin 2)) 1 g ∧ embeddingDiam g = 1 := by
  let Γ : SimpleGraph (Fin 2) := ⊤
  let fV : Fin 2 → ℝ := fun i ↦ (i.val : ℝ)
  let fE : Γ.edgeSet → Set.Icc (0 : ℝ) 1 → ℝ := fun e t ↦
    (1 - t.val) * fV (edgeFst Γ e) + t.val * fV (edgeSnd Γ e)
  let g : TopRealization Γ → ℝ := TopRealization.lift fV fE
    (fun e ↦ by simp [fE]) (fun e ↦ by simp [fE])
  have hc : Continuous g := TopRealization.continuous_lift _ _ _ _ fun e ↦ by fun_prop
  have hfin2 : ∀ u v : Fin 2, u ≠ v → (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
    intro u v huv; fin_cases u <;> fin_cases v <;> simp_all
  have hi : Function.Injective g := by
    refine TopRealization.lift_injective _ _ _ _ ?_ ?_ ?_ ?_
    · intro u v h
      fin_cases u <;> fin_cases v <;> simp [fV] at h ⊢
    · intro e t₁ t₂ ht
      have hne : fV (edgeFst Γ e) ≠ fV (edgeSnd Γ e) := by
        intro h
        have hv : edgeFst Γ e = edgeSnd Γ e := by
          have := edgeFst_ne_edgeSnd Γ e
          rcases hfin2 _ _ this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [fV, h1, h2] at h
        exact edgeFst_ne_edgeSnd Γ e hv
      apply Subtype.ext
      have hlin : (t₁.val - t₂.val) * (fV (edgeSnd Γ e) - fV (edgeFst Γ e)) = 0 := by
        simp only [fE] at ht; linarith
      rcases mul_eq_zero.mp hlin with h0 | h0
      · linarith
      · exact absurd (sub_eq_zero.mp h0).symm hne
    · intro v e t ht
      simp only [fE]
      rcases hfin2 _ _ (edgeFst_ne_edgeSnd Γ e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · fin_cases v <;> simp [fV, h1, h2] <;> linarith [ht.1, ht.2]
      · fin_cases v <;> simp [fV, h1, h2] <;> linarith [ht.1, ht.2]
    · intro e₁ e₂ hne
      exfalso
      apply hne
      apply Subtype.ext
      rw [← mk_edgeFst_edgeSnd Γ e₁, ← mk_edgeFst_edgeSnd Γ e₂]
      rcases hfin2 _ _ (edgeFst_ne_edgeSnd Γ e₁) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hfin2 _ _ (edgeFst_ne_edgeSnd Γ e₂) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        simp [h1, h2, h3, h4, Sym2.eq_swap]
  have hthick : IsThickEmbedding Γ 1 g := by
    refine ⟨TopRealization.isEmbedding_of_continuous_injective hc hi, ?_, ?_, ?_⟩
    · intro u v huv
      simp only [g, TopRealization.lift_vertex, Real.dist_eq]
      rcases hfin2 u v huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [fV]
    · intro e t v hv
      exfalso
      have hne := edgeFst_ne_edgeSnd Γ e
      rw [← mk_edgeFst_edgeSnd Γ e, Sym2.mem_iff] at hv
      push Not at hv
      rcases hfin2 _ _ hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> fin_cases v <;> simp_all
    · intro e₁ e₂ t₁ t₂ hdisj
      exfalso
      have h1 := hfin2 _ _ (edgeFst_ne_edgeSnd Γ e₁)
      have h2 := hfin2 _ _ (edgeFst_ne_edgeSnd Γ e₂)
      have hm1 : (0 : Fin 2) ∈ e₁.val := by
        rw [← mk_edgeFst_edgeSnd Γ e₁]
        rcases h1 with ⟨a, _⟩ | ⟨_, b⟩
        · rw [← a]; exact Sym2.mem_mk_left _ _
        · rw [← b]; exact Sym2.mem_mk_right _ _
      have hm2 : (0 : Fin 2) ∈ e₂.val := by
        rw [← mk_edgeFst_edgeSnd Γ e₂]
        rcases h2 with ⟨a, _⟩ | ⟨_, b⟩
        · rw [← a]; exact Sym2.mem_mk_left _ _
        · rw [← b]; exact Sym2.mem_mk_right _ _
      exact hdisj 0 ⟨hm1, hm2⟩
  refine ⟨g, hthick, le_antisymm ?_ (embeddingDiam_ge_of_isThickEmbedding hthick)⟩
  refine embeddingDiam_le_of_forall_dist_le zero_le_one fun x y ↦ ?_
  have hrange : ∀ z : TopRealization Γ, g z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z
    rcases TopRealization.eq_vertex_or_edgeMap_Ioo z with ⟨v, rfl⟩ | ⟨e, t, _, rfl⟩
    · fin_cases v <;> simp [g, fV]
    · simp only [g, TopRealization.lift_edgeMap, fE, Set.mem_Icc]
      rcases hfin2 _ _ (edgeFst_ne_edgeSnd Γ e) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [fV, h1, h2] <;> constructor <;> linarith [t.property.1, t.property.2]
  have hx := hrange x
  have hy := hrange y
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

end SimpleGraph
