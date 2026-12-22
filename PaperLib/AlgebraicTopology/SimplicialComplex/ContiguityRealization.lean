module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
public import PaperLib.Topology.Homotopy.RelativeTopologicalComplexity
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.SimplicialApproximation

/-!
# Simplicial Contiguity Realizations, Categorical Product Polyhedra, and Relative TC

Bridges combinatorial homotopy theory (`PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity`)
and relative topological complexity (`PaperLib.Topology.Homotopy.RelativeTopologicalComplexity`)
with `TauCeti`'s weak-topology `AbstractSimplicialComplex.Realization` and
`AbstractSimplicialComplex.openSimplicialNeighborhoodDeformation`.

## Main declarations

- `PreAbstractSimplicialComplex.vertexComplex`, `SimplicialMap.onVertexComplex`,
  `vertexComplexInclusion`, `AbstractSimplicialComplex.subcomplexPolyhedronHomeomorph`.
- `AreContiguous.realizationHomotopy`, `AreContiguous.homotopic_realizationMap`,
  `SameContiguityClass.homotopic_realizationMap`,
  `IsStrongHomotopyEquiv.realizationHomotopyEquiv`,
  `IsStronglyCollapsible.contractibleSpace_realization`,
  `IsStronglyCollapsible.contractibleSpace_realization_vertexComplex`.
- `AbstractSimplicialComplex.categoricalProd`, `prodProjMap`, `prodSectionMap`,
  `prodProjMap_comp_prodSectionMap`, `prodProjMap_comp_realizationMap_relDiag`,
  `realizationRangeHomeomorph`, `openNeighborhood_hasHomotopySectionOn_relativeDiag`,
  `AbstractSimplicialComplex.relativeTopologicalComplexity_le_of_simplicialCover`,
  `PreAbstractSimplicialComplex.relativeTopologicalComplexity_le_of_simplicialCover`.

## References

* Ameneh Babaee, Hanieh Mirebrahimi, Hamid Torabi, Soheila Fahimi, *On Targeted Complexity of
  Discrete Motion*, arXiv:2508.07052 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Topology TauCeti.SetLike ContinuousMap

/-! ### 1. Precomplex-to-Complex Bridge and Subcomplex Polyhedron Identification -/

namespace PreAbstractSimplicialComplex
section VertexComplex

variable {α β γ : Type*} [DecidableEq α]
variable {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
variable {P : PreAbstractSimplicialComplex γ}

/-- The abstract simplicial complex on the active vertex subtype `K.vertices` of `K`. -/
@[expose] def vertexComplex (K : PreAbstractSimplicialComplex α) :
    AbstractSimplicialComplex K.vertices where
  toPreAbstractSimplicialComplex := K.comap Subtype.val
  singleton_mem v := by
    change ({v} : Finset K.vertices).image Subtype.val ∈ K
    rw [Finset.image_singleton]; exact v.property

theorem toPreAbstractSimplicialComplex_vertexComplex (K : PreAbstractSimplicialComplex α) :
    K.vertexComplex.toPreAbstractSimplicialComplex = K.comap Subtype.val := rfl

@[simp, grind =] theorem mem_vertexComplex {σ : Finset K.vertices} :
    σ ∈ K.vertexComplex ↔ σ.image Subtype.val ∈ K := Iff.rfl

/-- If `K` is finite, then `K.vertexComplex` has finitely many faces. -/
theorem vertexComplex_faces_finite (hK : K.IsFinite) : K.vertexComplex.faces.Finite :=
  (isFinite_iff_faces_finite.mp hK).preimage (Finset.image_injective Subtype.val_injective).injOn

/-- Restriction of a simplicial map `f : K → L` to the active-vertex complexes. -/
@[expose] def SimplicialMap.onVertexComplex [DecidableEq β] (f : SimplicialMap K L) :
    SimplicialMap K.vertexComplex.toPreAbstractSimplicialComplex
      L.vertexComplex.toPreAbstractSimplicialComplex where
  toFun v := ⟨f v.val, f.map_mem_vertices v.property⟩
  map_face' σ hσ := by
    change (σ.image fun v ↦
        (⟨f v.val, f.map_mem_vertices v.property⟩ : L.vertices)).image Subtype.val ∈ L
    simpa only [Finset.image_image, Function.comp_def] using f.map_face hσ

@[simp] theorem SimplicialMap.onVertexComplex_apply [DecidableEq β] (f : SimplicialMap K L)
    (v : K.vertices) : f.onVertexComplex v = ⟨f v.val, f.map_mem_vertices v.property⟩ := rfl

@[simp] theorem SimplicialMap.onVertexComplex_id (K : PreAbstractSimplicialComplex α) :
    (SimplicialMap.id K).onVertexComplex =
      SimplicialMap.id K.vertexComplex.toPreAbstractSimplicialComplex :=
  DFunLike.ext _ _ fun _ ↦ by simp

@[simp] theorem SimplicialMap.onVertexComplex_comp [DecidableEq β] [DecidableEq γ]
    (g : SimplicialMap L P) (f : SimplicialMap K L) :
    (g.comp f).onVertexComplex = g.onVertexComplex.comp f.onVertexComplex :=
  DFunLike.ext _ _ fun _ ↦ by simp

@[simp] theorem SimplicialMap.onVertexComplex_const [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    (v : β) (hv : ({v} : Finset β) ∈ L) :
    (SimplicialMap.const K L v hv).onVertexComplex =
      SimplicialMap.const K.vertexComplex.toPreAbstractSimplicialComplex
        L.vertexComplex.toPreAbstractSimplicialComplex ⟨v, hv⟩
        (L.vertexComplex.singleton_mem ⟨v, hv⟩) := DFunLike.ext _ _ fun _ ↦ by simp

/-- Passing to active-vertex complexes preserves contiguity of simplicial maps. -/
theorem AreContiguous.onVertexComplex [DecidableEq β] {f g : SimplicialMap K L}
    (h : AreContiguous f g) : AreContiguous f.onVertexComplex g.onVertexComplex := fun σ hσ ↦ by
  change (σ.image f.onVertexComplex ∪ σ.image g.onVertexComplex).image Subtype.val ∈ L
  simpa only [Finset.image_union, Finset.image_image, Function.comp_def,
    SimplicialMap.onVertexComplex_apply] using h hσ

/-- Passing to active-vertex complexes preserves contiguity classes of simplicial maps. -/
theorem SameContiguityClass.onVertexComplex [DecidableEq β] {f g : SimplicialMap K L}
    (h : SameContiguityClass f g) : SameContiguityClass f.onVertexComplex g.onVertexComplex :=
  Relation.ReflTransGen.lift SimplicialMap.onVertexComplex
    (fun _ _ hab ↦ hab.onVertexComplex) _ _ h

/-- Passing to active-vertex complexes preserves strong collapsibility. -/
theorem IsStronglyCollapsible.vertexComplex (h : K.IsStronglyCollapsible) :
    K.vertexComplex.toPreAbstractSimplicialComplex.IsStronglyCollapsible := by
  obtain ⟨v, hv, hid⟩ := h
  exact ⟨⟨v, hv⟩, K.vertexComplex.singleton_mem ⟨v, hv⟩, by simpa using hid.onVertexComplex⟩

/-- The canonical simplicial inclusion of `Ω.vertexComplex` into an ambient
`AbstractSimplicialComplex K` whenever `Ω ≤ K.toPreAbstractSimplicialComplex`. -/
@[expose] def vertexComplexInclusion (K : AbstractSimplicialComplex α)
    {Ω : PreAbstractSimplicialComplex α} (hΩ : Ω ≤ K.toPreAbstractSimplicialComplex) :
    SimplicialMap Ω.vertexComplex.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex := ⟨Subtype.val, fun _ hσ ↦ hΩ hσ⟩

@[simp] theorem coe_vertexComplexInclusion (K : AbstractSimplicialComplex α)
    {Ω : PreAbstractSimplicialComplex α} (hΩ : Ω ≤ K.toPreAbstractSimplicialComplex) :
    ⇑(vertexComplexInclusion K hΩ) = Subtype.val := rfl

@[simp] theorem vertexComplexInclusion_apply (K : AbstractSimplicialComplex α)
    {Ω : PreAbstractSimplicialComplex α} (hΩ : Ω ≤ K.toPreAbstractSimplicialComplex)
    (v : Ω.vertices) : vertexComplexInclusion K hΩ v = v.val := rfl

end VertexComplex
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex
section SubcomplexPolyhedron

open PreAbstractSimplicialComplex

variable {α : Type*} [DecidableEq α]
variable {K : AbstractSimplicialComplex α} {Ω : PreAbstractSimplicialComplex α}

private theorem image_subtype_val_of_mem {σ : Finset α} (hσ : σ ∈ Ω)
    [DecidablePred (· ∈ Ω.vertices)] : (σ.subtype (· ∈ Ω.vertices)).image Subtype.val = σ := by
  simpa only [Finset.map_eq_image, Function.Embedding.coe_subtype] using
    Finset.subtype_map_of_mem (s := σ) (p := (· ∈ Ω.vertices))
      (fun _ hv ↦ mem_vertices_of_mem hσ hv)

private theorem comapDomain_mem_vertexComplex (z : {z : Realization K // z.val.support ∈ Ω}) :
    Finsupp.comapDomain Subtype.val z.val.val Subtype.val_injective.injOn ∈
      (standardGeometricComplex Ω.vertexComplex).space := by
  classical
  let σ : Finset Ω.vertices := z.val.val.support.subtype (· ∈ Ω.vertices)
  refine mem_realization_iff.mpr
    ⟨σ, mem_vertexComplex.mpr ((image_subtype_val_of_mem z.property).symm ▸ z.property), ?_⟩
  let c : Ω.vertices →₀ ℝ := Finsupp.comapDomain Subtype.val z.val.val Subtype.val_injective.injOn
  have hmem : c ∈ convexHull ℝ ((fun v : Ω.vertices ↦ Finsupp.single v (1 : ℝ)) '' (σ : Set _)) :=
    mem_standardSimplex_iff.mpr ⟨fun v ↦ Realization.nonneg K z.val v.val, by
      have hsum : c.sum (fun _ r ↦ r) = (Finsupp.mapDomain Subtype.val c).sum (fun _ r ↦ r) :=
        (Finsupp.sum_mapDomain_index_addMonoidHom (fun _ ↦ AddMonoidHom.id ℝ)).symm
      rw [hsum, Finsupp.mapDomain_comapDomain Subtype.val Subtype.val_injective z.val.val
          fun v hv ↦ ⟨⟨v, mem_vertices_of_mem z.property hv⟩, rfl⟩]
      exact Realization.sum_eq_one K z.val, fun v hv ↦ by
      rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hv
      exact Finset.mem_subtype.mpr (Finsupp.mem_support_iff.mpr hv)⟩
  simpa only [Finset.coe_image] using hmem

private theorem support_vertexComplexInclusion_mem (hΩ : Ω ≤ K.toPreAbstractSimplicialComplex)
    (x : Realization Ω.vertexComplex) :
    ((vertexComplexInclusion K hΩ).realizationMap x).val.support ∈ Ω := by
  rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
  exact support_mem Ω.vertexComplex x

private theorem continuous_comapDomain_vertexComplex (hΩ : Ω ≤ K.toPreAbstractSimplicialComplex) :
    Continuous (fun z : {z : Realization K // z.val.support ∈ Ω} ↦
      (⟨Finsupp.comapDomain Subtype.val z.val.val Subtype.val_injective.injOn,
        comapDomain_mem_vertexComplex z⟩ : Realization Ω.vertexComplex)) := by
  classical
  rw [continuous_subtype_iff_faceInclusion hΩ]; intro τ hτ
  let τ' : Finset Ω.vertices := τ.subtype (· ∈ Ω.vertices)
  have hτ_eq : τ'.image (Function.Embedding.subtype (· ∈ Ω.vertices)) = τ :=
    image_subtype_val_of_mem hτ
  have hτ' : τ' ∈ Ω.vertexComplex := mem_vertexComplex.mpr ((image_subtype_val_of_mem hτ).symm ▸ hτ)
  have hcomp : Continuous (faceInclusion Ω.vertexComplex ⟨τ', hτ'⟩ ∘
      (fun y : StandardSimplex τ ↦ StandardSimplex.comap
        (f := Function.Embedding.subtype (· ∈ Ω.vertices)) ⟨y.val, hτ_eq.symm ▸ y.property⟩)) :=
    (continuous_faceInclusion Ω.vertexComplex ⟨τ', hτ'⟩).comp
      ((StandardSimplex.continuous_comap (Function.Embedding.subtype (· ∈ Ω.vertices))).comp
        (continuous_induced_rng.mpr continuous_induced_dom))
  exact hcomp.congr fun y ↦ Subtype.ext <| by
    simp only [Function.comp_apply, faceInclusion_val, StandardSimplex.comap_val]; rfl

/-- **Canonical subcomplex polyhedron homeomorphism**: for `Ω ≤ K.toPreAbstractSimplicialComplex`,
`Realization Ω.vertexComplex ≃ₜ {z : Realization K // z.1.support ∈ Ω}`. -/
def subcomplexPolyhedronHomeomorph (hΩ : Ω ≤ K.toPreAbstractSimplicialComplex) :
    Realization Ω.vertexComplex ≃ₜ {z : Realization K // z.val.support ∈ Ω} where
  toFun x := ⟨(vertexComplexInclusion K hΩ).realizationMap x,
    support_vertexComplexInclusion_mem hΩ x⟩
  invFun z := ⟨Finsupp.comapDomain Subtype.val z.val.val Subtype.val_injective.injOn,
    comapDomain_mem_vertexComplex z⟩
  left_inv x := Subtype.ext <| by
    simpa only [SimplicialMap.realizationMap_val, coe_vertexComplexInclusion] using
      Finsupp.comapDomain_mapDomain Subtype.val Subtype.val_injective x.val
  right_inv z := Subtype.ext <| Subtype.ext <| by
    rw [SimplicialMap.realizationMap_val, coe_vertexComplexInclusion]
    exact Finsupp.mapDomain_comapDomain Subtype.val Subtype.val_injective z.val.val fun v hv ↦
      ⟨⟨v, mem_vertices_of_mem z.property hv⟩, rfl⟩
  continuous_toFun := (vertexComplexInclusion K hΩ).realizationMap.continuous.subtype_mk
    (support_vertexComplexInclusion_mem hΩ)
  continuous_invFun := continuous_comapDomain_vertexComplex hΩ

@[simp] theorem subcomplexPolyhedronHomeomorph_apply_val
    (hΩ : Ω ≤ K.toPreAbstractSimplicialComplex) (x : Realization Ω.vertexComplex) :
    ((subcomplexPolyhedronHomeomorph hΩ x : {z : Realization K // z.val.support ∈ Ω}) :
        Realization K) = (vertexComplexInclusion K hΩ).realizationMap x := by
  simp only [subcomplexPolyhedronHomeomorph, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]

@[simp] theorem subcomplexPolyhedronHomeomorph_symm_val (hΩ : Ω ≤ K.toPreAbstractSimplicialComplex)
    (z : {z : Realization K // z.val.support ∈ Ω}) :
    ((subcomplexPolyhedronHomeomorph hΩ).symm z).val =
      Finsupp.comapDomain Subtype.val z.val.val Subtype.val_injective.injOn := by
  unfold subcomplexPolyhedronHomeomorph; rfl

/-- Composing `|(vertexComplexInclusion K hΩ)|` with `(subcomplexPolyhedronHomeomorph hΩ).symm`
recovers the subtype inclusion into `Realization K`. -/
@[simp] theorem vertexComplexInclusion_realizationMap_comp_symm
    (hΩ : Ω ≤ K.toPreAbstractSimplicialComplex) :
    (vertexComplexInclusion K hΩ).realizationMap.comp
        (subcomplexPolyhedronHomeomorph hΩ).symm.toContinuousMap =
      ContinuousMap.subtypeVal {z : Realization K | z.val.support ∈ Ω} :=
  ContinuousMap.ext fun z ↦ by
    rw [ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap, ContinuousMap.subtypeVal_apply,
      ← subcomplexPolyhedronHomeomorph_apply_val hΩ, Homeomorph.apply_symm_apply]

end SubcomplexPolyhedron
end AbstractSimplicialComplex

/-! ### 2. Contiguity Induces Homotopy on Weak Realizations -/

namespace PreAbstractSimplicialComplex
section ContiguityHomotopy

open AbstractSimplicialComplex

variable {α β : Type*} [DecidableEq β]
variable {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}

/-- Straight-line homotopy on weak realizations between contiguous simplicial maps, with no
finiteness assumption on `K` or `L`. -/
def AreContiguous.realizationHomotopy
    {f g : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hfg : AreContiguous f g) : f.realizationMap.Homotopy g.realizationMap :=
  affineHomotopy f.realizationMap g.realizationMap fun x ↦ by
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    exact hfg (support_mem K x)

/-- Contiguous simplicial maps induce homotopic continuous maps on weak realizations. -/
theorem AreContiguous.homotopic_realizationMap
    {f g : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hfg : AreContiguous f g) : f.realizationMap.Homotopic g.realizationMap :=
  ⟨hfg.realizationHomotopy⟩

/-- Simplicial maps in the same contiguity class induce homotopic continuous maps on weak
realizations. -/
theorem SameContiguityClass.homotopic_realizationMap
    {f g : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hfg : SameContiguityClass f g) : f.realizationMap.Homotopic g.realizationMap := by
  induction hfg with
  | refl => exact ContinuousMap.Homotopic.refl _
  | tail _ hbc ih => exact ih.trans hbc.homotopic_realizationMap

/-- A strong homotopy equivalence of simplicial complexes induces a homotopy equivalence on their
weak realizations. -/
def IsStrongHomotopyEquiv.realizationHomotopyEquiv [DecidableEq α]
    {f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hf : IsStrongHomotopyEquiv f) : Realization K ≃ₕ Realization L where
  toFun := f.realizationMap
  invFun := hf.choose.realizationMap
  left_inv := by
    rw [← SimplicialMap.realizationMap_comp, ← SimplicialMap.realizationMap_id]
    exact hf.choose_spec.1.homotopic_realizationMap
  right_inv := by
    rw [← SimplicialMap.realizationMap_comp, ← SimplicialMap.realizationMap_id]
    exact hf.choose_spec.2.homotopic_realizationMap

@[simp] theorem IsStrongHomotopyEquiv.realizationHomotopyEquiv_toFun [DecidableEq α]
    {f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hf : IsStrongHomotopyEquiv f) : hf.realizationHomotopyEquiv.toFun = f.realizationMap := by
  simp only [IsStrongHomotopyEquiv.realizationHomotopyEquiv]

/-- The realization of a constant simplicial map is the constant continuous map to that vertex. -/
@[simp] theorem SimplicialMap.realizationMap_const (v : β) (hv : ({v} : Finset β) ∈ L) :
    (SimplicialMap.const K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex v
      hv).realizationMap = ContinuousMap.const (Realization K) (vertex L v) := by
  refine ContinuousMap.ext fun x ↦ Subtype.ext <| Finsupp.ext fun w ↦ ?_
  rw [SimplicialMap.realizationMap_val, SimplicialMap.coe_const, ContinuousMap.const_apply,
    vertex_val, Finsupp.mapDomain, Finsupp.sum_apply]
  simp only [Finsupp.single_apply]
  by_cases hwv : w = v
  · subst hwv; simpa [Finsupp.sum] using Realization.sum_eq_one K x
  · simp [Finsupp.sum, hwv]

/-- **Strong collapsibility implies contractibility (abstract complex)**: if
`K : AbstractSimplicialComplex α` is strongly collapsible, its weak realization is contractible. -/
theorem IsStronglyCollapsible.contractibleSpace_realization [DecidableEq α]
    (hK : K.toPreAbstractSimplicialComplex.IsStronglyCollapsible) :
    ContractibleSpace (Realization K) := by
  obtain ⟨v, hv, hid⟩ := hK
  refine (contractible_iff_id_nullhomotopic (Realization K)).mpr ⟨vertex K v, ?_⟩
  simpa [SimplicialMap.realizationMap_id, SimplicialMap.realizationMap_const] using
    hid.homotopic_realizationMap

/-- **Strong collapsibility implies contractibility (precomplex)**: if
`P : PreAbstractSimplicialComplex α` is strongly collapsible, the weak realization of
`P.vertexComplex` is contractible. -/
theorem IsStronglyCollapsible.contractibleSpace_realization_vertexComplex [DecidableEq α]
    {P : PreAbstractSimplicialComplex α} (hP : P.IsStronglyCollapsible) :
    ContractibleSpace (Realization P.vertexComplex) :=
  hP.vertexComplex.contractibleSpace_realization

end ContiguityHomotopy
end PreAbstractSimplicialComplex

/-! ### 3. Categorical Product Realizations and Open-Neighborhood Section Transfer -/

namespace AbstractSimplicialComplex
section RealizationRange

/-- Canonical homeomorphism between `Realization L` and `Set.range (realizationMap hLK)`. -/
def realizationRangeHomeomorph {α : Type*} {K L : AbstractSimplicialComplex α} (hLK : L ≤ K) :
    Realization L ≃ₜ Set.range (AbstractSimplicialComplex.realizationMap hLK) :=
  (isClosedEmbedding_realizationMap hLK).isEmbedding.toHomeomorph

@[simp] theorem realizationRangeHomeomorph_apply_val {α : Type*} {K L : AbstractSimplicialComplex α}
    (hLK : L ≤ K) (y : Realization L) :
    (realizationRangeHomeomorph hLK y : Realization K) =
      AbstractSimplicialComplex.realizationMap hLK y :=
  Topology.IsEmbedding.toHomeomorph_apply_coe _ y

end RealizationRange

section CategoricalProdRealization

open PreAbstractSimplicialComplex

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The categorical product of two abstract simplicial complexes. -/
@[expose] def categoricalProd (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) :
    AbstractSimplicialComplex (α × β) where
  toPreAbstractSimplicialComplex :=
    K.toPreAbstractSimplicialComplex.categoricalProd L.toPreAbstractSimplicialComplex
  singleton_mem p := by
    change ({p} : Finset (α × β)).image Prod.fst ∈ K ∧ ({p} : Finset (α × β)).image Prod.snd ∈ L
    simp only [Finset.image_singleton]; exact ⟨K.singleton_mem p.1, L.singleton_mem p.2⟩

@[simp, grind =] theorem mem_categoricalProd {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} {σ : Finset (α × β)} :
    σ ∈ K.categoricalProd L ↔ σ.image Prod.fst ∈ K ∧ σ.image Prod.snd ∈ L := Iff.rfl

@[simp] theorem toPreAbstractSimplicialComplex_categoricalProd
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) :
    (K.categoricalProd L).toPreAbstractSimplicialComplex =
      K.toPreAbstractSimplicialComplex.categoricalProd L.toPreAbstractSimplicialComplex := rfl

/-- The Cartesian product of faces of `K` and `L` is a face of `K.categoricalProd L`. -/
theorem product_mem_categoricalProd {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} {σ : Finset α} {τ : Finset β}
    (hσ : σ ∈ K) (hτ : τ ∈ L) : σ ×ˢ τ ∈ K.categoricalProd L := by
  obtain ⟨a₀, ha₀⟩ := (K.isRelLowerSet_faces hσ).1
  obtain ⟨b₀, hb₀⟩ := (L.isRelLowerSet_faces hτ).1
  rw [mem_categoricalProd, show (σ ×ˢ τ).image Prod.fst = σ from Finset.ext fun a ↦
      ⟨fun h ↦ by obtain ⟨_, hp, rfl⟩ := Finset.mem_image.mp h; exact (Finset.mem_product.mp hp).1,
       fun ha ↦ Finset.mem_image.mpr ⟨(a, b₀), Finset.mem_product.mpr ⟨ha, hb₀⟩, rfl⟩⟩,
    show (σ ×ˢ τ).image Prod.snd = τ from Finset.ext fun b ↦
      ⟨fun h ↦ by obtain ⟨_, hp, rfl⟩ := Finset.mem_image.mp h; exact (Finset.mem_product.mp hp).2,
       fun hb ↦ Finset.mem_image.mpr ⟨(a₀, b), Finset.mem_product.mpr ⟨ha₀, hb⟩, rfl⟩⟩]
  exact ⟨hσ, hτ⟩

/-- The canonical projection `|K ∏ L| → |K| × |L|` induced by the two simplicial projections. -/
def prodProjMap (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) :
    C(Realization (K.categoricalProd L), Realization K × Realization L) :=
  (SimplicialMap.realizationMap (K := K.categoricalProd L)
    (SimplicialMap.fst K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)).prodMk
  (SimplicialMap.realizationMap (K := K.categoricalProd L)
    (SimplicialMap.snd K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex))

@[simp] theorem prodProjMap_apply_fst_val (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) (z : Realization (K.categoricalProd L)) :
    ((prodProjMap K L z).1 : α →₀ ℝ) = Finsupp.mapDomain Prod.fst z.val :=
  SimplicialMap.realizationMap_val (K := K.categoricalProd L)
    (SimplicialMap.fst K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) z

@[simp] theorem prodProjMap_apply_snd_val (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) (z : Realization (K.categoricalProd L)) :
    ((prodProjMap K L z).2 : β →₀ ℝ) = Finsupp.mapDomain Prod.snd z.val :=
  SimplicialMap.realizationMap_val (K := K.categoricalProd L)
    (SimplicialMap.snd K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) z

private def prodFinsupp (x : α →₀ ℝ) (y : β →₀ ℝ) : (α × β) →₀ ℝ :=
  Finsupp.onFinset (x.support ×ˢ y.support) (fun p ↦ x p.1 * y p.2) fun _ hp ↦
    Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hp),
      Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hp)⟩

omit [DecidableEq α] [DecidableEq β] in
private theorem prodFinsupp_support (x : α →₀ ℝ) (y : β →₀ ℝ) :
    (prodFinsupp x y).support = x.support ×ˢ y.support := by
  ext ⟨a, b⟩; simp [prodFinsupp, Finsupp.mem_support_iff]

omit [DecidableEq α] [DecidableEq β] in
private theorem prodFinsupp_mem_standardSimplex {σ : Finset α} {τ : Finset β}
    (x : StandardSimplex σ) (y : StandardSimplex τ) :
    prodFinsupp x.val y.val ∈
      convexHull ℝ ((fun p ↦ Finsupp.single p (1 : ℝ)) '' ((σ ×ˢ τ : Finset (α × β)) : Set _)) := by
  rw [mem_standardSimplex_iff]
  refine ⟨fun p ↦ mul_nonneg (StandardSimplex.nonneg x p.1) (StandardSimplex.nonneg y p.2), ?_, ?_⟩
  · rw [Finsupp.sum, prodFinsupp_support, Finset.sum_product]
    simp only [prodFinsupp, Finsupp.onFinset_apply, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [show ∑ a ∈ x.val.support, x.val a = 1 from StandardSimplex.sum_eq_one x,
      show ∑ b ∈ y.val.support, y.val b = 1 from StandardSimplex.sum_eq_one y, mul_one]
  · rw [prodFinsupp_support]
    exact Finset.product_subset_product (StandardSimplex.support_subset x)
      (StandardSimplex.support_subset y)

private theorem prodFinsupp_mem_realization (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) (x : Realization K) (y : Realization L) :
    prodFinsupp x.val y.val ∈ (standardGeometricComplex (K.categoricalProd L)).space :=
  mem_realization_iff.mpr ⟨(carrier K x).val ×ˢ (carrier L y).val,
    product_mem_categoricalProd (carrier K x).property (carrier L y).property, by
    simpa only [Finset.coe_image] using prodFinsupp_mem_standardSimplex
      ⟨x.val, mem_convexHull_carrier K x⟩ ⟨y.val, mem_convexHull_carrier L y⟩⟩

/-- Canonical continuous section `|K| × |L| → |K ∏ L|` sending `(x, y)` to `(a, b) ↦ x a * y b`
in the weak topology whenever `K.faces.Finite`. -/
def prodSectionMap (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    (hK : K.faces.Finite) :
    C(Realization K × Realization L, Realization (K.categoricalProd L)) where
  toFun q := ⟨prodFinsupp q.1.val q.2.val, prodFinsupp_mem_realization K L q.1 q.2⟩
  continuous_toFun := by
    have : CompactSpace (Realization K) := K.compactSpace_realization_of_finite_faces hK
    rw [continuous_prod_iff_faceInclusion]; intro τ
    suffices hswap : Continuous (fun p : StandardSimplex τ.val × Realization K ↦
        (⟨prodFinsupp p.2.val (faceInclusion L τ p.1).val,
          prodFinsupp_mem_realization K L p.2 (faceInclusion L τ p.1)⟩ :
          Realization (K.categoricalProd L))) from hswap.comp continuous_swap
    rw [continuous_prod_iff_faceInclusion]; intro σ
    let g : StandardSimplex τ.val × StandardSimplex σ.val → StandardSimplex (σ.val ×ˢ τ.val) :=
      fun p ↦ ⟨prodFinsupp p.2.val p.1.val,
        by simpa only [Finset.coe_image] using prodFinsupp_mem_standardSimplex p.2 p.1⟩
    have hg : Continuous g := continuous_induced_rng.mpr (continuous_pi fun ⟨a, b⟩ ↦ by
      have hx' : Continuous (fun x : StandardSimplex σ.val ↦ (x.val : α → ℝ)) :=
          continuous_induced_dom
      have hy' : Continuous (fun y : StandardSimplex τ.val ↦ (y.val : β → ℝ)) :=
          continuous_induced_dom
      exact ((((continuous_apply a).comp hx').comp continuous_snd).mul
        (((continuous_apply b).comp hy').comp continuous_fst)).congr fun _ ↦ rfl)
    exact ((continuous_faceInclusion (K.categoricalProd L)
      ⟨σ.val ×ˢ τ.val, product_mem_categoricalProd σ.property τ.property⟩).comp hg).congr fun p ↦
      Subtype.ext (by simp [g, faceInclusion_val])

@[simp] theorem prodSectionMap_apply_val (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) (hK : K.faces.Finite)
    (x : Realization K) (y : Realization L) (a : α) (b : β) :
    (prodSectionMap K L hK (x, y) : (α × β) →₀ ℝ) (a, b) = x.val a * y.val b := by
  simp only [prodSectionMap, ContinuousMap.coe_mk, prodFinsupp, Finsupp.onFinset_apply]

@[simp] theorem support_prodSectionMap (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) (hK : K.faces.Finite)
    (x : Realization K) (y : Realization L) :
    (prodSectionMap K L hK (x, y)).val.support = x.val.support ×ˢ y.val.support :=
  prodFinsupp_support x.val y.val

private theorem sum_ite_mul_eq {ι κ : Type*} [DecidableEq ι] (x : ι →₀ ℝ) (y : κ →₀ ℝ)
    (hy : y.sum (fun _ r ↦ r) = 1) (a : ι) :
    (∑ a' ∈ x.support, ∑ b' ∈ y.support, if a = a' then x a' * y b' else 0) = x a := by
  trans ∑ a' ∈ x.support, if a = a' then x a' else 0
  · refine Finset.sum_congr rfl fun a' _ ↦ ?_
    split_ifs with ha
    · rw [← Finset.mul_sum, show ∑ b' ∈ y.support, y b' = 1 from hy, mul_one]
    · simp
  · rw [Finset.sum_ite_eq]; by_cases ha : a ∈ x.support
    · simp [ha]
    · simp only [ha, ↓reduceIte]; exact (Finsupp.notMem_support_iff.mp ha).symm

/-- `prodSectionMap` is a strict continuous right inverse to `prodProjMap`. -/
@[simp] theorem prodProjMap_comp_prodSectionMap (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) (hK : K.faces.Finite) :
    (prodProjMap K L).comp (prodSectionMap K L hK) =
      ContinuousMap.id (Realization K × Realization L) := by
  refine ContinuousMap.ext fun ⟨x, y⟩ ↦ Prod.ext (Subtype.ext <| Finsupp.ext fun a ↦ ?_)
    (Subtype.ext <| Finsupp.ext fun b ↦ ?_)
  · rw [ContinuousMap.comp_apply, ContinuousMap.id_apply, prodProjMap_apply_fst_val,
      Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, support_prodSectionMap, Finset.sum_product]
    simpa only [Finsupp.single_apply, prodSectionMap_apply_val] using
      sum_ite_mul_eq x.val y.val (Realization.sum_eq_one L y) a
  · rw [ContinuousMap.comp_apply, ContinuousMap.id_apply, prodProjMap_apply_snd_val,
      Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, support_prodSectionMap,
      Finset.sum_product_right]
    simpa only [Finsupp.single_apply, prodSectionMap_apply_val, mul_comm (x.val _)] using
      sum_ite_mul_eq y.val x.val (Realization.sum_eq_one K x) b

/-- The preimage of `openSimplicialNeighborhood Ω` under `prodSectionMap` is open in `|K| × |L|`. -/
theorem isOpen_preimage_openSimplicialNeighborhood (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) (hK : K.faces.Finite)
    (Ω : PreAbstractSimplicialComplex (α × β)) :
    IsOpen (prodSectionMap K L hK ⁻¹' (K.categoricalProd L).openSimplicialNeighborhood Ω) :=
  ((K.categoricalProd L).isOpen_openSimplicialNeighborhood Ω).preimage
    (prodSectionMap K L hK).continuous

/-- Points of `|K| × |L|` whose `prodSectionMap` support lies in `Ω` belong to the open preimage. -/
theorem setOf_support_mem_subset_preimage_openSimplicialNeighborhood
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) (hK : K.faces.Finite)
    (Ω : PreAbstractSimplicialComplex (α × β)) :
    {q : Realization K × Realization L | (prodSectionMap K L hK q).val.support ∈ Ω} ⊆
      prodSectionMap K L hK ⁻¹' (K.categoricalProd L).openSimplicialNeighborhood Ω :=
  fun _ hq ↦ (K.categoricalProd L).setOf_support_mem_subset_openSimplicialNeighborhood Ω hq

private theorem prodProjMap_comp_realizationMap_graph {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β}
    (ι : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (y : Realization L) :
    (prodProjMap K L).comp (SimplicialMap.realizationMap (L := K.categoricalProd L)
      (SimplicialMap.prodMk ι (SimplicialMap.id L.toPreAbstractSimplicialComplex))) y =
      (ι.realizationMap y, y) := by
  let g : SimplicialMap L.toPreAbstractSimplicialComplex
      (K.categoricalProd L).toPreAbstractSimplicialComplex :=
    SimplicialMap.prodMk ι (SimplicialMap.id L.toPreAbstractSimplicialComplex)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [ContinuousMap.comp_apply, prodProjMap_apply_fst_val, SimplicialMap.realizationMap_val g y,
      SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp]; rfl
  · rw [ContinuousMap.comp_apply, prodProjMap_apply_snd_val, SimplicialMap.realizationMap_val g y,
      ← Finsupp.mapDomain_comp, show Prod.snd ∘ ⇑g = _root_.id from funext fun _ ↦
        (congrArg Prod.snd (SimplicialMap.prodMk_apply _ _ _)).trans (SimplicialMap.id_apply _),
      Finsupp.mapDomain_id]

/-- Composing `prodProjMap K L` with `|(SimplicialMap.relDiag hLK)|` yields `y ↦ (|incl| y, y)`. -/
theorem prodProjMap_comp_realizationMap_relDiag {K L : AbstractSimplicialComplex α}
    (hLK : L ≤ K) (y : Realization L) :
    (prodProjMap K L).comp
        (SimplicialMap.realizationMap (L := K.categoricalProd L)
          (SimplicialMap.relDiag (show L.toPreAbstractSimplicialComplex ≤
            K.toPreAbstractSimplicialComplex from hLK))) y =
      (AbstractSimplicialComplex.realizationMap hLK y, y) := by
  rw [show SimplicialMap.relDiag (show L.toPreAbstractSimplicialComplex ≤
      K.toPreAbstractSimplicialComplex from hLK) = SimplicialMap.prodMk
        (SimplicialMap.inclusion hLK) (SimplicialMap.id L.toPreAbstractSimplicialComplex)
      from DFunLike.ext _ _ fun _ ↦ by simp,
    prodProjMap_comp_realizationMap_graph, SimplicialMap.realizationMap_inclusion]

/-- Open-neighborhood homotopy-section transfer for the graph of any simplicial map `ι : L → K`. -/
theorem openNeighborhood_hasHomotopySectionOn_graph {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} (hK : K.faces.Finite)
    (ι : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    {Ω : PreAbstractSimplicialComplex (α × β)}
    (hΩ : Ω ≤ (K.categoricalProd L).toPreAbstractSimplicialComplex)
    (s : SimplicialMap Ω.vertexComplex.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex)
    (hs : SameContiguityClass
      ((SimplicialMap.prodMk ι (SimplicialMap.id L.toPreAbstractSimplicialComplex)).comp s)
      (vertexComplexInclusion (K.categoricalProd L) hΩ)) :
    ((prodProjMap K L).comp
      (SimplicialMap.realizationMap (L := K.categoricalProd L)
        (SimplicialMap.prodMk ι
          (SimplicialMap.id L.toPreAbstractSimplicialComplex)))).HasHomotopySectionOn
      (prodSectionMap K L hK ⁻¹' (K.categoricalProd L).openSimplicialNeighborhood Ω) := by
  let P := K.categoricalProd L; let u := prodSectionMap K L hK; let v := prodProjMap K L
  let graphSimp : SimplicialMap L.toPreAbstractSimplicialComplex P.toPreAbstractSimplicialComplex :=
    SimplicialMap.prodMk ι (SimplicialMap.id L.toPreAbstractSimplicialComplex)
  let W : Set (Realization P) := P.openSimplicialNeighborhood Ω
  let U : Set (Realization K × Realization L) := u ⁻¹' W
  let uU : C(U, W) :=
    ⟨fun q ↦ ⟨u q.val, q.property⟩, (u.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let rW := P.openSimplicialNeighborhoodRetraction Ω
  let inclW := ContinuousMap.inclusion (P.setOf_support_mem_subset_openSimplicialNeighborhood Ω)
  let toΩ : C(U, Realization Ω.vertexComplex) :=
    (subcomplexPolyhedronHomeomorph hΩ).symm.toContinuousMap.comp (rW.comp uU)
  refine ⟨s.realizationMap.comp toΩ, ?_⟩
  have hstep1 : ((v.comp graphSimp.realizationMap).comp (s.realizationMap.comp toΩ)).Homotopic
      (v.comp ((vertexComplexInclusion P hΩ).realizationMap.comp toΩ)) := by
    rw [show (v.comp graphSimp.realizationMap).comp (s.realizationMap.comp toΩ) =
        v.comp ((graphSimp.comp s).realizationMap.comp toΩ) from by
      ext q <;> simp [ContinuousMap.comp_apply, SimplicialMap.realizationMap_comp]]
    exact (Homotopic.refl v).comp (hs.homotopic_realizationMap.comp (Homotopic.refl toΩ))
  have hstep2 : v.comp ((vertexComplexInclusion P hΩ).realizationMap.comp toΩ) =
      (v.comp (subtypeVal W)).comp ((inclW.comp rW).comp uU) :=
    ContinuousMap.ext fun q ↦ congrArg v (ContinuousMap.congr_fun
      (vertexComplexInclusion_realizationMap_comp_symm hΩ) (rW (uU q)))
  have hdef : (inclW.comp rW).Homotopic (ContinuousMap.id W) :=
    ⟨(P.openSimplicialNeighborhoodDeformation Ω).toHomotopy.symm⟩
  have hstep3 := (Homotopic.refl (v.comp (subtypeVal W))).comp (hdef.comp (Homotopic.refl uU))
  rw [show (v.comp (subtypeVal W)).comp ((ContinuousMap.id W).comp uU) = subtypeVal U from
    ContinuousMap.ext fun q ↦ ContinuousMap.congr_fun
      (prodProjMap_comp_prodSectionMap K L hK) q.val] at hstep3
  exact hstep1.trans (hstep2 ▸ hstep3)

/-- **Open-neighborhood simplicial-to-continuous homotopy section transfer**: for `L ≤ K` with
`K.faces.Finite` and `Ω ≤ K ∏ L` admitting a simplicial homotopy section of `relDiag hLK`,
`prodSectionMap⁻¹((K ∏ L).openSimplicialNeighborhood Ω)` admits a continuous homotopy section of
the realized relative diagonal. -/
theorem openNeighborhood_hasHomotopySectionOn_relativeDiag {K L : AbstractSimplicialComplex α}
    (hLK : L ≤ K) (hK : K.faces.Finite) {Ω : PreAbstractSimplicialComplex (α × α)}
    (hΩ : Ω ≤ (K.categoricalProd L).toPreAbstractSimplicialComplex)
    (s : SimplicialMap Ω.vertexComplex.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex)
    (hs : SameContiguityClass
      ((SimplicialMap.relDiag
        (show L.toPreAbstractSimplicialComplex ≤
          K.toPreAbstractSimplicialComplex from hLK)).comp s)
      (vertexComplexInclusion (K.categoricalProd L) hΩ)) :
    ((prodProjMap K L).comp
      (SimplicialMap.realizationMap (L := K.categoricalProd L)
        (SimplicialMap.relDiag
          (show L.toPreAbstractSimplicialComplex ≤
            K.toPreAbstractSimplicialComplex from hLK)))).HasHomotopySectionOn
      (prodSectionMap K L hK ⁻¹' (K.categoricalProd L).openSimplicialNeighborhood Ω) :=
  openNeighborhood_hasHomotopySectionOn_graph hK (SimplicialMap.inclusion hLK) hΩ s hs

/-- Any cover of `K ∏ L` by `n + 1` subcomplexes admitting simplicial homotopy sections of the
graph of an embedding simplicial map `ι : L → K` bounds `TC(|K|, range |ι|) ≤ n`. -/
theorem relativeTopologicalComplexity_le_of_simplicialCover_embedding
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} (hK : K.faces.Finite)
    (ι : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (hι : Topology.IsEmbedding ι.realizationMap) {n : ℕ}
    (Ω : Fin (n + 1) → PreAbstractSimplicialComplex (α × β))
    (hΩ : ∀ i, Ω i ≤ (K.categoricalProd L).toPreAbstractSimplicialComplex)
    (hcov : ∀ σ ∈ K.categoricalProd L, ∃ i, σ ∈ Ω i)
    (hsec : ∀ i, ∃ s : SimplicialMap (Ω i).vertexComplex.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex,
      SameContiguityClass
        ((SimplicialMap.prodMk ι (SimplicialMap.id L.toPreAbstractSimplicialComplex)).comp s)
        (vertexComplexInclusion (K.categoricalProd L) (hΩ i))) :
    TauCeti.relativeTopologicalComplexity (Realization K) (Set.range ι.realizationMap) ≤ n := by
  let graphSimp : SimplicialMap L.toPreAbstractSimplicialComplex
      (K.categoricalProd L).toPreAbstractSimplicialComplex :=
    SimplicialMap.prodMk ι (SimplicialMap.id L.toPreAbstractSimplicialComplex)
  let Δ := (prodProjMap K L).comp graphSimp.realizationMap
  let eL : Realization L ≃ₜ Set.range ι.realizationMap := hι.toHomeomorph
  let eB : Realization K × Realization L ≃ₜ Realization K × Set.range ι.realizationMap :=
    (Homeomorph.refl (Realization K)).prodCongr eL
  have hsq : (eB.toHomotopyEquiv.toFun.comp Δ).Homotopic
      ((TauCeti.relativeDiag (Realization K) (Set.range ι.realizationMap)).comp
        eL.toHomotopyEquiv.toFun) := by
    rw [show eB.toHomotopyEquiv.toFun.comp Δ =
        (TauCeti.relativeDiag (Realization K) (Set.range ι.realizationMap)).comp
          eL.toHomotopyEquiv.toFun from ContinuousMap.ext fun y ↦ by
      have hgy := prodProjMap_comp_realizationMap_graph ι y
      refine Prod.ext ?_ (Subtype.ext ?_)
      · change (Δ y).1 = (eL y : Realization K)
        rw [show (Δ y).1 = ι.realizationMap y from congrArg Prod.fst hgy]
        exact (Topology.IsEmbedding.toHomeomorph_apply_coe hι y).symm
      · change (eL (Δ y).2 : Realization K) = (eL y : Realization K)
        rw [show (Δ y).2 = y from congrArg Prod.snd hgy]]
  rw [TauCeti.relativeTopologicalComplexity_eq_sectionalCategory_relativeDiag,
    ← TauCeti.sectionalCategory_eq_of_homotopyEquiv eL.toHomotopyEquiv eB.toHomotopyEquiv hsq,
    TauCeti.sectionalCategory_le_iff]
  have hcov_open : TauCeti.SectionalCover Δ Set.univ (n + 1) :=
    { opens := fun i ↦ ⟨_, isOpen_preimage_openSimplicialNeighborhood K L hK (Ω i)⟩
      subset_iUnion := fun q _ ↦ by
        obtain ⟨i, hi⟩ := hcov _ (support_mem (K.categoricalProd L) (prodSectionMap K L hK q))
        exact Set.mem_iUnion.mpr ⟨i,
          setOf_support_mem_subset_preimage_openSimplicialNeighborhood K L hK (Ω i) hi⟩
      hasHomotopySection := fun i ↦ by
        obtain ⟨s, hs⟩ := hsec i
        exact openNeighborhood_hasHomotopySectionOn_graph hK ι (hΩ i) s hs }
  simpa [Nat.cast_add] using hcov_open.sectionalCategoryCount_le

/-- **Simplicial-to-topological relative TC upper bound (abstract complexes)**: if `L ≤ K` with
`K.faces.Finite` and `K ∏ L` is covered by `n + 1` subcomplexes admitting simplicial homotopy
sections of `relDiag hLK`, then `TC(|K|, range |incl|) ≤ n`. -/
theorem relativeTopologicalComplexity_le_of_simplicialCover {K L : AbstractSimplicialComplex α}
    (hLK : L ≤ K) (hK : K.faces.Finite) {n : ℕ}
    (Ω : Fin (n + 1) → PreAbstractSimplicialComplex (α × α))
    (hΩ : ∀ i, Ω i ≤ (K.categoricalProd L).toPreAbstractSimplicialComplex)
    (hcov : ∀ σ ∈ K.categoricalProd L, ∃ i, σ ∈ Ω i)
    (hsec : ∀ i, ∃ s : SimplicialMap (Ω i).vertexComplex.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex,
      SameContiguityClass
        ((SimplicialMap.relDiag
          (show L.toPreAbstractSimplicialComplex ≤
            K.toPreAbstractSimplicialComplex from hLK)).comp s)
        (vertexComplexInclusion (K.categoricalProd L) (hΩ i))) :
    TauCeti.relativeTopologicalComplexity (Realization K)
      (Set.range (AbstractSimplicialComplex.realizationMap hLK)) ≤ n := by
  have h := (isClosedEmbedding_realizationMap hLK).isEmbedding
  rw [← SimplicialMap.realizationMap_inclusion hLK] at h ⊢
  exact relativeTopologicalComplexity_le_of_simplicialCover_embedding hK _ h Ω hΩ hcov hsec

end CategoricalProdRealization
end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex
section PrecomplexRelativeTC

open AbstractSimplicialComplex

variable {α : Type*} [DecidableEq α]

/-- **Simplicial-to-topological relative TC upper bound (precomplexes)**: for `L ≤ K` with
`K.IsFinite`, if `K.categoricalProd L` is covered by `n + 1` subcomplexes `Ω i` each admitting a
simplicial homotopy section `s : SimplicialMap (Ω i) L` of `relDiag hLK`, then
`TC(|K.vertexComplex|, range |(inclusion hLK).onVertexComplex|) ≤ n`. -/
theorem relativeTopologicalComplexity_le_of_simplicialCover {K L : PreAbstractSimplicialComplex α}
    (hLK : L ≤ K) (hK : K.IsFinite) {n : ℕ}
    (Ω : Fin (n + 1) → PreAbstractSimplicialComplex (α × α))
    (hΩ : ∀ i, Ω i ≤ K.categoricalProd L)
    (hcov : ∀ σ ∈ K.categoricalProd L, ∃ i, σ ∈ Ω i)
    (hsec : ∀ i, ∃ s : SimplicialMap (Ω i) L,
      SameContiguityClass ((SimplicialMap.relDiag hLK).comp s) (SimplicialMap.inclusion (hΩ i))) :
    TauCeti.relativeTopologicalComplexity (Realization K.vertexComplex)
      (Set.range (SimplicialMap.inclusion hLK).onVertexComplex.realizationMap) ≤ n := by
  let π : K.vertices × L.vertices → α × α := Prod.map Subtype.val Subtype.val
  let ι := (SimplicialMap.inclusion hLK).onVertexComplex
  let Kv := K.vertexComplex.toPreAbstractSimplicialComplex
  let Lv := L.vertexComplex.toPreAbstractSimplicialComplex
  have : CompactSpace (Realization L.vertexComplex) :=
    L.vertexComplex.compactSpace_realization_of_finite_faces
      (vertexComplex_faces_finite (hK.mono hLK))
  have hinj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (by
    simpa only [ι, SimplicialMap.onVertexComplex_apply, SimplicialMap.inclusion_apply] using
      congrArg (Subtype.val : K.vertices → α) h)
  have hemb : Topology.IsEmbedding ι.realizationMap :=
    (ι.realizationMap.continuous.isClosedEmbedding
      ((SimplicialMap.realizationMap_injective_iff ι).mpr hinj)).isEmbedding
  let Ω' : Fin (n + 1) → PreAbstractSimplicialComplex (K.vertices × L.vertices) :=
    fun i ↦ (Ω i).comap π
  have hmem_iff (σ : Finset (K.vertices × L.vertices)) :
      σ ∈ K.vertexComplex.categoricalProd L.vertexComplex ↔ σ.image π ∈ K.categoricalProd L := by
    simp only [AbstractSimplicialComplex.mem_categoricalProd, mem_categoricalProd,
      mem_vertexComplex, π, Finset.image_image, Function.comp_def, Prod.map_fst, Prod.map_snd]
  have hΩ' : ∀ i, Ω' i ≤
      (K.vertexComplex.categoricalProd L.vertexComplex).toPreAbstractSimplicialComplex :=
    fun i σ hσ ↦ (hmem_iff σ).mpr (hΩ i hσ)
  have hcov' : ∀ σ ∈ K.vertexComplex.categoricalProd L.vertexComplex, ∃ i, σ ∈ Ω' i :=
    fun σ hσ ↦ hcov (σ.image π) ((hmem_iff σ).mp hσ)
  refine relativeTopologicalComplexity_le_of_simplicialCover_embedding
    (vertexComplex_faces_finite hK) ι hemb Ω' hΩ' hcov' fun i ↦ ?_
  obtain ⟨s, hs⟩ := hsec i
  have hvmem : ∀ v : (Ω' i).vertices, π v.val ∈ (Ω i).vertices := fun v ↦ by
    have hv : ({v.val} : Finset (K.vertices × L.vertices)).image π ∈ Ω i := v.property
    rwa [Finset.image_singleton] at hv
  let φ : SimplicialMap (Ω' i).vertexComplex.toPreAbstractSimplicialComplex
      (Ω i).vertexComplex.toPreAbstractSimplicialComplex :=
    { toFun := fun v ↦ ⟨π v.val, hvmem v⟩
      map_face' := fun σ hσ ↦ by
        change (σ.image fun v ↦ (⟨π v.val, hvmem v⟩ : (Ω i).vertices)).image Subtype.val ∈ Ω i
        have hσ' : (σ.image Subtype.val).image π ∈ Ω i := hσ
        simpa only [Finset.image_image, Function.comp_def] using hσ' }
  refine ⟨s.onVertexComplex.comp φ, ?_⟩
  have hfst : SameContiguityClass ((SimplicialMap.inclusion hLK).comp s)
      ((SimplicialMap.fst K L).comp (SimplicialMap.inclusion (hΩ i))) := by
    simpa [← SimplicialMap.comp_assoc] using hs.comp_left (SimplicialMap.fst K L)
  have hsnd : SameContiguityClass s
      ((SimplicialMap.snd K L).comp (SimplicialMap.inclusion (hΩ i))) := by
    simpa [← SimplicialMap.comp_assoc] using hs.comp_left (SimplicialMap.snd K L)
  let inc : SimplicialMap (Ω' i).vertexComplex.toPreAbstractSimplicialComplex
      (Kv.categoricalProd Lv) :=
    vertexComplexInclusion (K.vertexComplex.categoricalProd L.vertexComplex) (hΩ' i)
  change SameContiguityClass
    ((SimplicialMap.prodMk ι (SimplicialMap.id Lv)).comp (s.onVertexComplex.comp φ)) inc
  refine sameContiguityClass_to_categoricalProd_iff.mpr ⟨?_, ?_⟩
  · rw [show (SimplicialMap.fst Kv Lv).comp ((SimplicialMap.prodMk ι (SimplicialMap.id Lv)).comp
        (s.onVertexComplex.comp φ)) = ((SimplicialMap.inclusion hLK).comp s).onVertexComplex.comp φ
      from DFunLike.ext _ _ fun _ ↦ by simp [ι],
      show (SimplicialMap.fst Kv Lv).comp inc =
        ((SimplicialMap.fst K L).comp (SimplicialMap.inclusion (hΩ i))).onVertexComplex.comp φ
      from DFunLike.ext _ _ fun _ ↦ Subtype.ext <| by
        rw [SimplicialMap.comp_apply, SimplicialMap.fst_apply]; simp [inc, φ, π]; rfl]
    exact hfst.onVertexComplex.comp_right φ
  · rw [show (SimplicialMap.snd Kv Lv).comp ((SimplicialMap.prodMk ι (SimplicialMap.id Lv)).comp
        (s.onVertexComplex.comp φ)) = s.onVertexComplex.comp φ
      from DFunLike.ext _ _ fun _ ↦ by simp,
      show (SimplicialMap.snd Kv Lv).comp inc =
        ((SimplicialMap.snd K L).comp (SimplicialMap.inclusion (hΩ i))).onVertexComplex.comp φ
      from DFunLike.ext _ _ fun _ ↦ Subtype.ext <| by
        rw [SimplicialMap.comp_apply, SimplicialMap.snd_apply]; simp [inc, φ, π]; rfl]
    exact hsnd.onVertexComplex.comp_right φ

end PrecomplexRelativeTC
end PreAbstractSimplicialComplex

/-! ### 4. Non-Vacuity Witnesses -/

namespace AbstractSimplicialComplex
section Witnesses

/-- The realization of the full `1`-simplex on `Fin 2` is nontrivial. -/
theorem nontrivial_realization_top_fin_two :
    Nontrivial (Realization (⊤ : AbstractSimplicialComplex (Fin 2))) :=
  ⟨⟨vertex _ 0, vertex _ 1, fun h ↦ absurd (vertex_injective _ h) (by decide)⟩⟩

/-- Non-vacuity witness: the weak geometric realization of the full `1`-simplex on `Fin 2` is
contractible via strong collapsibility. -/
theorem contractibleSpace_realization_top_fin_two :
    ContractibleSpace (Realization (⊤ : AbstractSimplicialComplex (Fin 2))) := by
  have heq : (⊤ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin 2)) :=
    SetLike.ext fun _ ↦ by
      rw [mem_toPreAbstractSimplicialComplex, TauCeti.AbstractSimplicialComplex.mem_top_iff,
        PreAbstractSimplicialComplex.mem_simplex]; simp
  exact (heq ▸ PreAbstractSimplicialComplex.isStronglyCollapsible_simplex_univ_fin_two
    : (⊤ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex.IsStronglyCollapsible)
    |>.contractibleSpace_realization

/-- Non-vacuity witness (precomplex form): the weak geometric realization of
`(simplex univ).vertexComplex` on `Fin 2` is contractible via strong collapsibility. -/
theorem contractibleSpace_realization_vertexComplex_simplex_fin_two :
    ContractibleSpace (Realization
      (PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin 2))).vertexComplex) :=
  PreAbstractSimplicialComplex.isStronglyCollapsible_simplex_univ_fin_two
    |>.contractibleSpace_realization_vertexComplex

/-- Separation witness: the realization of the discrete two-point complex `⊥` on `Fin 2` is
nontrivial and not contractible. -/
theorem not_contractibleSpace_realization_bot_fin_two :
    ¬ ContractibleSpace (Realization (⊥ : AbstractSimplicialComplex (Fin 2))) := fun _ ↦ by
  have h01 : realizationBotHomeomorph (vertex (⊥ : AbstractSimplicialComplex (Fin 2)) (0 : Fin 2)) =
      realizationBotHomeomorph (vertex (⊥ : AbstractSimplicialComplex (Fin 2)) (1 : Fin 2)) :=
    realizationBotHomeomorph.continuous.isConst_of_preconnectedSpace _ _
  simp at h01

end Witnesses
end AbstractSimplicialComplex
