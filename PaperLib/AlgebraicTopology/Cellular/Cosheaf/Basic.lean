/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.OneComplex.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Cellular Cosheaves on Simple Graphs, Boundary Maps, and Cosheaf Homology

This module develops cellular cosheaves over a simple graph `G : SimpleGraph V` with coefficients
in a commutative ring `R`, following Curry (2014, 2017), Cooperband--Ghrist--Hansen (2023), and
Kashiwara--Schapira (2006).

## Main definitions

* `PaperLib.SimpleGraph.CellularCosheaf`, `PaperLib.SimpleGraph.CellularCosheaf.Hom`,
  `PaperLib.SimpleGraph.CellularCosheaf.Iso`: cellular cosheaves, morphisms, and isomorphisms on
  `G`.
* `PaperLib.SimpleGraph.CellularCosheaf.Chain0`, `PaperLib.SimpleGraph.CellularCosheaf.Chain1`,
  `PaperLib.SimpleGraph.CellularCosheaf.edgeContribution`,
  `PaperLib.SimpleGraph.CellularCosheaf.boundary`, `PaperLib.SimpleGraph.CellularCosheaf.H1`,
  `PaperLib.SimpleGraph.CellularCosheaf.H0`: cosheaf chain spaces, boundary map, and zeroth/first
  homology.
* `PaperLib.SimpleGraph.CellularCosheaf.Hom.chain1Map`,
  `PaperLib.SimpleGraph.CellularCosheaf.Hom.chain0Map`,
  `PaperLib.SimpleGraph.CellularCosheaf.Hom.h1Map`,
  `PaperLib.SimpleGraph.CellularCosheaf.Hom.h0Map`,
  `PaperLib.SimpleGraph.CellularCosheaf.Iso.h1Equiv`,
  `PaperLib.SimpleGraph.CellularCosheaf.Iso.h0Equiv`: functoriality and isomorphism invariance on
  chains and homology.
* `PaperLib.SimpleGraph.constantCosheaf`, `PaperLib.SimpleGraph.constantCosheafH0Equiv`: constant
  cellular cosheaves and canonical zeroth-homology identification over connected graphs.

## Main results

* `PaperLib.SimpleGraph.CellularCosheaf.boundary_reverse`: orientation reversal negates the
  boundary map.
* `PaperLib.SimpleGraph.CellularCosheaf.Hom.boundary_comp_chain1Map`: chain-map naturality of
  cosheaf morphisms.
* `PaperLib.SimpleGraph.CellularCosheaf.finrank_chain0_add_finrank_h1`,
  `PaperLib.SimpleGraph.CellularCosheaf.eulerChar_chain_eq_homology`: cosheaf Euler characteristic
  identity over fields.
* `PaperLib.SimpleGraph.mem_range_boundary_constantCosheaf_iff`,
  `PaperLib.SimpleGraph.finrank_constantCosheafH0`,
  `PaperLib.SimpleGraph.finrank_constantCosheafH1_add`,
  `PaperLib.SimpleGraph.finrank_constantCosheafH1_eq_mul_cyclomaticNumber`: constant cosheaf
  homology and circuit-rank dimension formulas.

## References

* J. Curry, *Sheaves, Cosheaves and Applications*, PhD thesis, University of Pennsylvania (2014),
  DOI:10.48550/arXiv.1303.3255.
* J. Curry, *Dualities between cellular sheaves and cosheaves*, Journal of Pure and Applied
  Algebra (2017), DOI:10.1016/j.jpaa.2017.06.001.
* Z. Cooperband, R. Ghrist, J. Hansen, *A Cosheaf Theory of Reciprocal Figures: Planar and Higher
  Genus Graphic Statics* (2023), DOI:10.48550/arXiv.2311.12946.
* M. Kashiwara, P. Schapira, *Categories and Sheaves*, Springer-Verlag, Berlin (2006),
  DOI:10.1007/3-540-27950-4.
* Zoe Cooperband, Allan McRobie, Cameron Millar, Bernd Schulze, *Homology of Moment Frames*,
  arXiv:2404.07184 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

universe u v w

/-! ### Cellular Cosheaves and Morphisms -/

section Definitions

variable {V : Type u} (G : SimpleGraph V) (R : Type v) [CommRing R]

/-- A cellular cosheaf over a simple graph `G` with coefficients in `R`, consisting of `R`-module
stalks over every vertex and edge together with `R`-linear extension maps along every incidence
`v ∈ e.1`. -/
structure CellularCosheaf where
  /-- The stalk `R`-module assigned to each vertex `v : V`. -/
  vertexStalk : V → Type w
  /-- The stalk `R`-module assigned to each edge `e : G.edgeSet`. -/
  edgeStalk : G.edgeSet → Type w
  /-- Additive commutative group structure on each vertex stalk. -/
  instAddCommGroupVertex : ∀ v : V, AddCommGroup (vertexStalk v) := by infer_instance
  /-- `R`-module structure on each vertex stalk. -/
  instModuleVertex : ∀ v : V, Module R (vertexStalk v) := by infer_instance
  /-- Additive commutative group structure on each edge stalk. -/
  instAddCommGroupEdge : ∀ e : G.edgeSet, AddCommGroup (edgeStalk e) := by infer_instance
  /-- `R`-module structure on each edge stalk. -/
  instModuleEdge : ∀ e : G.edgeSet, Module R (edgeStalk e) := by infer_instance
  /-- The linear incidence extension map `K_{e ▷ v} : K_e →ₗ[R] K_v` for `v ∈ e.1`. -/
  extendMap : ∀ (e : G.edgeSet) (v : V), v ∈ e.val → edgeStalk e →ₗ[R] vertexStalk v

attribute [instance] CellularCosheaf.instAddCommGroupVertex CellularCosheaf.instModuleVertex
  CellularCosheaf.instAddCommGroupEdge CellularCosheaf.instModuleEdge

end Definitions

namespace CellularCosheaf

section Morphisms

variable {V : Type u} {G : SimpleGraph V} {R : Type v} [CommRing R]

/-- A morphism `φ : K → L` of cellular cosheaves over `(G, R)`, given by stalkwise `R`-linear maps
commuting with every incidence extension map. -/
@[ext]
structure Hom (K L : CellularCosheaf G R) where
  /-- Stalkwise linear map on edges `φ_e : K_e →ₗ[R] L_e`. -/
  onEdge : ∀ e : G.edgeSet, K.edgeStalk e →ₗ[R] L.edgeStalk e
  /-- Stalkwise linear map on vertices `φ_v : K_v →ₗ[R] L_v`. -/
  onVertex : ∀ v : V, K.vertexStalk v →ₗ[R] L.vertexStalk v
  /-- Compatibility with incidence extension maps: `L_{e ▷ v} ∘ φ_e = φ_v ∘ K_{e ▷ v}`. -/
  comm_extend : ∀ (e : G.edgeSet) (v : V) (hv : v ∈ e.val) (x : K.edgeStalk e),
    L.extendMap e v hv (onEdge e x) = onVertex v (K.extendMap e v hv x)

namespace Hom

/-- The identity morphism on a cellular cosheaf `K`. -/
def id (K : CellularCosheaf G R) : Hom K K where
  onEdge _ := LinearMap.id
  onVertex _ := LinearMap.id
  comm_extend _ _ _ _ := rfl

@[simp]
theorem id_onEdge (K : CellularCosheaf G R) (e : G.edgeSet) :
    (id K).onEdge e = LinearMap.id := by rfl

@[simp]
theorem id_onVertex (K : CellularCosheaf G R) (v : V) :
    (id K).onVertex v = LinearMap.id := by rfl

/-- Composition of cellular cosheaf morphisms. -/
def comp {K L M : CellularCosheaf G R} (ψ : Hom L M) (φ : Hom K L) : Hom K M where
  onEdge e := (ψ.onEdge e).comp (φ.onEdge e)
  onVertex v := (ψ.onVertex v).comp (φ.onVertex v)
  comm_extend e v hv x := by
    simp only [LinearMap.comp_apply, ψ.comm_extend, φ.comm_extend]

@[simp]
theorem comp_onEdge {K L M : CellularCosheaf G R} (ψ : Hom L M) (φ : Hom K L) (e : G.edgeSet) :
    (ψ.comp φ).onEdge e = (ψ.onEdge e).comp (φ.onEdge e) := by rfl

@[simp]
theorem comp_onVertex {K L M : CellularCosheaf G R} (ψ : Hom L M) (φ : Hom K L) (v : V) :
    (ψ.comp φ).onVertex v = (ψ.onVertex v).comp (φ.onVertex v) := by rfl

@[simp]
theorem comp_id {K L : CellularCosheaf G R} (φ : Hom K L) : φ.comp (id K) = φ := by
  ext <;> rfl

@[simp]
theorem id_comp {K L : CellularCosheaf G R} (φ : Hom K L) : (id L).comp φ = φ := by
  ext <;> rfl

theorem comp_assoc {K L M N : CellularCosheaf G R} (χ : Hom M N) (ψ : Hom L M) (φ : Hom K L) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by
  ext <;> rfl

end Hom

/-- An isomorphism `e : K ≃ L` of cellular cosheaves over `(G, R)`, consisting of stalkwise linear
equivalences commuting with every incidence extension map. -/
@[ext]
structure Iso (K L : CellularCosheaf G R) where
  /-- Stalkwise linear equivalence on edges `K_e ≃ₗ[R] L_e`. -/
  edgeEquiv : ∀ e : G.edgeSet, K.edgeStalk e ≃ₗ[R] L.edgeStalk e
  /-- Stalkwise linear equivalence on vertices `K_v ≃ₗ[R] L_v`. -/
  vertexEquiv : ∀ v : V, K.vertexStalk v ≃ₗ[R] L.vertexStalk v
  /-- Compatibility with incidence extension maps. -/
  comm_extend : ∀ (e : G.edgeSet) (v : V) (hv : v ∈ e.val) (x : K.edgeStalk e),
    L.extendMap e v hv (edgeEquiv e x) = vertexEquiv v (K.extendMap e v hv x)

namespace Iso

/-- Reflexivity isomorphism of a cellular cosheaf. -/
def refl (K : CellularCosheaf G R) : Iso K K where
  edgeEquiv _ := LinearEquiv.refl R _
  vertexEquiv _ := LinearEquiv.refl R _
  comm_extend _ _ _ _ := rfl

/-- Symmetry of cellular cosheaf isomorphisms. -/
def symm {K L : CellularCosheaf G R} (e : Iso K L) : Iso L K where
  edgeEquiv ed := (e.edgeEquiv ed).symm
  vertexEquiv v := (e.vertexEquiv v).symm
  comm_extend ed v hv y := by
    apply (e.vertexEquiv v).injective
    simp only [LinearEquiv.apply_symm_apply]
    rw [← e.comm_extend ed v hv ((e.edgeEquiv ed).symm y), LinearEquiv.apply_symm_apply]

/-- Transitivity of cellular cosheaf isomorphisms. -/
def trans {K L M : CellularCosheaf G R} (e₁ : Iso K L) (e₂ : Iso L M) : Iso K M where
  edgeEquiv ed := (e₁.edgeEquiv ed).trans (e₂.edgeEquiv ed)
  vertexEquiv v := (e₁.vertexEquiv v).trans (e₂.vertexEquiv v)
  comm_extend ed v hv x := by
    simp only [LinearEquiv.trans_apply, e₂.comm_extend, e₁.comm_extend]

/-- Forgetful morphism `K → L` underlying a cosheaf isomorphism. -/
def toHom {K L : CellularCosheaf G R} (e : Iso K L) : Hom K L where
  onEdge ed := (e.edgeEquiv ed).toLinearMap
  onVertex v := (e.vertexEquiv v).toLinearMap
  comm_extend := e.comm_extend

/-- Inverse morphism `L → K` underlying a cosheaf isomorphism. -/
def invHom {K L : CellularCosheaf G R} (e : Iso K L) : Hom L K :=
  e.symm.toHom

@[simp]
theorem invHom_comp_toHom {K L : CellularCosheaf G R} (e : Iso K L) :
    e.invHom.comp e.toHom = Hom.id K := by
  ext ed x
  · exact (e.edgeEquiv ed).symm_apply_apply x
  · exact (e.vertexEquiv ed).symm_apply_apply x

@[simp]
theorem toHom_comp_invHom {K L : CellularCosheaf G R} (e : Iso K L) :
    e.toHom.comp e.invHom = Hom.id L :=
  e.symm.invHom_comp_toHom

end Iso

end Morphisms

/-! ### Chains, Oriented Boundary Map, and Cosheaf Homology -/

section Homology

variable {V : Type u} {G : SimpleGraph V} {R : Type v} [CommRing R]

/-- The `0`-chain space `C_0(K) = ∏_{v ∈ V} K_v` of a cellular cosheaf `K`. -/
abbrev Chain0 (K : CellularCosheaf G R) : Type _ :=
  (v : V) → K.vertexStalk v

/-- The `1`-chain space `C_1(K) = ∏_{e ∈ E} K_e` of a cellular cosheaf `K`. -/
abbrev Chain1 (K : CellularCosheaf G R) : Type _ :=
  (e : G.edgeSet) → K.edgeStalk e

/-- The signed contribution of an element `x : K.edgeStalk e` on edge `e` to vertex `v` under
orientation `orient`: `+K_{e ▷ dst}(x)` at `orient.dst e`, `-K_{e ▷ src}(x)` at `orient.src e`,
and `0` elsewhere. -/
noncomputable def edgeContribution (K : CellularCosheaf G R) (orient : G.EdgeOrientation)
    (e : G.edgeSet) (x : K.edgeStalk e) (v : V) : K.vertexStalk v := by
  classical
  exact if hdst : v = orient.dst e then
    K.extendMap e v (hdst ▸ orient.dst_mem e) x
  else if hsrc : v = orient.src e then
    - K.extendMap e v (hsrc ▸ orient.src_mem e) x
  else
    0

theorem edgeContribution_def (K : CellularCosheaf G R) (orient : G.EdgeOrientation)
    (e : G.edgeSet) (x : K.edgeStalk e) (v : V) :
    K.edgeContribution orient e x v = by
      classical
      exact if hdst : v = orient.dst e then
        K.extendMap e v (hdst ▸ orient.dst_mem e) x
      else if hsrc : v = orient.src e then
        - K.extendMap e v (hsrc ▸ orient.src_mem e) x
      else
        0 := by
  classical
  rfl

@[simp]
theorem edgeContribution_zero (K : CellularCosheaf G R) (orient : G.EdgeOrientation)
    (e : G.edgeSet) (v : V) :
    K.edgeContribution orient e 0 v = 0 := by
  unfold edgeContribution
  split_ifs <;> simp

@[simp]
theorem edgeContribution_dst (K : CellularCosheaf G R) (orient : G.EdgeOrientation)
    (e : G.edgeSet) (x : K.edgeStalk e) :
    K.edgeContribution orient e x (orient.dst e) =
      K.extendMap e (orient.dst e) (orient.dst_mem e) x := by
  simp [edgeContribution]

@[simp]
theorem edgeContribution_src (K : CellularCosheaf G R) (orient : G.EdgeOrientation)
    (e : G.edgeSet) (x : K.edgeStalk e) :
    K.edgeContribution orient e x (orient.src e) =
      - K.extendMap e (orient.src e) (orient.src_mem e) x := by
  have hne : orient.src e ≠ orient.dst e := orient.src_ne_dst e
  simp [edgeContribution, hne]

@[simp]
theorem edgeContribution_of_notMem (K : CellularCosheaf G R) (orient : G.EdgeOrientation)
    {e : G.edgeSet} {v : V} (hv : v ∉ e.val) (x : K.edgeStalk e) :
    K.edgeContribution orient e x v = 0 := by
  have hdst : v ≠ orient.dst e := fun h ↦ hv (h ▸ orient.dst_mem e)
  have hsrc : v ≠ orient.src e := fun h ↦ hv (h ▸ orient.src_mem e)
  simp [edgeContribution, hdst, hsrc]

theorem edgeContribution_add (K : CellularCosheaf G R) (orient : G.EdgeOrientation)
    (e : G.edgeSet) (x y : K.edgeStalk e) (v : V) :
    K.edgeContribution orient e (x + y) v =
      K.edgeContribution orient e x v + K.edgeContribution orient e y v := by
  unfold edgeContribution
  split_ifs
  · exact map_add _ _ _
  · rw [map_add, neg_add]
  · exact (add_zero 0).symm

theorem edgeContribution_smul (K : CellularCosheaf G R) (orient : G.EdgeOrientation)
    (e : G.edgeSet) (r : R) (x : K.edgeStalk e) (v : V) :
    K.edgeContribution orient e (r • x) v = r • K.edgeContribution orient e x v := by
  unfold edgeContribution
  split_ifs
  · exact map_smul _ _ _
  · rw [map_smul, smul_neg]
  · exact (smul_zero r).symm

theorem edgeContribution_reverse (K : CellularCosheaf G R) (orient : G.EdgeOrientation)
    (e : G.edgeSet) (x : K.edgeStalk e) (v : V) :
    K.edgeContribution orient.reverse e x v = - K.edgeContribution orient e x v := by
  by_cases hdst : v = orient.dst e
  · subst hdst
    rw [edgeContribution_dst]
    exact edgeContribution_src K orient.reverse e x
  · by_cases hsrc : v = orient.src e
    · subst hsrc
      rw [edgeContribution_src, neg_neg]
      exact edgeContribution_dst K orient.reverse e x
    · have hv : v ∉ e.val := by
        rw [orient.mem_iff]
        push Not
        exact ⟨hsrc, hdst⟩
      rw [edgeContribution_of_notMem K orient.reverse hv,
        edgeContribution_of_notMem K orient hv, neg_zero]

theorem hom_edgeContribution {K L : CellularCosheaf G R} (φ : Hom K L)
    (orient : G.EdgeOrientation) (e : G.edgeSet) (x : K.edgeStalk e) (v : V) :
    L.edgeContribution orient e (φ.onEdge e x) v =
      φ.onVertex v (K.edgeContribution orient e x v) := by
  unfold edgeContribution
  split_ifs with hdst hsrc
  · exact φ.comm_extend e v (hdst ▸ orient.dst_mem e) x
  · rw [φ.comm_extend e v (hsrc ▸ orient.src_mem e) x, map_neg]
  · exact (map_zero (φ.onVertex v)).symm

/-- The chain map `φ_1 : C_1(K) →ₗ[R] C_1(L)` induced on `1`-chains by a cosheaf morphism `φ`. -/
def Hom.chain1Map {K L : CellularCosheaf G R} (φ : Hom K L) : K.Chain1 →ₗ[R] L.Chain1 where
  toFun w e := φ.onEdge e (w e)
  map_add' _ _ := by ext e; exact map_add _ _ _
  map_smul' _ _ := by ext e; exact map_smul _ _ _

/-- The chain map `φ_0 : C_0(K) →ₗ[R] C_0(L)` induced on `0`-chains by a cosheaf morphism `φ`. -/
def Hom.chain0Map {K L : CellularCosheaf G R} (φ : Hom K L) : K.Chain0 →ₗ[R] L.Chain0 where
  toFun f v := φ.onVertex v (f v)
  map_add' _ _ := by ext v; exact map_add _ _ _
  map_smul' _ _ := by ext v; exact map_smul _ _ _

@[simp]
theorem Hom.chain1Map_apply {K L : CellularCosheaf G R} (φ : Hom K L)
    (w : K.Chain1) (e : G.edgeSet) :
    φ.chain1Map w e = φ.onEdge e (w e) := by rfl

@[simp]
theorem Hom.chain0Map_apply {K L : CellularCosheaf G R} (φ : Hom K L)
    (f : K.Chain0) (v : V) :
    φ.chain0Map f v = φ.onVertex v (f v) := by rfl

/-- The linear equivalence `C_1(K) ≃ₗ[R] C_1(L)` induced by a cosheaf isomorphism. -/
def Iso.chain1Equiv {K L : CellularCosheaf G R} (e : Iso K L) : K.Chain1 ≃ₗ[R] L.Chain1 :=
  LinearEquiv.piCongrRight e.edgeEquiv

@[simp]
theorem Iso.chain1Equiv_apply {K L : CellularCosheaf G R} (e : Iso K L)
    (w : K.Chain1) (ed : G.edgeSet) :
    e.chain1Equiv w ed = e.edgeEquiv ed (w ed) := by rfl

/-- The linear equivalence `C_0(K) ≃ₗ[R] C_0(L)` induced by a cosheaf isomorphism. -/
def Iso.chain0Equiv {K L : CellularCosheaf G R} (e : Iso K L) : K.Chain0 ≃ₗ[R] L.Chain0 :=
  LinearEquiv.piCongrRight e.vertexEquiv

@[simp]
theorem Iso.chain0Equiv_apply {K L : CellularCosheaf G R} (e : Iso K L)
    (f : K.Chain0) (v : V) :
    e.chain0Equiv f v = e.vertexEquiv v (f v) := by rfl

section FiniteEdges

variable [Fintype G.edgeSet]

/-- The cosheaf boundary operator `∂_K : C_1(K) →ₗ[R] C_0(K)` induced by an edge orientation
`orient : G.EdgeOrientation`. -/
noncomputable def boundary (K : CellularCosheaf G R) (orient : G.EdgeOrientation) :
    K.Chain1 →ₗ[R] K.Chain0 where
  toFun w v := ∑ e : G.edgeSet, K.edgeContribution orient e (w e) v
  map_add' w₁ w₂ := by
    ext v
    simp [edgeContribution_add, Finset.sum_add_distrib]
  map_smul' r w := by
    ext v
    simp [edgeContribution_smul, Finset.smul_sum]

@[simp]
theorem boundary_apply (K : CellularCosheaf G R) (orient : G.EdgeOrientation)
    (w : K.Chain1) (v : V) :
    K.boundary orient w v = ∑ e : G.edgeSet, K.edgeContribution orient e (w e) v := by rfl

theorem boundary_single [DecidableEq G.edgeSet] (K : CellularCosheaf G R)
    (orient : G.EdgeOrientation) (e : G.edgeSet) (x : K.edgeStalk e) (v : V) :
    K.boundary orient (Pi.single e x) v = K.edgeContribution orient e x v := by
  rw [boundary_apply, Finset.sum_eq_single e]
  · simp
  · intro e' _ hne
    have h0 : Pi.single (M := K.edgeStalk) e x e' = 0 := Pi.single_eq_of_ne hne x
    rw [h0, edgeContribution_zero]
  · intro hmem
    exact (hmem (Finset.mem_univ e)).elim

theorem boundary_reverse (K : CellularCosheaf G R) (orient : G.EdgeOrientation) :
    K.boundary orient.reverse = - K.boundary orient := by
  ext w v
  simp [boundary_apply, edgeContribution_reverse, Finset.sum_neg_distrib]

/-- The first homology `H_1(K) = ker ∂_K ⊆ C_1(K)` of a cellular cosheaf `K`. -/
noncomputable def H1 (K : CellularCosheaf G R) (orient : G.EdgeOrientation) :
    Submodule R K.Chain1 :=
  LinearMap.ker (K.boundary orient)

/-- The zeroth homology `H_0(K) = C_0(K) ⧸ im ∂_K` of a cellular cosheaf `K`. -/
abbrev H0 (K : CellularCosheaf G R) (orient : G.EdgeOrientation) : Type _ :=
  K.Chain0 ⧸ LinearMap.range (K.boundary orient)

@[simp]
theorem mem_h1_iff (K : CellularCosheaf G R) (orient : G.EdgeOrientation) (w : K.Chain1) :
    w ∈ K.H1 orient ↔ K.boundary orient w = 0 :=
  LinearMap.mem_ker

theorem Hom.boundary_comp_chain1Map {K L : CellularCosheaf G R} (φ : Hom K L)
    (orient : G.EdgeOrientation) :
    (L.boundary orient).comp φ.chain1Map = φ.chain0Map.comp (K.boundary orient) := by
  ext w v
  simp [boundary_apply, hom_edgeContribution, map_sum]

/-- The induced map `φ_* : H_1(K) →ₗ[R] H_1(L)` on first cosheaf homology. -/
noncomputable def Hom.h1Map {K L : CellularCosheaf G R} (φ : Hom K L)
    (orient : G.EdgeOrientation) :
    K.H1 orient →ₗ[R] L.H1 orient where
  toFun w := ⟨φ.chain1Map w.val, by
    rw [L.mem_h1_iff]
    have hcomm := LinearMap.congr_fun (φ.boundary_comp_chain1Map orient) w.val
    simp only [LinearMap.comp_apply, (K.mem_h1_iff orient w.val).mp w.property, map_zero] at hcomm
    exact hcomm⟩
  map_add' w₁ w₂ := Subtype.ext (map_add φ.chain1Map w₁.val w₂.val)
  map_smul' r w := Subtype.ext (map_smul φ.chain1Map r w.val)

@[simp]
theorem Hom.coe_h1Map_apply {K L : CellularCosheaf G R} (φ : Hom K L)
    (orient : G.EdgeOrientation) (w : K.H1 orient) :
    ((φ.h1Map orient w : L.Chain1)) = φ.chain1Map w.val := by rfl

/-- The induced map `φ_* : H_0(K) →ₗ[R] H_0(L)` on zeroth cosheaf homology. -/
noncomputable def Hom.h0Map {K L : CellularCosheaf G R} (φ : Hom K L)
    (orient : G.EdgeOrientation) :
    K.H0 orient →ₗ[R] L.H0 orient :=
  Submodule.mapQ (LinearMap.range (K.boundary orient)) (LinearMap.range (L.boundary orient))
    φ.chain0Map <| by
      rintro _ ⟨w, rfl⟩
      refine ⟨φ.chain1Map w, ?_⟩
      exact LinearMap.congr_fun (φ.boundary_comp_chain1Map orient) w

@[simp]
theorem Hom.h0Map_mk {K L : CellularCosheaf G R} (φ : Hom K L)
    (orient : G.EdgeOrientation) (f : K.Chain0) :
    φ.h0Map orient (Submodule.Quotient.mk f) = Submodule.Quotient.mk (φ.chain0Map f) := by rfl

/-- The linear equivalence `H_1(K) ≃ₗ[R] H_1(L)` induced by a cosheaf isomorphism. -/
noncomputable def Iso.h1Equiv {K L : CellularCosheaf G R} (e : Iso K L)
    (orient : G.EdgeOrientation) :
    K.H1 orient ≃ₗ[R] L.H1 orient where
  toFun := e.toHom.h1Map orient
  invFun := e.invHom.h1Map orient
  left_inv w := Subtype.ext (funext fun ed ↦ (e.edgeEquiv ed).symm_apply_apply (w.val ed))
  right_inv w := Subtype.ext (funext fun ed ↦ (e.edgeEquiv ed).apply_symm_apply (w.val ed))
  map_add' := map_add _
  map_smul' := map_smul _

/-- The linear equivalence `H_0(K) ≃ₗ[R] H_0(L)` induced by a cosheaf isomorphism. -/
noncomputable def Iso.h0Equiv {K L : CellularCosheaf G R} (e : Iso K L)
    (orient : G.EdgeOrientation) :
    K.H0 orient ≃ₗ[R] L.H0 orient where
  toFun := e.toHom.h0Map orient
  invFun := e.invHom.h0Map orient
  left_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H f =>
      simp only [Hom.h0Map_mk]
      congr 1
      ext v
      exact (e.vertexEquiv v).symm_apply_apply (f v)
  right_inv y := by
    induction y using Submodule.Quotient.induction_on with
    | H g =>
      simp only [Hom.h0Map_mk]
      congr 1
      ext v
      exact (e.vertexEquiv v).apply_symm_apply (g v)
  map_add' := map_add _
  map_smul' := map_smul _

end FiniteEdges

/-! ### Euler Characteristic Identity over Fields -/

section EulerCharacteristic

variable {V : Type u} {G : SimpleGraph V} {F : Type v} [Field F]

theorem finrank_chain0 [Fintype V] (K : CellularCosheaf G F)
    [∀ v : V, Module.Finite F (K.vertexStalk v)] :
    Module.finrank F K.Chain0 = ∑ v : V, Module.finrank F (K.vertexStalk v) :=
  Module.finrank_pi_fintype F

theorem finrank_chain1 [Fintype G.edgeSet] (K : CellularCosheaf G F)
    [∀ e : G.edgeSet, Module.Finite F (K.edgeStalk e)] :
    Module.finrank F K.Chain1 = ∑ e : G.edgeSet, Module.finrank F (K.edgeStalk e) :=
  Module.finrank_pi_fintype F

/-- Rank-nullity dimension identity relating chains and homology of a cellular cosheaf:
`dim C_0(K) + dim H_1(K) = dim C_1(K) + dim H_0(K)`. -/
theorem finrank_chain0_add_finrank_h1 [Finite V] [Fintype G.edgeSet]
    (K : CellularCosheaf G F) [∀ v : V, Module.Finite F (K.vertexStalk v)]
    [∀ e : G.edgeSet, Module.Finite F (K.edgeStalk e)] (orient : G.EdgeOrientation) :
    Module.finrank F K.Chain0 + Module.finrank F (K.H1 orient) =
      Module.finrank F K.Chain1 + Module.finrank F (K.H0 orient) := by
  have : Fintype V := Fintype.ofFinite V
  have h1 := LinearMap.finrank_range_add_finrank_ker (K.boundary orient)
  have h0 := Submodule.finrank_quotient_add_finrank (LinearMap.range (K.boundary orient))
  change Module.finrank F (LinearMap.range (K.boundary orient)) +
      Module.finrank F (K.H1 orient) = Module.finrank F K.Chain1 at h1
  change Module.finrank F (K.H0 orient) +
      Module.finrank F (LinearMap.range (K.boundary orient)) = Module.finrank F K.Chain0 at h0
  omega

/-- Euler characteristic identity for cellular cosheaves:
`dim C_0(K) - dim C_1(K) = dim H_0(K) - dim H_1(K)` in `ℤ`. -/
theorem eulerChar_chain_eq_homology [Finite V] [Fintype G.edgeSet]
    (K : CellularCosheaf G F) [∀ v : V, Module.Finite F (K.vertexStalk v)]
    [∀ e : G.edgeSet, Module.Finite F (K.edgeStalk e)] (orient : G.EdgeOrientation) :
    (Module.finrank F K.Chain0 : ℤ) - (Module.finrank F K.Chain1 : ℤ) =
      (Module.finrank F (K.H0 orient) : ℤ) - (Module.finrank F (K.H1 orient) : ℤ) := by
  have h := K.finrank_chain0_add_finrank_h1 orient
  omega

end EulerCharacteristic

end Homology

end CellularCosheaf

/-! ### Constant Cosheaf and Circuit Rank Formula -/

section ConstantCosheaf

variable {V : Type u} (G : SimpleGraph V) (R : Type v) [CommRing R]
  (W : Type w) [AddCommGroup W] [Module R W]

/-- The constant cellular cosheaf `W̄` over `(G, R)` with stalk `W` at every vertex and edge and
identity extension maps along every incidence. -/
abbrev constantCosheaf : CellularCosheaf G R where
  vertexStalk _ := W
  edgeStalk _ := W
  extendMap _ _ _ := LinearMap.id

@[simp]
theorem constantCosheaf_vertexStalk (v : V) :
    (constantCosheaf G R W).vertexStalk v = W := rfl

@[simp]
theorem constantCosheaf_edgeStalk (e : G.edgeSet) :
    (constantCosheaf G R W).edgeStalk e = W := rfl

@[simp]
theorem constantCosheaf_extendMap (e : G.edgeSet) (v : V) (hv : v ∈ e.val) (x : W) :
    (constantCosheaf G R W).extendMap e v hv x = x := rfl

section ConstantHomology

variable {G R W} [Fintype G.edgeSet]

theorem sum_boundary_constantCosheaf [Fintype V] (orient : G.EdgeOrientation)
    (w : (constantCosheaf G R W).Chain1) :
    ∑ v : V, (constantCosheaf G R W).boundary orient w v = 0 := by
  classical
  simp only [CellularCosheaf.boundary_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have hne : orient.src e ≠ orient.dst e := orient.src_ne_dst e
  have hsum : ∑ v : V, (constantCosheaf G R W).edgeContribution orient e (w e) v =
      (constantCosheaf G R W).edgeContribution orient e (w e) (orient.dst e) +
        (constantCosheaf G R W).edgeContribution orient e (w e) (orient.src e) := by
    rw [← Finset.sum_subset (Finset.subset_univ {orient.dst e, orient.src e})]
    · rw [Finset.sum_pair hne.symm]
    · intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      apply CellularCosheaf.edgeContribution_of_notMem
      rw [orient.mem_iff]
      tauto
  rw [hsum, CellularCosheaf.edgeContribution_dst, CellularCosheaf.edgeContribution_src]
  simp

private lemma single_sub_single_mem_range_constantCosheaf [DecidableEq V]
    (orient : G.EdgeOrientation) {u v : V} (p : G.Walk u v) (x : W) :
    (fun z : V ↦ if z = v then x else 0) - (fun z : V ↦ if z = u then x else 0) ∈
      LinearMap.range ((constantCosheaf G R W).boundary orient) := by
  induction p with
  | nil =>
    rw [sub_self]
    exact Submodule.zero_mem _
  | @cons a b c hadj q ih =>
    have hsplit : (fun z : V ↦ if z = c then x else 0) - (fun z : V ↦ if z = a then x else 0) =
        ((fun z : V ↦ if z = c then x else 0) - (fun z : V ↦ if z = b then x else 0)) +
          ((fun z : V ↦ if z = b then x else 0) - (fun z : V ↦ if z = a then x else 0)) := by
      ext z; simp [sub_add_sub_cancel]
    rw [hsplit]
    refine Submodule.add_mem _ ih ?_
    let e : G.edgeSet := ⟨s(a, b), hadj⟩
    have ha_mem : a ∈ e.val := Sym2.mem_mk_left a b
    have hb_mem : b ∈ e.val := Sym2.mem_mk_right a b
    have hcases : (orient.src e = a ∧ orient.dst e = b) ∨
        (orient.src e = b ∧ orient.dst e = a) := by
      have hmk := orient.mk_eq e
      change s(orient.src e, orient.dst e) = s(a, b) at hmk
      exact Sym2.eq_iff.mp hmk
    rcases hcases with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
    · refine ⟨Pi.single e x, ?_⟩
      ext z
      rw [CellularCosheaf.boundary_single]
      by_cases hzb : z = b
      · subst hzb
        have hba : z ≠ a := hadj.ne'
        rw [← hdst, CellularCosheaf.edgeContribution_dst]
        simp [hdst, hba]
      · by_cases hza : z = a
        · subst hza
          rw [← hsrc, CellularCosheaf.edgeContribution_src]
          simp [hsrc, hzb]
        · have hz : z ∉ e.val := by
            rw [orient.mem_iff, hsrc, hdst]
            tauto
          simp [CellularCosheaf.edgeContribution_of_notMem _ _ hz, hzb, hza]
    · refine ⟨Pi.single e (-x), ?_⟩
      ext z
      rw [CellularCosheaf.boundary_single]
      by_cases hzb : z = b
      · subst hzb
        have hba : z ≠ a := hadj.ne'
        rw [← hsrc, CellularCosheaf.edgeContribution_src]
        simp [hsrc, hba]
      · by_cases hza : z = a
        · subst hza
          rw [← hdst, CellularCosheaf.edgeContribution_dst]
          simp [hdst, hzb]
        · have hz : z ∉ e.val := by
            rw [orient.mem_iff, hsrc, hdst]
            tauto
          simp [CellularCosheaf.edgeContribution_of_notMem _ _ hz, hzb, hza]

/-- Over a connected finite graph `G`, a `0`-chain `f : V → W` of the constant cosheaf `W̄` lies
in the image of `∂_{W̄}` if and only if `∑ v, f v = 0`. -/
theorem mem_range_boundary_constantCosheaf_iff [Fintype V] (hconn : G.Connected)
    (orient : G.EdgeOrientation) (f : (constantCosheaf G R W).Chain0) :
    f ∈ LinearMap.range ((constantCosheaf G R W).boundary orient) ↔ ∑ v : V, f v = 0 := by
  classical
  constructor
  · rintro ⟨w, rfl⟩
    exact sum_boundary_constantCosheaf orient w
  · intro hsum
    rcases hconn.nonempty with ⟨v₀⟩
    have hdecomp : f = ∑ v : V, ((fun z : V ↦ if z = v then f v else 0) -
        (fun z : V ↦ if z = v₀ then f v else 0)) := by
      ext z
      rw [Finset.sum_apply]
      simp [Finset.sum_sub_distrib, hsum]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun v _ ↦ ?_
    exact single_sub_single_mem_range_constantCosheaf orient (hconn.preconnected v₀ v).some (f v)

/-- For a nonempty connected finite graph `G`, `H_0(W̄) ≃ₗ[R] W` via summation over vertices. -/
noncomputable def constantCosheafH0Equiv [Fintype V] (hconn : G.Connected)
    (orient : G.EdgeOrientation) :
    (constantCosheaf G R W).H0 orient ≃ₗ[R] W :=
  let sumMap : (constantCosheaf G R W).Chain0 →ₗ[R] W :=
    { toFun := fun f ↦ ∑ v : V, f v
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun r f ↦ by
        change ∑ v : V, r • f v = r • ∑ v : V, f v
        exact Finset.smul_sum.symm }
  have hker : LinearMap.ker sumMap = LinearMap.range ((constantCosheaf G R W).boundary orient) := by
    ext f
    rw [LinearMap.mem_ker, mem_range_boundary_constantCosheaf_iff hconn orient]
    rfl
  (Submodule.quotEquivOfEq _ _ hker.symm).trans <|
    LinearMap.quotKerEquivOfSurjective sumMap fun x ↦ by
      classical
      rcases hconn.nonempty with ⟨v₀⟩
      refine ⟨fun v ↦ if v = v₀ then x else 0, ?_⟩
      dsimp [sumMap]
      simp

/-- Over a field `F`, `dim_F H_0(W̄) = dim_F W` for any connected finite graph `G`. -/
theorem finrank_constantCosheafH0 [Finite V] {F : Type v} [Field F] [Module F W]
    (hconn : G.Connected) (orient : G.EdgeOrientation) :
    Module.finrank F ((constantCosheaf G F W).H0 orient) = Module.finrank F W := by
  have : Fintype V := Fintype.ofFinite V
  exact (constantCosheafH0Equiv hconn orient).finrank_eq

/-- Over a field `F`, `dim_F H_1(W̄) + dim_F W * |V| = dim_F W * (|E| + 1)` for any connected
finite graph `G`. -/
theorem finrank_constantCosheafH1_add [Fintype V] {F : Type v} [Field F]
    [Module F W] [Module.Finite F W] (hconn : G.Connected) (orient : G.EdgeOrientation) :
    Module.finrank F ((constantCosheaf G F W).H1 orient) +
        Module.finrank F W * Fintype.card V =
      Module.finrank F W * (Fintype.card G.edgeSet + 1) := by
  have heuler := (constantCosheaf G F W).finrank_chain0_add_finrank_h1 orient
  rw [CellularCosheaf.finrank_chain0 (F := F), CellularCosheaf.finrank_chain1 (F := F),
    finrank_constantCosheafH0 hconn orient] at heuler
  simp only [constantCosheaf_vertexStalk, constantCosheaf_edgeStalk] at heuler
  have h1 : (∑ _v : V, Module.finrank F W) = Module.finrank F W * Fintype.card V := by
    simp [Finset.sum_const, Finset.card_univ, mul_comm]
  have h2 : (∑ _e : G.edgeSet, Module.finrank F W) =
      Module.finrank F W * Fintype.card G.edgeSet := by
    simp [Finset.sum_const, Finset.card_univ, mul_comm]
  have h3 : Module.finrank F W * (Fintype.card G.edgeSet + 1) =
      Module.finrank F W * Fintype.card G.edgeSet + Module.finrank F W :=
    Nat.mul_add_one _ _
  omega

/-- Over a field `F`, `dim_F H_1(W̄) = dim_F W * cyclomaticNumber(G)` for any connected finite
graph `G`. -/
theorem finrank_constantCosheafH1_eq_mul_cyclomaticNumber [Fintype V] {F : Type v} [Field F]
    [Module F W] [Module.Finite F W]
    (hconn : G.Connected) (orient : G.EdgeOrientation) :
    Module.finrank F ((constantCosheaf G F W).H1 orient) =
      Module.finrank F W * G.cyclomaticNumber := by
  have hadd := finrank_constantCosheafH1_add (G := G) (W := W) (F := F) hconn orient
  have hcyc : G.cyclomaticNumber + Fintype.card V = Fintype.card G.edgeSet + 1 := by
    have h1 := hconn.cyclomaticNumber_add_card_verts
    have h2 : G.edgeFinset.card = Fintype.card G.edgeSet := by
      rw [← Set.ncard_coe_finset, G.coe_edgeFinset, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    omega
  have hmul : Module.finrank F W * (G.cyclomaticNumber + Fintype.card V) =
      Module.finrank F W * (Fintype.card G.edgeSet + 1) := by rw [hcyc]
  rw [Nat.mul_add] at hmul
  omega

end ConstantHomology

end ConstantCosheaf

end PaperLib.SimpleGraph
