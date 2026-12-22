module

public import PaperLib.Combinatorics.CubicalComplex.ChainComplex.Basic
public import PaperLib.Combinatorics.SimpleGraph.FoldedGraph

import PaperLib.Combinatorics.CubicalComplex.ChainComplex.Acyclicity
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Antipodal Involution on Subcubes and Cubical Complexes, and Boundary Exactness

This module develops the coordinatewise antipodal involution on subcubes (`Subcube.antipode`) and
cubical complexes (`CubicalComplex.antipodeChainMap`), together with low-degree exactness of the
boundary complex `cubeBoundary (⊤ : Subcube ι) hc` of the full hypercube over finite index types
`ι`.

## Main declarations

- **Hypercube vertex antipode**: `SimpleGraph.indexedCubeAntipode`, extending
  `SimpleGraph.cubeAntipode` from `Fin n` to arbitrary coordinate index types `ι`, with
  involutivity, injectivity, and antitonicity.
- **Subcube antipode**: `Subcube.antipode`, `Subcube.antipodeOrderIso`, `Subcube.verts_antipode`,
  `Subcube.verts_antipode_fin`, `Subcube.freeSet_antipode`, `Subcube.dim_antipode`,
  `Subcube.antipode_facet`, `Subcube.lowerVertex_antipode`, `Subcube.upperVertex_antipode`,
  `Subcube.lowerVertex_le_of_mem_verts`, and `Subcube.le_upperVertex_of_mem_verts`.
- **Cubical chain antipode over `ZMod 2`**: `CubicalComplex.antipodeDimCell`,
  `CubicalComplex.antipodeChainMap`, `CubicalComplex.antipodeChainMap_comp_self`,
  `CubicalComplex.cubicalBoundary_comp_antipodeChainMap`,
  `CubicalComplex.augmentation_comp_antipodeChainMap`, and
  `CubicalComplex.cubeBoundary_top_antipode_mem`.
- **Low-degree exactness of `cubeBoundary ⊤ hc`**:
  `CubicalComplex.chainInclusion_cubeBoundary_top_bijective`,
  `CubicalComplex.range_augmentation_cubeBoundary_top_eq_top`,
  `CubicalComplex.range_cubicalBoundary_zero_cubeBoundary_top_eq_ker_augmentation`, and
  `CubicalComplex.ker_cubicalBoundary_cubeBoundary_top_eq_range`, together with `Fin 2` and `Fin 3`
  sharpness and nontriviality witnesses.

## References

* Hehui Wu, Ningyuan Yang, *A Chain-Level Borsuk--Ulam Obstruction Proof of Norine's
  Antipodal-Coloring Conjecture*, arXiv:2607.19276 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace SimpleGraph

section IndexedCubeAntipode

/-- Bitwise complement antipodal involution `x ↦ fun i ↦ !x i` on `ι → Bool` for an arbitrary
coordinate index type `ι`, generalizing `SimpleGraph.cubeAntipode`. -/
def indexedCubeAntipode {ι : Type*} (x : ι → Bool) : ι → Bool := fun i ↦ !x i

/-- Definitional expansion of `SimpleGraph.indexedCubeAntipode`. -/
lemma indexedCubeAntipode_def {ι : Type*} (x : ι → Bool) :
    indexedCubeAntipode x = fun i ↦ !x i := rfl

/-- Coordinatewise evaluation of `SimpleGraph.indexedCubeAntipode`. -/
@[simp, grind =]
theorem indexedCubeAntipode_apply {ι : Type*} (x : ι → Bool) (i : ι) :
    indexedCubeAntipode x i = !x i := rfl

/-- `SimpleGraph.indexedCubeAntipode` is an involution. -/
theorem indexedCubeAntipode_involutive (ι : Type*) :
    Function.Involutive (@indexedCubeAntipode ι) :=
  fun x ↦ funext fun i ↦ Bool.not_not (x i)

/-- Double application of `SimpleGraph.indexedCubeAntipode` is the identity. -/
@[simp]
theorem indexedCubeAntipode_indexedCubeAntipode {ι : Type*} (x : ι → Bool) :
    indexedCubeAntipode (indexedCubeAntipode x) = x :=
  indexedCubeAntipode_involutive ι x

/-- `SimpleGraph.indexedCubeAntipode` is injective. -/
theorem indexedCubeAntipode_injective {ι : Type*} :
    Function.Injective (@indexedCubeAntipode ι) :=
  (indexedCubeAntipode_involutive ι).injective

/-- Injectivity equivalence for `SimpleGraph.indexedCubeAntipode`. -/
@[simp]
theorem indexedCubeAntipode_inj {ι : Type*} {x y : ι → Bool} :
    indexedCubeAntipode x = indexedCubeAntipode y ↔ x = y :=
  indexedCubeAntipode_injective.eq_iff

/-- `SimpleGraph.indexedCubeAntipode` reverses the coordinatewise Boolean order on `ι → Bool`. -/
theorem indexedCubeAntipode_antitone {ι : Type*} :
    Antitone (@indexedCubeAntipode ι) := by
  intro x y hxy i
  have hi := hxy i
  rw [indexedCubeAntipode_apply, indexedCubeAntipode_apply]
  cases hx : x i <;> cases hy : y i <;> simp_all

/-- On `Fin n → Bool`, `SimpleGraph.indexedCubeAntipode` agrees definitionally with
`SimpleGraph.cubeAntipode`. -/
theorem indexedCubeAntipode_eq_cubeAntipode {n : ℕ} :
    (@indexedCubeAntipode (Fin n)) = cubeAntipode := rfl

/-- Evaluation of `SimpleGraph.indexedCubeAntipode` on `Fin n → Bool` simplifies to
`SimpleGraph.cubeAntipode`. -/
@[simp]
theorem indexedCubeAntipode_fin {n : ℕ} (x : Fin n → Bool) :
    indexedCubeAntipode x = cubeAntipode x := rfl

/-- `SimpleGraph.cubeAntipode` reverses the coordinatewise Boolean order on `Fin n → Bool`. -/
theorem cubeAntipode_antitone {n : ℕ} : Antitone (@cubeAntipode n) :=
  indexedCubeAntipode_antitone

end IndexedCubeAntipode

end SimpleGraph

namespace Subcube

section Antipode

variable {ι : Type*}

/-- Antipodal reflection `c.antipode` of a subcube `c`, flipping each fixed Boolean coordinate via
`not` while keeping free coordinates `none` unchanged. -/
def antipode (c : Subcube ι) : Subcube ι := ⟨fun i ↦ (c i).map not⟩

/-- Definitional expansion of `Subcube.antipode`. -/
lemma antipode_def (c : Subcube ι) : c.antipode = ⟨fun i ↦ (c i).map not⟩ := rfl

/-- Coordinatewise evaluation of `Subcube.antipode`. -/
@[simp, grind =]
theorem antipode_apply (c : Subcube ι) (i : ι) : c.antipode i = (c i).map not := rfl

/-- `Subcube.antipode` is an involution on `Subcube ι`. -/
theorem antipode_involutive (ι : Type*) : Function.Involutive (@antipode ι) := by
  intro c
  ext i
  rw [antipode_apply, antipode_apply, Option.map_map]
  cases c i with
  | none => rfl
  | some b => simp

/-- Applying `Subcube.antipode` twice recovers the original subcube. -/
@[simp]
theorem antipode_antipode (c : Subcube ι) : c.antipode.antipode = c :=
  antipode_involutive ι c

/-- `Subcube.antipode` is injective. -/
theorem antipode_injective : Function.Injective (@antipode ι) :=
  (antipode_involutive ι).injective

/-- Injectivity equivalence for `Subcube.antipode`. -/
@[simp]
theorem antipode_inj {c₁ c₂ : Subcube ι} : c₁.antipode = c₂.antipode ↔ c₁ = c₂ :=
  antipode_injective.eq_iff

/-- The ambient hypercube `⊤ : Subcube ι` is fixed by `Subcube.antipode`. -/
@[simp]
theorem antipode_top : (⊤ : Subcube ι).antipode = ⊤ := by
  ext i
  simp

/-- `Subcube.antipode` acts on `0`-dimensional vertex subcubes via
`SimpleGraph.indexedCubeAntipode`. -/
@[simp]
theorem antipode_vertex (x : ι → Bool) :
    (vertex x).antipode = vertex (SimpleGraph.indexedCubeAntipode x) := by
  ext i
  simp

/-- Specialization of `Subcube.antipode_vertex` to `Fin n` using `SimpleGraph.cubeAntipode`. -/
theorem antipode_vertex_fin {n : ℕ} (x : Fin n → Bool) :
    (vertex x).antipode = vertex (SimpleGraph.cubeAntipode x) :=
  antipode_vertex x

/-- Membership in `c.antipode.verts` is equivalent to membership of the antipodal vertex in
`c.verts`. -/
theorem mem_verts_antipode_iff {c : Subcube ι} {x : ι → Bool} :
    x ∈ c.antipode.verts ↔ SimpleGraph.indexedCubeAntipode x ∈ c.verts := by
  simp only [mem_verts_iff, antipode_apply, SimpleGraph.indexedCubeAntipode_apply]
  constructor
  · intro hx i b hci
    have hflip := hx i (!b) (by simp [hci])
    cases b <;> cases hxi : x i <;> simp_all
  · intro hx i b hci
    cases hci_orig : c i with
    | none => simp [hci_orig] at hci
    | some b₀ =>
      rw [hci_orig, Option.map_some, Option.some.injEq] at hci
      have hxb₀ := hx i b₀ hci_orig
      rw [← hci]
      cases b₀ <;> cases hxi : x i <;> simp_all

/-- The vertex set of `c.antipode` is the image of `c.verts` under
`SimpleGraph.indexedCubeAntipode`. -/
theorem verts_antipode (c : Subcube ι) :
    c.antipode.verts = SimpleGraph.indexedCubeAntipode '' c.verts := by
  ext x
  rw [mem_verts_antipode_iff]
  constructor
  · intro hx
    exact ⟨SimpleGraph.indexedCubeAntipode x, hx,
      SimpleGraph.indexedCubeAntipode_indexedCubeAntipode x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa using hy

/-- On `Fin n`, `c.antipode.verts` is the image of `c.verts` under `SimpleGraph.cubeAntipode`. -/
theorem verts_antipode_fin {n : ℕ} (c : Subcube (Fin n)) :
    c.antipode.verts = SimpleGraph.cubeAntipode '' c.verts :=
  verts_antipode c

/-- `Subcube.antipode` preserves the set of free coordinates. -/
@[simp]
theorem freeSet_antipode (c : Subcube ι) : c.antipode.freeSet = c.freeSet := by
  ext i
  simp [Option.map_eq_none_iff]

/-- `Subcube.antipode` preserves finite-dimensionality. -/
theorem isFiniteDim_antipode {c : Subcube ι} : c.antipode.IsFiniteDim ↔ c.IsFiniteDim := by
  simp [isFiniteDim_iff]

/-- If `c` is finite-dimensional, so is `c.antipode`. -/
theorem IsFiniteDim.antipode {c : Subcube ι} (hc : c.IsFiniteDim) : c.antipode.IsFiniteDim :=
  isFiniteDim_antipode.mpr hc

/-- `Subcube.antipode` preserves the finite set of free coordinates. -/
theorem freeFinset_antipode {c : Subcube ι} (hc : c.IsFiniteDim) :
    hc.antipode.freeFinset = hc.freeFinset := by
  ext i
  simp [Subcube.mem_freeFinset_iff, Option.map_eq_none_iff]

/-- `Subcube.antipode` preserves combinatorial dimension. -/
@[simp]
theorem dim_antipode (c : Subcube ι) : c.antipode.dim = c.dim := by
  simp [dim_def]

/-- `Subcube.antipode` preserves and reflects the face inclusion order on `Subcube ι`. -/
@[simp]
theorem antipode_le_antipode {c₁ c₂ : Subcube ι} : c₁.antipode ≤ c₂.antipode ↔ c₁ ≤ c₂ := by
  rw [le_iff_verts_subset, le_iff_verts_subset, verts_antipode, verts_antipode]
  exact Set.image_subset_image_iff SimpleGraph.indexedCubeAntipode_injective

/-- `Subcube.antipode` preserves and reflects strict face inclusion on `Subcube ι`. -/
theorem antipode_lt_antipode {c₁ c₂ : Subcube ι} : c₁.antipode < c₂.antipode ↔ c₁ < c₂ := by
  simp [lt_iff_le_not_ge]

/-- `Subcube.antipode` intertwines codimension-`1` facets with Boolean negation of the fixed
value. -/
theorem antipode_facet (c : Subcube ι) (i : ι) (b : Bool) :
    (c.facet i b).antipode = c.antipode.facet i (!b) := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp
  · simp [facet_apply_of_ne hji]

/-- The lower corner of `c.antipode` is the antipode of the upper corner of `c`. -/
theorem lowerVertex_antipode (c : Subcube ι) :
    c.antipode.lowerVertex = SimpleGraph.indexedCubeAntipode c.upperVertex := by
  ext i
  rw [lowerVertex_apply, antipode_apply, SimpleGraph.indexedCubeAntipode_apply, upperVertex_apply]
  cases c i <;> rfl

/-- The upper corner of `c.antipode` is the antipode of the lower corner of `c`. -/
theorem upperVertex_antipode (c : Subcube ι) :
    c.antipode.upperVertex = SimpleGraph.indexedCubeAntipode c.lowerVertex := by
  ext i
  rw [upperVertex_apply, antipode_apply, SimpleGraph.indexedCubeAntipode_apply, lowerVertex_apply]
  cases c i <;> rfl

/-- Every vertex of a subcube `c` lies above `c.lowerVertex` in the coordinatewise Boolean order. -/
theorem lowerVertex_le_of_mem_verts {c : Subcube ι} {x : ι → Bool} (hx : x ∈ c.verts) :
    c.lowerVertex ≤ x := by
  intro i
  rw [lowerVertex_apply]
  cases hci : c i with
  | none => simp
  | some b =>
    rw [Option.getD_some, hx i b hci]

/-- Every vertex of a subcube `c` lies below `c.upperVertex` in the coordinatewise Boolean order. -/
theorem le_upperVertex_of_mem_verts {c : Subcube ι} {x : ι → Bool} (hx : x ∈ c.verts) :
    x ≤ c.upperVertex := by
  intro i
  rw [upperVertex_apply]
  cases hci : c i with
  | none => simp
  | some b =>
    rw [Option.getD_some, hx i b hci]

/-- Order isomorphism `Subcube ι ≃o Subcube ι` given by the antipodal involution
`Subcube.antipode`. -/
def antipodeOrderIso (ι : Type*) : Subcube ι ≃o Subcube ι where
  toFun := antipode
  invFun := antipode
  left_inv := antipode_involutive ι
  right_inv := antipode_involutive ι
  map_rel_iff' := antipode_le_antipode

/-- Evaluating `antipodeOrderIso ι` on a subcube `c` returns `c.antipode`. -/
@[simp]
lemma antipodeOrderIso_apply (c : Subcube ι) : antipodeOrderIso ι c = c.antipode := rfl

/-- The inverse of `antipodeOrderIso ι` is `antipodeOrderIso ι` itself. -/
@[simp]
lemma antipodeOrderIso_symm (ι : Type*) :
    (antipodeOrderIso ι).symm = antipodeOrderIso ι := rfl

end Antipode

end Subcube

namespace CubicalComplex

section AntipodalChainMap

variable {ι : Type u}

/-- The antipodal `j`-cell of an antipodally invariant cubical complex `K`. -/
def antipodeDimCell {K : CubicalComplex ι} (hinv : ∀ c ∈ K, c.antipode ∈ K) {j : ℕ}
    (c : K.DimCell j) : K.DimCell j :=
  ⟨c.subcube.antipode, hinv c.subcube c.mem, by rw [Subcube.dim_antipode, c.dim_coe]⟩

/-- Definitional expansion of `CubicalComplex.antipodeDimCell`. -/
lemma antipodeDimCell_def {K : CubicalComplex ι} (hinv : ∀ c ∈ K, c.antipode ∈ K) {j : ℕ}
    (c : K.DimCell j) :
    antipodeDimCell hinv c =
      ⟨c.subcube.antipode, hinv c.subcube c.mem, by rw [Subcube.dim_antipode, c.dim_coe]⟩ := rfl

/-- Underlying subcube of `antipodeDimCell hinv c` is `(c : Subcube ι).antipode`. -/
@[simp, grind =]
theorem coe_antipodeDimCell {K : CubicalComplex ι} (hinv : ∀ c ∈ K, c.antipode ∈ K) {j : ℕ}
    (c : K.DimCell j) :
    (antipodeDimCell hinv c : Subcube ι) = (c : Subcube ι).antipode := rfl

/-- Applying `antipodeDimCell` twice recovers the original cell. -/
@[simp]
theorem antipodeDimCell_antipodeDimCell {K : CubicalComplex ι} (hinv : ∀ c ∈ K, c.antipode ∈ K)
    {j : ℕ} (c : K.DimCell j) :
    antipodeDimCell hinv (antipodeDimCell hinv c) = c :=
  DimCell.ext (Subcube.antipode_antipode c.subcube)

/-- `antipodeDimCell` is an involution on `K.DimCell j`. -/
theorem antipodeDimCell_involutive {K : CubicalComplex ι} (hinv : ∀ c ∈ K, c.antipode ∈ K)
    (j : ℕ) : Function.Involutive (antipodeDimCell hinv (j := j)) :=
  antipodeDimCell_antipodeDimCell hinv

/-- `antipodeDimCell` commutes with `facetDimCell` up to Boolean negation of the facet side. -/
theorem antipodeDimCell_facetDimCell {K : CubicalComplex ι} (hinv : ∀ c ∈ K, c.antipode ∈ K)
    {k : ℕ} (c : K.DimCell (k + 1)) {i : ι} (hi : i ∈ c.isFiniteDim.freeFinset) (b : Bool) :
    antipodeDimCell hinv (facetDimCell c hi b) =
      facetDimCell (antipodeDimCell hinv c) (i := i)
        (by
          rw [Subcube.mem_freeFinset_iff, coe_antipodeDimCell, Subcube.antipode_apply,
            (Subcube.mem_freeFinset_iff c.isFiniteDim).mp hi]
          rfl) (!b) :=
  DimCell.ext (Subcube.antipode_facet c.subcube i b)

/-- `ZMod 2`-linear chain map on `K.CubicalChain (ZMod 2) j` induced by the antipodal involution
when `K` is antipodally invariant. -/
noncomputable def antipodeChainMap (K : CubicalComplex ι) (hinv : ∀ c ∈ K, c.antipode ∈ K)
    (j : ℕ) : K.CubicalChain (ZMod 2) j →ₗ[ZMod 2] K.CubicalChain (ZMod 2) j :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (antipodeDimCell hinv)

/-- Definitional expansion of `CubicalComplex.antipodeChainMap`. -/
lemma antipodeChainMap_def (K : CubicalComplex ι) (hinv : ∀ c ∈ K, c.antipode ∈ K) (j : ℕ) :
    antipodeChainMap K hinv j = Finsupp.lmapDomain (ZMod 2) (ZMod 2) (antipodeDimCell hinv) := rfl

/-- Action of `antipodeChainMap` on a basis chain `Finsupp.single c r`. -/
@[simp, grind =]
theorem antipodeChainMap_single (K : CubicalComplex ι) (hinv : ∀ c ∈ K, c.antipode ∈ K)
    {j : ℕ} (c : K.DimCell j) (r : ZMod 2) :
    antipodeChainMap K hinv j (Finsupp.single c r) =
      Finsupp.single (antipodeDimCell hinv c) r := by
  rw [antipodeChainMap_def, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- `antipodeChainMap` is an involution: `A ∘ₗ A = id`. -/
@[simp]
theorem antipodeChainMap_comp_self (K : CubicalComplex ι) (hinv : ∀ c ∈ K, c.antipode ∈ K)
    (j : ℕ) :
    (antipodeChainMap K hinv j).comp (antipodeChainMap K hinv j) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp

/-- Elementwise involutivity of `antipodeChainMap`. -/
theorem antipodeChainMap_antipodeChainMap (K : CubicalComplex ι) (hinv : ∀ c ∈ K, c.antipode ∈ K)
    (j : ℕ) (z : K.CubicalChain (ZMod 2) j) :
    antipodeChainMap K hinv j (antipodeChainMap K hinv j z) = z :=
  LinearMap.congr_fun (antipodeChainMap_comp_self K hinv j) z

/-- Over `ZMod 2`, `antipodeChainMap` commutes with the cubical boundary operator:
`∂_j ∘ₗ A_{j + 1} = A_j ∘ₗ ∂_j`. -/
theorem cubicalBoundary_comp_antipodeChainMap [LinearOrder ι] (K : CubicalComplex ι)
    (hinv : ∀ c ∈ K, c.antipode ∈ K) (j : ℕ) :
    (K.cubicalBoundary (ZMod 2) j).comp (antipodeChainMap K hinv (j + 1)) =
      (antipodeChainMap K hinv j).comp (K.cubicalBoundary (ZMod 2) j) := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    antipodeChainMap_single, cubicalBoundary_single, one_smul, cubicalBoundaryCell_def, map_sum,
    map_zsmul, map_sub]
  let S := c.isFiniteDim.freeFinset
  let S' := (antipodeDimCell hinv c).isFiniteDim.freeFinset
  have hmem_iff (a : ι) : a ∈ S' ↔ a ∈ S := by
    simp [S', S, Subcube.mem_freeFinset_iff, coe_antipodeDimCell]
  have hS : S' = S := Finset.ext hmem_iff
  refine Finset.sum_bij
    (fun (x : {a // a ∈ S'}) _ ↦ (⟨x.val, (hmem_iff x.val).mp x.property⟩ : {a // a ∈ S}))
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : {a // a ∈ S} ↦ z.val) h))
    (fun (y : {a // a ∈ S}) _ ↦ ⟨⟨y.val,
        (hmem_iff y.val).mpr y.property⟩, Finset.mem_attach _ _, rfl⟩)
    (fun x _ ↦ ?_)
  have hxS : x.val ∈ S := (hmem_iff x.val).mp x.property
  have hpos : coordPos S' x.val = coordPos S x.val := congrArg (coordPos · x.val) hS
  have hf_true :
      facetDimCell (antipodeDimCell hinv c) x.property true =
        antipodeDimCell hinv (facetDimCell c hxS false) := by
    refine DimCell.ext ?_
    simp [coe_facetDimCell, coe_antipodeDimCell, Subcube.antipode_facet]
  have hf_false :
      facetDimCell (antipodeDimCell hinv c) x.property false =
        antipodeDimCell hinv (facetDimCell c hxS true) := by
    refine DimCell.ext ?_
    simp [coe_facetDimCell, coe_antipodeDimCell, Subcube.antipode_facet]
  rw [hpos, hf_true, hf_false]
  congr 1
  ext d
  simp only [FunLike.coe_sub, Pi.sub_apply]
  rw [CharTwo.sub_eq_add, add_comm, ← CharTwo.sub_eq_add]

/-- `antipodeChainMap` preserves the degree-`0` augmentation map over `ZMod 2`: `ε ∘ₗ A_0 = ε`. -/
@[simp]
theorem augmentation_comp_antipodeChainMap (K : CubicalComplex ι)
    (hinv : ∀ c ∈ K, c.antipode ∈ K) :
    (K.augmentation (ZMod 2)).comp (antipodeChainMap K hinv 0) = K.augmentation (ZMod 2) := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp

/-- The boundary complex `cubeBoundary (⊤ : Subcube ι) hc` is invariant under `Subcube.antipode`. -/
theorem cubeBoundary_top_antipode_mem (hc : (⊤ : Subcube ι).IsFiniteDim) :
    ∀ c ∈ cubeBoundary (⊤ : Subcube ι) hc, c.antipode ∈ cubeBoundary (⊤ : Subcube ι) hc := by
  intro c hc_mem
  rw [mem_cubeBoundary_iff] at hc_mem ⊢
  rwa [← Subcube.antipode_top, Subcube.antipode_lt_antipode]

/-- The closed ambient cube `cube (⊤ : Subcube ι) hc` is invariant under `Subcube.antipode`. -/
theorem cube_top_antipode_mem (hc : (⊤ : Subcube ι).IsFiniteDim) :
    ∀ c ∈ cube (⊤ : Subcube ι) hc, c.antipode ∈ cube (⊤ : Subcube ι) hc := by
  intro c _
  exact mem_cube_iff.mpr le_top

end AntipodalChainMap

section CubeBoundaryExactness

variable {ι : Type u}

/-- Below the ambient hypercube dimension `Fintype.card ι`, the chain inclusion
`cubeBoundary (⊤ : Subcube ι) hc ≤ cube (⊤ : Subcube ι) hc` induces a bijection on `j`-chains
over every semiring `R`. -/
theorem chainInclusion_cubeBoundary_top_bijective [Fintype ι] (R : Type v) [Semiring R]
    (hc : (⊤ : Subcube ι).IsFiniteDim) {j : ℕ} (hj : j < Fintype.card ι) :
    Function.Bijective
      (chainInclusion R (cubeBoundary_le_cube (⊤ : Subcube ι) hc) j) := by
  let hle := cubeBoundary_le_cube (⊤ : Subcube ι) hc
  let b : (cube (⊤ : Subcube ι) hc).DimCell j → (cubeBoundary (⊤ : Subcube ι) hc).DimCell j :=
    fun c ↦ ⟨c.subcube, mem_cubeBoundary_iff.mpr (lt_of_le_of_ne le_top fun heq ↦ by
      have hdim : c.subcube.dim = (⊤ : Subcube ι).dim := congrArg Subcube.dim heq
      rw [c.dim_coe, Subcube.dim_top] at hdim
      omega), c.dim_coe⟩
  let g : (cube (⊤ : Subcube ι) hc).CubicalChain R j →ₗ[R]
      (cubeBoundary (⊤ : Subcube ι) hc).CubicalChain R j :=
    Finsupp.lmapDomain R R b
  refine Function.bijective_iff_has_inverse.mpr ⟨g, fun z ↦ ?_, fun z ↦ ?_⟩
  · have hcomp : g.comp (chainInclusion R hle j) = LinearMap.id := by
      refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
        chainInclusion_single, g, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        LinearMap.id_apply]
      exact congrArg (Finsupp.single · (1 : R)) (DimCell.ext rfl)
    exact LinearMap.congr_fun hcomp z
  · have hcomp : (chainInclusion R hle j).comp g = LinearMap.id := by
      refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
        g, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, chainInclusion_single,
        LinearMap.id_apply]
      exact congrArg (Finsupp.single · (1 : R)) (DimCell.ext rfl)
    exact LinearMap.congr_fun hcomp z

/-- When `0 < Fintype.card ι`, the degree-`0` augmentation map on `cubeBoundary (⊤ : Subcube ι) hc`
is surjective over every semiring `R`. -/
theorem range_augmentation_cubeBoundary_top_eq_top [Fintype ι] (R : Type v) [Semiring R]
    (hc : (⊤ : Subcube ι).IsFiniteDim) (hcard : 0 < Fintype.card ι) :
    LinearMap.range ((cubeBoundary (⊤ : Subcube ι) hc).augmentation R) = ⊤ := by
  rw [eq_top_iff]
  intro r _
  let v₀ : (cubeBoundary (⊤ : Subcube ι) hc).DimCell 0 :=
    ⟨Subcube.vertex (fun _ ↦ false),
      mem_cubeBoundary_iff.mpr (lt_of_le_of_ne le_top fun heq ↦ by
        have hdim := congrArg Subcube.dim heq
        rw [Subcube.dim_vertex, Subcube.dim_top] at hdim
        omega),
      Subcube.dim_vertex _⟩
  exact ⟨Finsupp.single v₀ r, augmentation_single R v₀ r⟩

/-- When `1 < Fintype.card ι`, the boundary of `1`-chains equals the augmentation kernel on
`cubeBoundary (⊤ : Subcube ι) hc` over every unital ring `R`: `im ∂_0 = ker ε`. -/
theorem range_cubicalBoundary_zero_cubeBoundary_top_eq_ker_augmentation [Fintype ι] [LinearOrder ι]
    (R : Type v) [Ring R] (hc : (⊤ : Subcube ι).IsFiniteDim) (hcard : 1 < Fintype.card ι) :
    LinearMap.range ((cubeBoundary (⊤ : Subcube ι) hc).cubicalBoundary R 0) =
      LinearMap.ker ((cubeBoundary (⊤ : Subcube ι) hc).augmentation R) := by
  let S := cubeBoundary (⊤ : Subcube ι) hc
  let C := cube (⊤ : Subcube ι) hc
  let hSC : S ≤ C := cubeBoundary_le_cube (⊤ : Subcube ι) hc
  refine le_antisymm (LinearMap.range_le_ker_iff.mpr (S.augmentation_comp_cubicalBoundary R)) ?_
  intro z hz
  rw [LinearMap.mem_ker] at hz
  have hzC : chainInclusion R hSC 0 z ∈ LinearMap.ker (C.augmentation R) := by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, augmentation_comp_chainInclusion R hSC, hz]
  rw [← range_cubicalBoundary_zero_cube_eq_ker_augmentation (⊤ : Subcube ι) hc R] at hzC
  obtain ⟨w, hw⟩ := hzC
  obtain ⟨w', rfl⟩ := (chainInclusion_cubeBoundary_top_bijective R hc hcard).surjective w
  refine ⟨w', (chainInclusion_cubeBoundary_top_bijective R hc (by omega)).injective ?_⟩
  rw [chainInclusion_cubicalBoundary R hSC 0 w', hw]

/-- When `k + 2 < Fintype.card ι`, `cubeBoundary (⊤ : Subcube ι) hc` is exact at degree `k + 1`
over every unital ring `R`: `ker ∂_k = im ∂_{k + 1}`. -/
theorem ker_cubicalBoundary_cubeBoundary_top_eq_range [Fintype ι] [LinearOrder ι]
    (R : Type v) [Ring R] (hc : (⊤ : Subcube ι).IsFiniteDim) {k : ℕ}
    (hk : k + 2 < Fintype.card ι) :
    LinearMap.ker ((cubeBoundary (⊤ : Subcube ι) hc).cubicalBoundary R k) =
      LinearMap.range ((cubeBoundary (⊤ : Subcube ι) hc).cubicalBoundary R (k + 1)) := by
  let S := cubeBoundary (⊤ : Subcube ι) hc
  let C := cube (⊤ : Subcube ι) hc
  let hSC : S ≤ C := cubeBoundary_le_cube (⊤ : Subcube ι) hc
  refine le_antisymm ?_
    (LinearMap.range_le_ker_iff.mpr (S.cubicalBoundary_comp_cubicalBoundary R k))
  intro z hz
  rw [LinearMap.mem_ker] at hz
  have hzC : chainInclusion R hSC (k + 1) z ∈ LinearMap.ker (C.cubicalBoundary R k) := by
    rw [LinearMap.mem_ker, ← chainInclusion_cubicalBoundary R hSC k z, hz, map_zero]
  rw [ker_cubicalBoundary_cube_eq_range (⊤ : Subcube ι) hc R k] at hzC
  obtain ⟨w, hw⟩ := hzC
  obtain ⟨w', rfl⟩ := (chainInclusion_cubeBoundary_top_bijective R hc hk).surjective w
  refine ⟨w', (chainInclusion_cubeBoundary_top_bijective R hc (by omega)).injective ?_⟩
  rw [chainInclusion_cubicalBoundary R hSC (k + 1) w', hw]

end CubeBoundaryExactness

section Witnesses

/-- On `Fin 2`, the antipodal chain involution on `cubeBoundary ⊤ hc` acts nontrivially in degree
`0`. -/
theorem antipodeChainMap_cubeBoundary_top_ne_id_fin_two :
    let hc := Subcube.isFiniteDim_of_finite (⊤ : Subcube (Fin 2))
    let S := cubeBoundary (⊤ : Subcube (Fin 2)) hc
    antipodeChainMap S (cubeBoundary_top_antipode_mem hc) 0 ≠ LinearMap.id := by
  intro hc S h_eq
  let v₀ : S.DimCell 0 :=
    ⟨Subcube.vertex (fun _ ↦ false),
      mem_cubeBoundary_iff.mpr (lt_of_le_of_ne le_top fun heq ↦ by
        have h0 := congrArg (fun c : Subcube (Fin 2) ↦ c 0) heq
        simp at h0),
      Subcube.dim_vertex _⟩
  have hsingle := LinearMap.congr_fun h_eq (Finsupp.single v₀ 1)
  rw [antipodeChainMap_single, LinearMap.id_apply, Finsupp.single_eq_single_iff] at hsingle
  rcases hsingle with ⟨hcell, _⟩ | ⟨h1, _⟩
  · have h0 := congrArg (fun d : S.DimCell 0 ↦ (d : Subcube (Fin 2)) 0) hcell
    simp [coe_antipodeDimCell, v₀] at h0
  · exact (by decide : (1 : ZMod 2) ≠ 0) h1

/-- Sharpness witness for `ker_cubicalBoundary_cubeBoundary_top_eq_range`: on `Fin 2`, where
`0 + 2 = Fintype.card (Fin 2)`, exactness at degree `1` fails over `ZMod 2` because the hollow
square carries a nonzero `1`-cycle while `2`-chains vanish. -/
theorem exists_ker_cubicalBoundary_cubeBoundary_top_ne_range_fin_two :
    let hc := Subcube.isFiniteDim_of_finite (⊤ : Subcube (Fin 2))
    let S := cubeBoundary (⊤ : Subcube (Fin 2)) hc
    LinearMap.ker (S.cubicalBoundary (ZMod 2) 0) ≠
      LinearMap.range (S.cubicalBoundary (ZMod 2) 1) := by
  intro hc S heq
  have hdim_card : ∀ c ∈ S, c.dim ≤ 1 := fun c hc_mem ↦ by
    have hlt := hc.dim_lt_of_lt (mem_cubeBoundary_iff.mp hc_mem)
    rw [Subcube.dim_top, Fintype.card_fin] at hlt
    omega
  have hempty : IsEmpty (S.DimCell 2) :=
    ⟨fun c ↦ by have := hdim_card c.subcube c.mem; have := c.dim_coe; omega⟩
  have hsub : Subsingleton (S.CubicalChain (ZMod 2) 2) := inferInstance
  have hrange : LinearMap.range (S.cubicalBoundary (ZMod 2) 1) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w 0, map_zero, Submodule.mem_bot]
  have hfree0 : (0 : Fin 2) ∈ (⊤ : Subcube (Fin 2)).freeSet := by simp
  have hfree1 : (1 : Fin 2) ∈ (⊤ : Subcube (Fin 2)).freeSet := by simp
  let mkEdge (i : Fin 2) (hi : i ∈ (⊤ : Subcube (Fin 2)).freeSet) (b : Bool) : S.DimCell 1 :=
    ⟨(⊤ : Subcube (Fin 2)).facet i b,
      mem_cubeBoundary_iff.mpr (Subcube.facet_lt_of_mem_freeSet hi b),
      by
        have hf := hc.dim_facet_of_mem_freeSet hi b
        rw [Subcube.dim_top, Fintype.card_fin] at hf
        omega⟩
  let z : S.CubicalChain (ZMod 2) 1 :=
    Finsupp.single (mkEdge 1 hfree1 false) 1 + Finsupp.single (mkEdge 0 hfree0 true) 1 +
      Finsupp.single (mkEdge 1 hfree1 true) 1 + Finsupp.single (mkEdge 0 hfree0 false) 1
  have hz_ker : z ∈ LinearMap.ker (S.cubicalBoundary (ZMod 2) 0) := by
    rw [LinearMap.mem_ker]
    have hcell_eq (i : Fin 2) (hi : i ∈ (⊤ : Subcube (Fin 2)).freeSet) (b : Bool)
        (j : Fin 2) (hff : (mkEdge i hi b).isFiniteDim.freeFinset = {j}) :
        S.cubicalBoundaryCell (ZMod 2) (mkEdge i hi b) =
          Finsupp.single
              (facetDimCell (mkEdge i hi b) (hff ▸ Finset.mem_singleton_self j) true) 1 +
            Finsupp.single
              (facetDimCell (mkEdge i hi b) (hff ▸ Finset.mem_singleton_self j) false) 1 := by
      rw [cubicalBoundaryCell_def, Finset.sum_eq_single ⟨j, hff ▸ Finset.mem_singleton_self j⟩
        (fun x _ hne ↦ (hne (Subtype.ext (Finset.mem_singleton.mp (hff ▸ x.property)))).elim)
        (fun h ↦ (h (Finset.mem_attach _ _)).elim)]
      dsimp only
      rw [show coordPos (mkEdge i hi b).isFiniteDim.freeFinset j = 0 by
          rw [hff, coordPos_singleton_self],
        pow_zero, one_smul]
      ext w
      simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply]
      exact CharTwo.sub_eq_add _ _
    have hff1 (b : Bool) : (mkEdge 1 hfree1 b).isFiniteDim.freeFinset = {0} := by
      ext k
      rw [Subcube.mem_freeFinset_iff]
      fin_cases k
      · change (⊤ : Subcube (Fin 2)).facet 1 b 0 = none ↔ _
        rw [Subcube.facet_apply_of_ne (by decide : (0 : Fin 2) ≠ 1), Subcube.top_apply]
        simp
      · change (⊤ : Subcube (Fin 2)).facet 1 b 1 = none ↔ _
        rw [Subcube.facet_apply_self]
        simp
    have hff0 (b : Bool) : (mkEdge 0 hfree0 b).isFiniteDim.freeFinset = {1} := by
      ext k
      rw [Subcube.mem_freeFinset_iff]
      fin_cases k
      · change (⊤ : Subcube (Fin 2)).facet 0 b 0 = none ↔ _
        rw [Subcube.facet_apply_self]
        simp
      · change (⊤ : Subcube (Fin 2)).facet 0 b 1 = none ↔ _
        rw [Subcube.facet_apply_of_ne (by decide : (1 : Fin 2) ≠ 0), Subcube.top_apply]
        simp
    let v (b₀ b₁ : Bool) : S.DimCell 0 :=
      ⟨Subcube.vertex ![b₀, b₁], mem_cubeBoundary_iff.mpr (lt_of_le_of_ne le_top fun h ↦ by
        have h0 := congrArg (fun c : Subcube (Fin 2) ↦ c 0) h
        simp at h0), Subcube.dim_vertex _⟩
    have hv_e1 (b₁ : Bool) :
        S.cubicalBoundaryCell (ZMod 2) (mkEdge 1 hfree1 b₁) =
          Finsupp.single (v true b₁) 1 + Finsupp.single (v false b₁) 1 := by
      rw [hcell_eq 1 hfree1 b₁ 0 (hff1 b₁)]
      congr 2 <;> refine DimCell.ext (Subcube.ext fun k ↦ ?_) <;>
        (rw [coe_facetDimCell]; fin_cases k)
      · exact Subcube.facet_apply_self _ 0 true
      · exact (Subcube.facet_apply_of_ne (by decide : (1 : Fin 2) ≠ 0) true).trans
          (Subcube.facet_apply_self ⊤ 1 b₁)
      · exact Subcube.facet_apply_self _ 0 false
      · exact (Subcube.facet_apply_of_ne (by decide : (1 : Fin 2) ≠ 0) false).trans
          (Subcube.facet_apply_self ⊤ 1 b₁)
    have hv_e0 (b₀ : Bool) :
        S.cubicalBoundaryCell (ZMod 2) (mkEdge 0 hfree0 b₀) =
          Finsupp.single (v b₀ true) 1 + Finsupp.single (v b₀ false) 1 := by
      rw [hcell_eq 0 hfree0 b₀ 1 (hff0 b₀)]
      congr 2 <;> refine DimCell.ext (Subcube.ext fun k ↦ ?_) <;>
        (rw [coe_facetDimCell]; fin_cases k)
      · exact (Subcube.facet_apply_of_ne (by decide : (0 : Fin 2) ≠ 1) true).trans
          (Subcube.facet_apply_self ⊤ 0 b₀)
      · exact Subcube.facet_apply_self _ 1 true
      · exact (Subcube.facet_apply_of_ne (by decide : (0 : Fin 2) ≠ 1) false).trans
          (Subcube.facet_apply_self ⊤ 0 b₀)
      · exact Subcube.facet_apply_self _ 1 false
    simp only [z, map_add, cubicalBoundary_single, one_smul, hv_e1, hv_e0]
    ext w
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_zero, Pi.zero_apply]
    calc
      (Finsupp.single (v true false) (1 : ZMod 2) w + Finsupp.single (v false false) 1 w) +
            (Finsupp.single (v true true) 1 w + Finsupp.single (v true false) 1 w) +
          (Finsupp.single (v true true) 1 w + Finsupp.single (v false true) 1 w) +
        (Finsupp.single (v false true) 1 w + Finsupp.single (v false false) 1 w)
          = (2 : ZMod 2) *
              (Finsupp.single (v true false) (1 : ZMod 2) w + Finsupp.single (v false false) 1 w +
                Finsupp.single (v true true) 1 w + Finsupp.single (v false true) 1 w) := by ring
      _ = 0 := by
        have htwo : (2 : ZMod 2) = 0 := by decide
        rw [htwo, zero_mul]
  rw [heq, hrange, Submodule.mem_bot] at hz_ker
  have hz_eval := congrArg (fun f : S.CubicalChain (ZMod 2) 1 ↦ f (mkEdge 1 hfree1 false)) hz_ker
  have hne1 : mkEdge 1 hfree1 false ≠ mkEdge 0 hfree0 true := fun h ↦ by
    have h0 := congrArg (fun d : S.DimCell 1 ↦ (d : Subcube (Fin 2)) 0) h
    change (⊤ : Subcube (Fin 2)).facet 1 false 0 = (⊤ : Subcube (Fin 2)).facet 0 true 0 at h0
    rw [Subcube.facet_apply_of_ne (by decide : (0 : Fin 2) ≠ 1), Subcube.top_apply,
      Subcube.facet_apply_self] at h0
    cases h0
  have hne2 : mkEdge 1 hfree1 false ≠ mkEdge 1 hfree1 true := fun h ↦ by
    have h1 := congrArg (fun d : S.DimCell 1 ↦ (d : Subcube (Fin 2)) 1) h
    change (⊤ : Subcube (Fin 2)).facet 1 false 1 = (⊤ : Subcube (Fin 2)).facet 1 true 1 at h1
    rw [Subcube.facet_apply_self, Subcube.facet_apply_self] at h1
    cases h1
  have hne3 : mkEdge 1 hfree1 false ≠ mkEdge 0 hfree0 false := fun h ↦ by
    have h0 := congrArg (fun d : S.DimCell 1 ↦ (d : Subcube (Fin 2)) 0) h
    change (⊤ : Subcube (Fin 2)).facet 1 false 0 = (⊤ : Subcube (Fin 2)).facet 0 false 0 at h0
    rw [Subcube.facet_apply_of_ne (by decide : (0 : Fin 2) ≠ 1), Subcube.top_apply,
      Subcube.facet_apply_self] at h0
    cases h0
  simp only [z, FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2, Finsupp.single_eq_of_ne hne3,
    add_zero, FunLike.coe_zero, Pi.zero_apply] at hz_eval
  exact (by decide : (1 : ZMod 2) ≠ 0) hz_eval

/-- On `Fin 3`, where `0 + 2 < Fintype.card (Fin 3)`, `cubeBoundary (⊤ : Subcube (Fin 3)) hc` is
exact at degree `1`: `ker ∂_0 = im ∂_1` over `ZMod 2`. -/
theorem ker_cubicalBoundary_zero_cubeBoundary_top_eq_range_fin_three :
    let hc := Subcube.isFiniteDim_of_finite (⊤ : Subcube (Fin 3))
    let S := cubeBoundary (⊤ : Subcube (Fin 3)) hc
    LinearMap.ker (S.cubicalBoundary (ZMod 2) 0) =
      LinearMap.range (S.cubicalBoundary (ZMod 2) 1) :=
  ker_cubicalBoundary_cubeBoundary_top_eq_range (ZMod 2)
    (Subcube.isFiniteDim_of_finite ⊤) (k := 0) (by decide)

end Witnesses

end CubicalComplex
