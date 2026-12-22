module

public import PaperLib.Combinatorics.CubicalComplex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Isomorphisms

import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Oriented Cubical Chain Complexes, Boundary Operators, and Homology

Foundations for oriented cubical chain complexes over arbitrary associative unital rings `R`:
single-coordinate prism extensions of subcubes, `k`-cell bundles, finitely supported cubical
chains, coordinate position counters, signed cubical boundary operators (`∂_k ∘ ∂_{k + 1} = 0`),
degree-`0` augmentation (`ε ∘ ∂_0 = 0`), concrete cubical homology left `R`-modules
`H_n(K; R) = ker ∂_n^out ⧸ im ∂_n`, cubical Betti numbers over division rings, and subcomplex
inclusion functoriality.

## Main declarations

- `Subcube.prismExtend`: freeing a single coordinate `i` of a subcube to `none`.
- `CubicalComplex.DimCell`, `CubicalComplex.CubicalChain`, `CubicalComplex.PrevDimCell`,
  `CubicalComplex.PrevCubicalChain`: `k`-dimensional cell structures, free left `R`-modules of
  finitely supported cubical `k`-chains, and degree-shifted targets for outgoing boundaries.
- `CubicalComplex.coordPos`, `CubicalComplex.facetDimCell`, `CubicalComplex.cubicalBoundaryCell`,
  `CubicalComplex.cubicalBoundary`, `CubicalComplex.cubicalOutBoundary`,
  `CubicalComplex.augmentation`: coordinate position counters, codimension-`1` facet cells, signed
  cubical boundary operators, outgoing boundaries, and the degree-`0` augmentation map.
- `CubicalComplex.CubicalHomology`, `CubicalComplex.bettiNumber`,
  `CubicalComplex.homologyZeroEquivOfRangeEqKerAugmentation`: concrete cubical homology left
  `R`-modules `ker ∂_n^out ⧸ im ∂_n`, cubical Betti numbers over division rings, and degree-`0`
  augmentation isomorphisms when `im ∂_0 = ker ε`.
- `CubicalComplex.chainInclusion`, `CubicalComplex.homologyMap`: functorial chain and homology maps
  induced by subcomplex inclusions `K ≤ L`.

## References

* Hehui Wu, Ningyuan Yang, *A Chain-Level Borsuk--Ulam Obstruction Proof of Norine's
  Antipodal-Coloring Conjecture*, arXiv:2607.19276 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
universe u v

namespace Subcube

section PrismExtend
variable {ι : Type u}
/-- The subcube obtained from `e` by freeing coordinate `i` (`none`), leaving all other coordinates
unchanged. -/
noncomputable def prismExtend (e : Subcube ι) (i : ι) : Subcube ι := by
  classical exact ⟨Function.update e i none⟩

/-- Definitional expansion of `Subcube.prismExtend`. -/
lemma prismExtend_def (e : Subcube ι) (i : ι) :
    e.prismExtend i = ⟨@Function.update ι _ (Classical.typeDecidableEq ι) e i none⟩ := rfl

/-- Evaluating `e.prismExtend i` at coordinate `i` yields `none`. -/
@[simp, grind =]
theorem prismExtend_apply_self (e : Subcube ι) (i : ι) : e.prismExtend i i = none := by
  rw [prismExtend_def, coe_mk]
  exact @Function.update_self ι _ (Classical.typeDecidableEq ι) i none e

/-- Evaluating `e.prismExtend i` at `j ≠ i` leaves `e j` unchanged. -/
@[grind =]
theorem prismExtend_apply_of_ne {e : Subcube ι} {i j : ι} (hji : j ≠ i) :
    e.prismExtend i j = e j := by
  rw [prismExtend_def, coe_mk]
  exact @Function.update_of_ne ι _ (Classical.typeDecidableEq ι) j i hji none e

/-- The free coordinate set of `e.prismExtend i` is `insert i e.freeSet`. -/
@[simp]
theorem freeSet_prismExtend (e : Subcube ι) (i : ι) :
    (e.prismExtend i).freeSet = insert i e.freeSet := by
  ext j; by_cases hji : j = i
  · subst hji; simp
  · simp [prismExtend_apply_of_ne hji, hji]

/-- Freeing a single coordinate of a finite-dimensional subcube preserves finite-dimensionality. -/
theorem IsFiniteDim.prismExtend {e : Subcube ι} (he : e.IsFiniteDim) (i : ι) :
    (e.prismExtend i).IsFiniteDim := by
  rw [isFiniteDim_iff, freeSet_prismExtend]; exact he.insert i

/-- Freeing `i ∉ e.freeSet` of a finite-dimensional subcube increases its dimension by `1`. -/
theorem IsFiniteDim.dim_prismExtend_of_notMem_freeSet {e : Subcube ι} (he : e.IsFiniteDim)
    {i : ι} (hi : i ∉ e.freeSet) : (e.prismExtend i).dim = e.dim + 1 := by
  rw [dim_def, freeSet_prismExtend, Set.ncard_insert_of_notMem hi he, ← dim_def]

/-- If `e ≤ c` and `i ∈ c.freeSet`, then `e.prismExtend i ≤ c`. -/
theorem prismExtend_le {e c : Subcube ι} (hec : e ≤ c) {i : ι} (hi : i ∈ c.freeSet) :
    e.prismExtend i ≤ c := by
  rw [le_iff]; intro j b hcj
  have hji : j ≠ i := fun h ↦ by rw [h, mem_freeSet_iff.mp hi] at hcj; cases hcj
  rw [prismExtend_apply_of_ne hji]; exact le_iff.mp hec j b hcj

/-- Taking the `(i, b)`-facet of `e.prismExtend i` equals `e.facet i b`. -/
@[simp]
theorem facet_prismExtend_self (e : Subcube ι) (i : ι) (b : Bool) :
    (e.prismExtend i).facet i b = e.facet i b := by
  refine Subcube.ext fun j ↦ ?_; by_cases hji : j = i
  · subst hji; simp
  · rw [facet_apply_of_ne hji, prismExtend_apply_of_ne hji, facet_apply_of_ne hji]

/-- If `e i = some b`, then the `(i, b)`-facet of `e` is `e` itself. -/
theorem facet_eq_self_of_apply_eq_some {e : Subcube ι} {i : ι} {b : Bool} (h : e i = some b) :
    e.facet i b = e := by
  refine Subcube.ext fun j ↦ ?_; by_cases hji : j = i
  · subst hji; rw [facet_apply_self, h]
  · exact facet_apply_of_ne hji b

/-- If `e i = none`, freeing coordinate `i` of `e.facet i b` recovers `e`. -/
theorem prismExtend_facet_self_of_mem_freeSet {e : Subcube ι} {i : ι} (hi : i ∈ e.freeSet)
    (b : Bool) : (e.facet i b).prismExtend i = e := by
  refine Subcube.ext fun j ↦ ?_; by_cases hji : j = i
  · subst hji; rw [prismExtend_apply_self, mem_freeSet_iff.mp hi]
  · rw [prismExtend_apply_of_ne hji, facet_apply_of_ne hji]

/-- Freeing coordinate `i` commutes with taking facets at any distinct coordinate `j ≠ i`. -/
theorem prismExtend_facet_comm {e : Subcube ι} {i j : ι} (hji : j ≠ i) (b : Bool) :
    (e.facet j b).prismExtend i = (e.prismExtend i).facet j b := by
  refine Subcube.ext fun k ↦ ?_; by_cases hki : k = i
  · subst hki; rw [prismExtend_apply_self, facet_apply_of_ne hji.symm, prismExtend_apply_self]
  · by_cases hkj : k = j
    · subst hkj; rw [prismExtend_apply_of_ne hji, facet_apply_self, facet_apply_self]
    · rw [prismExtend_apply_of_ne hki, facet_apply_of_ne hkj, facet_apply_of_ne hkj,
        prismExtend_apply_of_ne hki]
end PrismExtend
end Subcube

namespace CubicalComplex

section CellsAndChains
variable {ι : Type u}
/-- Bundled `k`-dimensional cell of a cubical complex `K`. -/
structure DimCell (K : CubicalComplex ι) (k : ℕ) where
  /-- Underlying subcube of the cell. -/
  subcube : Subcube ι
  /-- Membership of the cell in `K`. -/
  mem : subcube ∈ K
  /-- Combinatorial dimension identity `subcube.dim = k`. -/
  dim_eq : subcube.dim = k

/-- Two `k`-cells of `K` are equal if their underlying subcubes are equal. -/
@[ext (iff := false)]
theorem DimCell.ext {K : CubicalComplex ι} {k : ℕ} {x y : K.DimCell k}
    (h : x.subcube = y.subcube) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- Two `k`-cells of `K` are equal if and only if their underlying subcubes are equal. -/
theorem DimCell.ext_iff {K : CubicalComplex ι} {k : ℕ} {x y : K.DimCell k} :
    x = y ↔ x.subcube = y.subcube :=
  ⟨congrArg DimCell.subcube, DimCell.ext⟩

/-- Coercion from a `k`-cell of `K` to its underlying `Subcube ι`. -/
instance instCoeOutDimCell (K : CubicalComplex ι) (k : ℕ) : CoeOut (K.DimCell k) (Subcube ι) where
  coe := DimCell.subcube

/-- Every `k`-cell `c : K.DimCell k` has combinatorial dimension `k`. -/
@[simp, grind =]
theorem DimCell.dim_coe {K : CubicalComplex ι} {k : ℕ} (c : K.DimCell k) :
    (c : Subcube ι).dim = k := c.dim_eq

/-- Every `k`-cell `c : K.DimCell k` is finite-dimensional. -/
theorem DimCell.isFiniteDim {K : CubicalComplex ι} {k : ℕ} (c : K.DimCell k) :
    (c : Subcube ι).IsFiniteDim := K.isFiniteDim_of_mem c.mem

/-- Equivalence between `K.DimCell k` and `{c : Subcube ι // c ∈ K ∧ c.dim = k}`. -/
def dimCellEquivSubtype (K : CubicalComplex ι) (k : ℕ) :
    K.DimCell k ≃ {c : Subcube ι // c ∈ K ∧ c.dim = k} where
  toFun c := ⟨c.subcube, c.mem, c.dim_eq⟩
  invFun c := ⟨c.val, c.property.1, c.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Nat.card (K.DimCell k)` coincides with `K.faceCount k`. -/
theorem natCard_dimCell_eq_faceCount (K : CubicalComplex ι) (k : ℕ) :
    Nat.card (K.DimCell k) = K.faceCount k := by
  rw [Nat.card_congr (K.dimCellEquivSubtype k), faceCount_def, Set.ncard_ofPred]

/-- If `K` has finitely many cells, then `K.DimCell k` is finite in every degree `k`. -/
theorem finite_dimCell_of_finite_cells {K : CubicalComplex ι} (hK : K.cells.Finite) (k : ℕ) :
    Finite (K.DimCell k) :=
  have : Finite {c : Subcube ι // c ∈ K ∧ c.dim = k} :=
    (hK.subset (fun _ h ↦ h.1 : {c : Subcube ι | c ∈ K ∧ c.dim = k} ⊆ K.cells)).to_subtype
  Finite.of_equiv _ (K.dimCellEquivSubtype k).symm

/-- For finite `K`, the left `D`-dimension of `K.DimCell n →₀ D` equals `K.faceCount n`. -/
theorem finrank_cubicalChain {K : CubicalComplex ι} (hK : K.cells.Finite)
    (D : Type v) [DivisionRing D] (n : ℕ) :
    Module.finrank D (K.DimCell n →₀ D) = K.faceCount n := by
  have : Finite (K.DimCell n) := finite_dimCell_of_finite_cells hK n
  let _ : Fintype (K.DimCell n) := Fintype.ofFinite (K.DimCell n)
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, natCard_dimCell_eq_faceCount]

/-- Free left `R`-module `C_k(K; R)` of finitely supported formal `R`-linear combinations of
`k`-dimensional cells of `K`. -/
abbrev CubicalChain (K : CubicalComplex ι) (R : Type v) [Semiring R] (k : ℕ) : Type (max u v) :=
  K.DimCell k →₀ R

/-- Cell index family for the target of `cubicalOutBoundary`: empty at `0` and `DimCell (n - 1)`
at `n ≥ 1`. -/
def PrevDimCell (K : CubicalComplex ι) : ℕ → Type u
  | 0 => PEmpty.{u + 1}
  | n + 1 => K.DimCell n

/-- Target module family for `cubicalOutBoundary`: `0` at `0` and `CubicalChain R (n - 1)` at
`n ≥ 1`. -/
abbrev PrevCubicalChain (K : CubicalComplex ι) (R : Type v) [Semiring R] (n : ℕ) : Type (max u v) :=
  K.PrevDimCell n →₀ R

/-- The degree-`0` augmentation map `ε : C_0(K; R) →ₗ[R] R` sending every `0`-cell `[c]` to `1`. -/
noncomputable def augmentation (K : CubicalComplex ι) (R : Type v) [Semiring R] :
    K.CubicalChain R 0 →ₗ[R] R := Finsupp.linearCombination R (fun _ ↦ (1 : R))

/-- Definitional expansion of `CubicalComplex.augmentation`. -/
lemma augmentation_def (K : CubicalComplex ι) (R : Type v) [Semiring R] :
    K.augmentation R = Finsupp.linearCombination R (fun _ ↦ (1 : R)) := rfl

/-- Evaluating `K.augmentation R` on a single `0`-cell chain `Finsupp.single c r` returns `r`. -/
@[simp, grind =]
theorem augmentation_single {K : CubicalComplex ι} (R : Type v) [Semiring R]
    (c : K.DimCell 0) (r : R) : K.augmentation R (Finsupp.single c r) = r := by
  rw [augmentation_def, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

/-- Cell inclusion map `K.DimCell n → L.DimCell n` induced by `hKL : K ≤ L`. -/
def dimCellInclusion {K L : CubicalComplex ι} (hKL : K ≤ L) {n : ℕ} (c : K.DimCell n) :
    L.DimCell n := ⟨c.subcube, hKL c.mem, c.dim_eq⟩

/-- Coercing `dimCellInclusion hKL c` to `Subcube ι` leaves the underlying subcube unchanged. -/
@[simp, grind =]
theorem coe_dimCellInclusion {K L : CubicalComplex ι} (hKL : K ≤ L) {n : ℕ} (c : K.DimCell n) :
    (dimCellInclusion hKL c : Subcube ι) = (c : Subcube ι) := rfl

/-- The cell inclusion map induced by `le_refl K` is the identity on `K.DimCell n`. -/
@[simp]
theorem dimCellInclusion_refl {K : CubicalComplex ι} {n : ℕ} (c : K.DimCell n) :
    dimCellInclusion (le_refl K) c = c := rfl

/-- Composition of cell inclusions along `K ≤ L ≤ N` equals the composite cell inclusion. -/
@[simp]
theorem dimCellInclusion_trans {K L N : CubicalComplex ι} (hKL : K ≤ L) (hLN : L ≤ N)
    {n : ℕ} (c : K.DimCell n) :
    dimCellInclusion hLN (dimCellInclusion hKL c) = dimCellInclusion (hKL.trans hLN) c := rfl

/-- Functorial `R`-linear chain map `C_n(K; R) →ₗ[R] C_n(L; R)` induced by `hKL : K ≤ L`. -/
noncomputable def chainInclusion (R : Type v) [Semiring R] {K L : CubicalComplex ι} (hKL : K ≤ L)
    (n : ℕ) : K.CubicalChain R n →ₗ[R] L.CubicalChain R n :=
  Finsupp.lmapDomain R R (dimCellInclusion hKL)

/-- Definitional expansion of `CubicalComplex.chainInclusion`. -/
lemma chainInclusion_def (R : Type v) [Semiring R] {K L : CubicalComplex ι} (hKL : K ≤ L) (n : ℕ) :
    chainInclusion R hKL n = Finsupp.lmapDomain R R (dimCellInclusion hKL) := rfl

/-- Action of `chainInclusion` on a single basis chain `Finsupp.single c r`. -/
@[simp, grind =]
theorem chainInclusion_single (R : Type v) [Semiring R] {K L : CubicalComplex ι} (hKL : K ≤ L)
    {n : ℕ} (c : K.DimCell n) (r : R) :
    chainInclusion R hKL n (Finsupp.single c r) = Finsupp.single (dimCellInclusion hKL c) r := by
  rw [chainInclusion_def, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The chain inclusion induced by `le_refl K` is the identity linear map. -/
@[simp]
theorem chainInclusion_refl (K : CubicalComplex ι) (R : Type v) [Semiring R] (n : ℕ) :
    chainInclusion R (le_refl K) n = LinearMap.id := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_; simp

/-- Functoriality of `chainInclusion` along composite subcomplex inclusions `K ≤ L ≤ N`. -/
theorem chainInclusion_trans (R : Type v) [Semiring R] {K L N : CubicalComplex ι}
    (hKL : K ≤ L) (hLN : L ≤ N) (n : ℕ) : chainInclusion R (hKL.trans hLN) n =
      (chainInclusion R hLN n).comp (chainInclusion R hKL n) := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_; simp

/-- Subcomplex chain inclusions commute with the degree-`0` augmentation map. -/
@[simp, grind =]
theorem augmentation_comp_chainInclusion (R : Type v) [Semiring R] {K L : CubicalComplex ι}
    (hKL : K ≤ L) : (L.augmentation R).comp (chainInclusion R hKL 0) = K.augmentation R := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_; simp

/-- The codimension-`1` `(i, b)`-facet of `c : K.DimCell (k + 1)` along a free coordinate `i`. -/
noncomputable def facetDimCell {K : CubicalComplex ι} {k : ℕ} (c : K.DimCell (k + 1))
    {i : ι} (hi : i ∈ c.isFiniteDim.freeFinset) (b : Bool) : K.DimCell k :=
  have hi' : i ∈ (c : Subcube ι).freeSet :=
    Subcube.mem_freeSet_iff.mpr ((Subcube.mem_freeFinset_iff c.isFiniteDim).mp hi)
  ⟨(c : Subcube ι).facet i b, K.mem_of_le c.mem (Subcube.facet_le_of_mem_freeSet hi' b),
    by have := c.isFiniteDim.dim_facet_of_mem_freeSet hi' b; have := c.dim_coe; omega⟩

/-- Underlying subcube of `facetDimCell c hi b` is `(c : Subcube ι).facet i b`. -/
@[simp, grind =]
theorem coe_facetDimCell {K : CubicalComplex ι} {k : ℕ} (c : K.DimCell (k + 1))
    {i : ι} (hi : i ∈ c.isFiniteDim.freeFinset) (b : Bool) :
    (facetDimCell c hi b : Subcube ι) = (c : Subcube ι).facet i b := rfl

private theorem freeFinset_facet [DecidableEq ι] {c : Subcube ι} (hc : c.IsFiniteDim)
    (i : ι) (b : Bool) : (hc.isFiniteDim_facet i b).freeFinset = hc.freeFinset.erase i := by
  ext j; rw [Subcube.mem_freeFinset_iff, Finset.mem_erase, Subcube.mem_freeFinset_iff]
  by_cases hji : j = i
  · subst hji; simp
  · simp [Subcube.facet_apply_of_ne hji, hji]

private theorem codimTwo_mem_and_dim {K : CubicalComplex ι} {k : ℕ}
    (c : K.DimCell (k + 2)) {i j : ι} (hi : i ∈ c.isFiniteDim.freeFinset)
    (hj : j ∈ c.isFiniteDim.freeFinset) (hij : i ≠ j) (b₁ b₂ : Bool) :
    ((c : Subcube ι).facet i b₁).facet j b₂ ∈ K ∧
      (((c : Subcube ι).facet i b₁).facet j b₂).dim = k := by
  have hi_f : i ∈ (c : Subcube ι).freeSet :=
    Subcube.mem_freeSet_iff.mpr ((Subcube.mem_freeFinset_iff c.isFiniteDim).mp hi)
  have hj_f : j ∈ ((c : Subcube ι).facet i b₁).freeSet := by
    rw [Subcube.freeSet_facet]
    exact ⟨Subcube.mem_freeSet_iff.mpr ((Subcube.mem_freeFinset_iff c.isFiniteDim).mp hj),
      hij.symm⟩
  refine ⟨K.mem_of_le c.mem ((Subcube.facet_le_of_mem_freeSet hj_f b₂).trans
    (Subcube.facet_le_of_mem_freeSet hi_f b₁)), ?_⟩
  have := c.isFiniteDim.dim_facet_of_mem_freeSet hi_f b₁
  have := (c.isFiniteDim.isFiniteDim_facet i b₁).dim_facet_of_mem_freeSet hj_f b₂
  have := c.dim_coe; omega
end CellsAndChains

section CoordPos
variable {ι : Type u} [LinearOrder ι]
/-- Position counter `pos(S, i) = #{j ∈ S | j < i}` counting elements of `S` strictly below `i`. -/
def coordPos (S : Finset ι) (i : ι) : ℕ := (S.filter (· < i)).card

/-- Definitional expansion of `CubicalComplex.coordPos`. -/
lemma coordPos_def (S : Finset ι) (i : ι) : coordPos S i = (S.filter (· < i)).card := rfl

/-- The position counter on the empty finset `∅` is `0`. -/
@[simp, grind =]
theorem coordPos_empty (i : ι) : coordPos (∅ : Finset ι) i = 0 := rfl

/-- The position counter of `i` in the singleton finset `{i}` is `0`. -/
@[simp]
theorem coordPos_singleton_self (i : ι) : coordPos ({i} : Finset ι) i = 0 := by
  rw [coordPos_def, Finset.filter_singleton, ite_eq_right (lt_irrefl i), Finset.card_empty]

/-- Erasing `i` itself from `S` leaves `coordPos S i` unchanged. -/
@[simp]
theorem coordPos_erase_self (S : Finset ι) (i : ι) : coordPos (S.erase i) i = coordPos S i := by
  rw [coordPos_def, coordPos_def, Finset.filter_erase]
  exact congrArg Finset.card
    (Finset.erase_eq_of_notMem fun h ↦ lt_irrefl i (Finset.mem_filter.mp h).2)

/-- Inserting `i` into `S` leaves `coordPos S i` unchanged. -/
@[simp]
theorem coordPos_insert_self (S : Finset ι) (i : ι) : coordPos (insert i S) i = coordPos S i := by
  rw [coordPos_def, coordPos_def, Finset.filter_insert, ite_eq_right (lt_irrefl i)]

/-- Removing an element `i ∈ S` with `i < j` decreases `coordPos S j` by `1`. -/
theorem coordPos_erase_lt {S : Finset ι} {i j : ι} (hi : i ∈ S) (hij : i < j) :
    coordPos (S.erase i) j + 1 = coordPos S j := by
  rw [coordPos_def, coordPos_def, Finset.filter_erase]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hi, hij⟩)

/-- Removing an element `j` with `i < j` leaves `coordPos S i` unchanged. -/
theorem coordPos_erase_gt (S : Finset ι) {i j : ι} (hij : i < j) :
    coordPos (S.erase j) i = coordPos S i := by
  rw [coordPos_def, coordPos_def, Finset.filter_erase]
  exact congrArg Finset.card
    (Finset.erase_eq_of_notMem fun h ↦ lt_asymm hij (Finset.mem_filter.mp h).2)

/-- Inserting `i ∉ S` with `j < i` leaves `coordPos S j` unchanged. -/
theorem coordPos_insert_gt (S : Finset ι) {i j : ι} (hji : j < i) :
    coordPos (insert i S) j = coordPos S j := by
  rw [coordPos_def, coordPos_def, Finset.filter_insert, ite_eq_right (lt_asymm hji)]

/-- Inserting `i ∉ S` with `i < j` increases `coordPos S j` by `1`. -/
theorem coordPos_insert_lt {S : Finset ι} {i j : ι} (hi : i ∉ S) (hij : i < j) :
    coordPos (insert i S) j = coordPos S j + 1 := by
  rw [coordPos_def, coordPos_def, Finset.filter_insert, ite_eq_left hij,
    Finset.card_insert_of_notMem (fun h ↦ hi (Finset.mem_filter.mp h).1)]
end CoordPos

section BoundaryAndHomology
variable {ι : Type u} [LinearOrder ι]
/-- Signed cubical boundary of a basis `(k + 1)`-cell `c : K.DimCell (k + 1)`, summing
`(-1) ^ pos(Free(c), i) • ([δ_{i, 1}(c)] - [δ_{i, 0}(c)])` over `i ∈ Free(c)`. -/
noncomputable def cubicalBoundaryCell (K : CubicalComplex ι) (R : Type v) [Ring R] {k : ℕ}
    (c : K.DimCell (k + 1)) : K.CubicalChain R k :=
  let S := c.isFiniteDim.freeFinset
  ∑ i ∈ S.attach, ((-1 : ℤ) ^ coordPos S i.val) •
    (Finsupp.single (facetDimCell c i.property true) 1 -
        Finsupp.single (facetDimCell c i.property false) 1)

/-- Definitional expansion of `CubicalComplex.cubicalBoundaryCell`. -/
lemma cubicalBoundaryCell_def (K : CubicalComplex ι) (R : Type v) [Ring R] {k : ℕ}
    (c : K.DimCell (k + 1)) : K.cubicalBoundaryCell R c = ∑ i ∈ c.isFiniteDim.freeFinset.attach,
      ((-1 : ℤ) ^ coordPos c.isFiniteDim.freeFinset i.val) •
        (Finsupp.single (facetDimCell c i.property true) 1 -
          Finsupp.single (facetDimCell c i.property false) 1) := rfl

/-- Signed cubical boundary operator `∂_k : C_{k + 1}(K; R) →ₗ[R] C_k(K; R)` extended `R`-linearly
from basis `(k + 1)`-cells. -/
noncomputable def cubicalBoundary (K : CubicalComplex ι) (R : Type v) [Ring R] (k : ℕ) :
    K.CubicalChain R (k + 1) →ₗ[R] K.CubicalChain R k :=
  Finsupp.linearCombination R (K.cubicalBoundaryCell R)

/-- Definitional expansion of `CubicalComplex.cubicalBoundary`. -/
lemma cubicalBoundary_def (K : CubicalComplex ι) (R : Type v) [Ring R] (k : ℕ) :
    K.cubicalBoundary R k = Finsupp.linearCombination R (K.cubicalBoundaryCell R) := rfl

/-- Action of `cubicalBoundary` on a single basis chain `Finsupp.single c r`. -/
@[simp, grind =]
theorem cubicalBoundary_single {K : CubicalComplex ι} (R : Type v) [Ring R] {k : ℕ}
    (c : K.DimCell (k + 1)) (r : R) :
    K.cubicalBoundary R k (Finsupp.single c r) = r • K.cubicalBoundaryCell R c := by
  rw [cubicalBoundary_def, Finsupp.linearCombination_single]

/-- Outgoing signed cubical boundary `∂_n^out`: `0` at `0` and `∂_{n - 1}` at `n = m + 1`. -/
noncomputable def cubicalOutBoundary (K : CubicalComplex ι) (R : Type v) [Ring R] :
    (n : ℕ) → K.CubicalChain R n →ₗ[R] K.PrevCubicalChain R n
  | 0 => 0
  | n + 1 => K.cubicalBoundary R n

/-- Definitional expansion of `CubicalComplex.cubicalOutBoundary`. -/
lemma cubicalOutBoundary_def (K : CubicalComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    K.cubicalOutBoundary R n = match n with | 0 => 0 | m + 1 => K.cubicalBoundary R m := rfl

/-- In degree `0`, `K.cubicalOutBoundary R 0` is the zero linear map. -/
@[simp, grind =]
theorem cubicalOutBoundary_zero (K : CubicalComplex ι) (R : Type v) [Ring R] :
    K.cubicalOutBoundary R 0 = 0 := rfl

/-- In positive degree `n + 1`, `K.cubicalOutBoundary R (n + 1)` is `K.cubicalBoundary R n`. -/
@[simp, grind =]
theorem cubicalOutBoundary_succ (K : CubicalComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    K.cubicalOutBoundary R (n + 1) = K.cubicalBoundary R n := rfl

/-- Additive commutative group structure on `ker ∂_n^out`. -/
noncomputable instance instAddCommGroupKerCubicalOutBoundary (K : CubicalComplex ι)
    (R : Type v) [Ring R] (n : ℕ) :
    AddCommGroup (LinearMap.ker (K.cubicalOutBoundary R n)) := Submodule.addCommGroup _

/-- The `n`-th cubical homology left `R`-module `H_n(K; R) = ker ∂_n^out ⧸ im ∂_n`. -/
abbrev CubicalHomology (K : CubicalComplex ι) (R : Type v) [Ring R] (n : ℕ) : Type (max u v) :=
  LinearMap.ker (K.cubicalOutBoundary R n) ⧸
    (LinearMap.range (K.cubicalBoundary R n)).comap
      (LinearMap.ker (K.cubicalOutBoundary R n)).subtype

/-- The `n`-th cubical Betti number `dim_D H_n(K; D)` of `K` over a division ring `D`. -/
noncomputable def bettiNumber (K : CubicalComplex ι) (D : Type v) [DivisionRing D] (n : ℕ) : ℕ :=
  Module.finrank D (K.CubicalHomology D n)

/-- Definitional expansion of `CubicalComplex.bettiNumber`. -/
lemma bettiNumber_def (K : CubicalComplex ι) (D : Type v) [DivisionRing D] (n : ℕ) :
    K.bettiNumber D n = Module.finrank D (K.CubicalHomology D n) := rfl

/-- The augmentation of the boundary of any `1`-chain vanishes: `ε ∘ ∂_0 = 0`. -/
@[simp, grind =]
theorem augmentation_comp_cubicalBoundary (K : CubicalComplex ι) (R : Type v) [Ring R] :
    (K.augmentation R).comp (K.cubicalBoundary R 0) = 0 := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    cubicalBoundary_single, one_smul, cubicalBoundaryCell_def, map_sum, map_zsmul, map_sub,
    augmentation_single, sub_self, smul_zero, Finset.sum_const_zero]

/-- Elementwise vanishing of `ε (∂_0 z) = 0` for every `1`-chain `z`. -/
@[simp]
theorem augmentation_cubicalBoundary_eq_zero {K : CubicalComplex ι} (R : Type v) [Ring R]
    (z : K.CubicalChain R 1) : K.augmentation R (K.cubicalBoundary R 0 z) = 0 :=
  LinearMap.congr_fun (K.augmentation_comp_cubicalBoundary R) z

private def boolSign : Bool → ℤ | true => 1 | false => -1

private theorem sub_single_eq_sum_bool {α : Type*} {R : Type v} [Ring R] (f : Bool → α) :
    Finsupp.single (f true) (1 : R) - Finsupp.single (f false) (1 : R) =
      ∑ b : Bool, boolSign b • Finsupp.single (f b) (1 : R) := by
  rw [Fintype.sum_bool]; simp [boolSign, sub_eq_add_neg]

/-- Square-zero identity `∂_k ∘ ∂_{k + 1} = 0` for the signed cubical boundary operator in every
degree `k` over any associative unital ring `R`. -/
@[simp, grind =]
theorem cubicalBoundary_comp_cubicalBoundary (K : CubicalComplex ι) (R : Type v) [Ring R]
    (k : ℕ) : (K.cubicalBoundary R k).comp (K.cubicalBoundary R (k + 1)) = 0 := by
  classical
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    cubicalBoundary_single, one_smul]
  set S := c.isFiniteDim.freeFinset
  have hcell : K.cubicalBoundaryCell R c = ∑ i ∈ S.attach, ∑ b₁ : Bool,
      (((-1 : ℤ) ^ coordPos S i.val * boolSign b₁) • Finsupp.single
          (facetDimCell c i.property b₁) 1) := by
    rw [cubicalBoundaryCell_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_single_eq_sum_bool (facetDimCell c i.property), Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_smul _ _ _).symm
  rw [hcell, map_sum]; simp only [map_sum, map_zsmul, cubicalBoundary_single, one_smul]
  let term (i j : {x // x ∈ S}) (b₁ b₂ : Bool) : K.CubicalChain R k :=
    if hij : i.val ≠ j.val then
      ((-1 : ℤ) ^ coordPos (S.erase i.val) j.val * boolSign b₂) •
        Finsupp.single (⟨((c : Subcube ι).facet i.val b₁).facet j.val b₂,
          (codimTwo_mem_and_dim c i.property j.property hij b₁ b₂).1,
          (codimTwo_mem_and_dim c i.property j.property hij b₁ b₂).2⟩ : K.DimCell k) (1 : R)
    else 0
  have hinner (i : {x // x ∈ S}) (b₁ : Bool) :
      K.cubicalBoundaryCell R (facetDimCell c i.property b₁) =
        ∑ j ∈ S.attach, ∑ b₂ : Bool, term i j b₁ b₂ := by
    rw [cubicalBoundaryCell_def]
    set S' := (facetDimCell c i.property b₁).isFiniteDim.freeFinset
    have hff : S' = S.erase i.val := freeFinset_facet c.isFiniteDim i.val b₁
    symm
    have hfilt : (∑ j ∈ S.attach, ∑ b₂ : Bool, term i j b₁ b₂) =
        ∑ j ∈ S.attach.filter (fun j ↦ i.val ≠ j.val), ∑ b₂ : Bool, term i j b₁ b₂ := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i.val ≠ j.val
      · rw [ite_eq_left hij]
      · simp_rw [term, dite_eq_right hij]; rw [ite_eq_right hij, Finset.sum_const_zero]
    rw [hfilt]
    refine Finset.sum_bij
      (fun (y : {x // x ∈ S}) (hy : y ∈ S.attach.filter (fun j ↦ i.val ≠ j.val)) ↦
        (⟨y.val, by rw [hff]; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.symm,
            y.property⟩⟩ :
          {x // x ∈ S'})) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : {x // x ∈ S'} ↦ z.val) h))
      (fun (x : {x // x ∈ S'}) _ ↦
        have hx : x.val ∈ S.erase i.val := by rw [← hff]; exact x.property
        ⟨⟨x.val, (Finset.mem_erase.mp hx).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_erase.mp hx).1.symm⟩, rfl⟩)
      (fun y hy ↦ ?_)
    have hij : i.val ≠ y.val := (Finset.mem_filter.mp hy).2
    have hy' : y.val ∈ S' := by rw [hff]; exact Finset.mem_erase.mpr ⟨hij.symm, y.property⟩
    dsimp only [term]
    rw [congrArg (coordPos · y.val) hff,
      sub_single_eq_sum_bool (facetDimCell (facetDimCell c i.property b₁) hy'), Finset.smul_sum]
    exact Finset.sum_congr rfl fun b₂ _ ↦ by rw [dite_eq_left hij, mul_smul]; rfl
  simp_rw [hinner, Finset.smul_sum]
  let U := S.attach ×ˢ (Finset.univ : Finset Bool)
  have hprod : (∑ i ∈ S.attach, ∑ b₁ : Bool, ∑ j ∈ S.attach, ∑ b₂ : Bool,
      ((-1 : ℤ) ^ coordPos S i.val * boolSign b₁) • term i j b₁ b₂) =
      ∑ x ∈ U ×ˢ U, ((-1 : ℤ) ^ coordPos S x.1.1.val * boolSign x.1.2) •
        term x.1.1 x.2.1 x.1.2 x.2.2 := by
    rw [Finset.sum_product, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_product]
  rw [hprod]
  refine Finset.sum_involution (fun x _ ↦ (x.2, x.1)) (fun x _ ↦ ?_) (fun x _ hne hswap ↦ ?_)
    (fun x hx ↦ Finset.mem_product.mpr ⟨(Finset.mem_product.mp hx).2, (Finset.mem_product.mp hx).1⟩)
    (fun ⟨_, _⟩ _ ↦ rfl)
  · rcases x with ⟨⟨i, b₁⟩, ⟨j, b₂⟩⟩; dsimp only [term]
    by_cases hij : i.val ≠ j.val
    · rw [dite_eq_left hij, dite_eq_left hij.symm, smul_smul, smul_smul,
        show (⟨((c : Subcube ι).facet j.val b₂).facet i.val b₁,
          (codimTwo_mem_and_dim c j.property i.property hij.symm b₂ b₁).1,
          (codimTwo_mem_and_dim c j.property i.property hij.symm b₂ b₁).2⟩ : K.DimCell k) =
          ⟨((c : Subcube ι).facet i.val b₁).facet j.val b₂,
            (codimTwo_mem_and_dim c i.property j.property hij b₁ b₂).1,
            (codimTwo_mem_and_dim c i.property j.property hij b₁ b₂).2⟩ from
          DimCell.ext (Subcube.facet_comm hij.symm b₂ b₁), ← add_smul]
      suffices hcoef :
          ((-1 : ℤ) ^ coordPos S i.val * boolSign b₁) *
            ((-1 : ℤ) ^ coordPos (S.erase i.val) j.val * boolSign b₂) +
          ((-1 : ℤ) ^ coordPos S j.val * boolSign b₂) *
            ((-1 : ℤ) ^ coordPos (S.erase j.val) i.val * boolSign b₁) = 0 by rw [hcoef, zero_smul]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [← coordPos_erase_lt i.property hlt, coordPos_erase_gt S hlt, pow_add, pow_one]; ring
      · rw [← coordPos_erase_lt j.property hgt, coordPos_erase_gt S hgt, pow_add, pow_one]; ring
    · rw [dite_eq_right hij, dite_eq_right (fun h ↦ hij h.symm), smul_zero, smul_zero, add_zero]
  · rcases x with ⟨⟨i, b₁⟩, ⟨j, b₂⟩⟩; dsimp only [term] at hne hswap
    by_cases hij : i.val ≠ j.val
    · exact hij (congrArg (fun p ↦ p.1.1.val) hswap).symm
    · rw [dite_eq_right hij, smul_zero] at hne; exact (hne rfl).elim

/-- Elementwise square-zero identity `∂_k (∂_{k + 1} z) = 0` for any `(k + 2)`-chain `z`. -/
@[simp]
theorem cubicalBoundary_cubicalBoundary_eq_zero {K : CubicalComplex ι} (R : Type v) [Ring R]
    (k : ℕ) (z : K.CubicalChain R (k + 2)) :
    K.cubicalBoundary R k (K.cubicalBoundary R (k + 1) z) = 0 :=
  LinearMap.congr_fun (K.cubicalBoundary_comp_cubicalBoundary R k) z

/-- The outgoing boundary composed with the incoming boundary vanishes in every degree `n`. -/
@[simp, grind =]
theorem cubicalOutBoundary_comp_cubicalBoundary (K : CubicalComplex ι) (R : Type v) [Ring R] :
    (n : ℕ) → (K.cubicalOutBoundary R n).comp (K.cubicalBoundary R n) = 0
  | 0 => rfl
  | n + 1 => K.cubicalBoundary_comp_cubicalBoundary R n

/-- Every `n`-boundary lies in the kernel of the outgoing boundary `∂_n^out`. -/
theorem cubicalBoundary_le_ker_cubicalOutBoundary (K : CubicalComplex ι) (R : Type v) [Ring R]
    (n : ℕ) : LinearMap.range (K.cubicalBoundary R n) ≤ LinearMap.ker (K.cubicalOutBoundary R n) :=
  LinearMap.range_le_ker_iff.mpr (K.cubicalOutBoundary_comp_cubicalBoundary R n)

/-- Subcomplex chain inclusions commute with the signed cubical boundary operators `∂_k`. -/
@[simp, grind =]
theorem cubicalBoundary_comp_chainInclusion (R : Type v) [Ring R] {K L : CubicalComplex ι}
    (hKL : K ≤ L) (k : ℕ) :
    (L.cubicalBoundary R k).comp (chainInclusion R hKL (k + 1)) =
      (chainInclusion R hKL k).comp (K.cubicalBoundary R k) := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, chainInclusion_single,
    cubicalBoundary_single, one_smul, cubicalBoundaryCell_def, map_sum, map_zsmul, map_sub]
  have hff : (dimCellInclusion hKL c).isFiniteDim.freeFinset = c.isFiniteDim.freeFinset := by
    ext a; exact (Subcube.mem_freeFinset_iff _).trans (Subcube.mem_freeFinset_iff _).symm
  refine Finset.sum_bij
    (fun (x : {a // a ∈ (dimCellInclusion hKL c).isFiniteDim.freeFinset}) _ ↦
      (⟨x.val, (Subcube.mem_freeFinset_iff c.isFiniteDim).mpr
        ((Subcube.mem_freeFinset_iff (dimCellInclusion hKL c).isFiniteDim).mp x.property)⟩ :
          {a // a ∈ c.isFiniteDim.freeFinset}))
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : {a // a ∈ c.isFiniteDim.freeFinset} ↦ z.val) h))
    (fun (y : {a // a ∈ c.isFiniteDim.freeFinset}) _ ↦
      ⟨⟨y.val, (Subcube.mem_freeFinset_iff (dimCellInclusion hKL c).isFiniteDim).mpr
        ((Subcube.mem_freeFinset_iff c.isFiniteDim).mp y.property)⟩, Finset.mem_attach _ _, rfl⟩)
    (fun x _ ↦ ?_)
  dsimp only; rw [congrArg (coordPos · x.val) hff]; rfl

/-- Elementwise commutation of `chainInclusion` with `cubicalBoundary`. -/
theorem chainInclusion_cubicalBoundary (R : Type v) [Ring R] {K L : CubicalComplex ι}
    (hKL : K ≤ L) (k : ℕ) (z : K.CubicalChain R (k + 1)) :
    chainInclusion R hKL k (K.cubicalBoundary R k z) =
      L.cubicalBoundary R k (chainInclusion R hKL (k + 1) z) :=
  (LinearMap.congr_fun (cubicalBoundary_comp_chainInclusion R hKL k) z).symm

/-- Functorial `R`-linear homomorphism `H_n(K; R) →ₗ[R] H_n(L; R)` induced by `K ≤ L`. -/
noncomputable def homologyMap (R : Type v) [Ring R] {K L : CubicalComplex ι} (hKL : K ≤ L)
    (n : ℕ) : K.CubicalHomology R n →ₗ[R] L.CubicalHomology R n :=
  Submodule.mapQ _ _
    { toFun := fun z ↦ ⟨chainInclusion R hKL n z.val, by
        cases n with
        | zero => simp
        | succ m =>
          change L.cubicalBoundary R m (chainInclusion R hKL (m + 1) z.val) = 0
          have hz : K.cubicalBoundary R m z.val = 0 := z.property
          rw [← chainInclusion_cubicalBoundary R hKL m z.val, hz, map_zero]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (chainInclusion R hKL n) x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext (map_smul (chainInclusion R hKL n) r x.val) }
    (by rintro ⟨z, hz⟩ ⟨w, rfl⟩
        exact ⟨chainInclusion R hKL (n + 1) w, (chainInclusion_cubicalBoundary R hKL n w).symm⟩)

/-- Identity subcomplex inclusion induces the identity map on `CubicalHomology`. -/
@[simp]
theorem homologyMap_refl (K : CubicalComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    homologyMap R (le_refl K) n = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z ↦ ?_); simp [homologyMap]

/-- Composition of subcomplex inclusions `K ≤ L ≤ N` induces the composite map on
`CubicalHomology`. -/
theorem homologyMap_trans (R : Type v) [Ring R] {K L N : CubicalComplex ι}
    (hKL : K ≤ L) (hLN : L ≤ N) (n : ℕ) :
    homologyMap R (hKL.trans hLN) n = (homologyMap R hLN n).comp (homologyMap R hKL n) := by
  rw [homologyMap, homologyMap, homologyMap, ← Submodule.mapQ_comp]; congr 1
  exact LinearMap.ext fun z ↦ Subtype.ext (LinearMap.congr_fun (chainInclusion_trans R hKL hLN n) _)

/-- Construct `H_0(K; R) ≃ₗ[R] R` via `K.augmentation R` whenever `K` has a `0`-cell and
`im ∂_0 = ker ε`. -/
noncomputable def homologyZeroEquivOfRangeEqKerAugmentation {K : CubicalComplex ι}
    (R : Type v) [Ring R] (v₀ : K.DimCell 0)
    (hrange : LinearMap.range (K.cubicalBoundary R 0) = LinearMap.ker (K.augmentation R)) :
    K.CubicalHomology R 0 ≃ₗ[R] R :=
  let hker_out : LinearMap.ker (K.cubicalOutBoundary R 0) = ⊤ := by ext x; simp
  let eTop : (LinearMap.ker (K.cubicalOutBoundary R 0) : Type (max u v)) ≃ₗ[R]
      K.CubicalChain R 0 :=
    { toFun := Subtype.val, invFun := fun z ↦ ⟨z, hker_out ▸ Submodule.mem_top⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  (Submodule.Quotient.equiv _ (LinearMap.ker (K.augmentation R)) eTop (by
    ext x; rw [Submodule.mem_map, LinearMap.mem_ker]
    refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨⟨x, hker_out ▸ Submodule.mem_top⟩, ?_, rfl⟩⟩
    · subst hxy; rw [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker] at hy
      exact hy
    · rw [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker]; exact hx)).trans
    ((K.augmentation R).quotKerEquivOfSurjective fun r ↦
      ⟨Finsupp.single v₀ r, K.augmentation_single R v₀ r⟩)
end BoundaryAndHomology
end CubicalComplex
