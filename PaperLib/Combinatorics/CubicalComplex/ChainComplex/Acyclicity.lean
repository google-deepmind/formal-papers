module

public import PaperLib.Combinatorics.CubicalComplex.ChainComplex.Basic

/-!
# Prism Contraction and Acyclicity of Closed Cubes

Single-coordinate facet retractions and prism chain homotopies on closed cubes `□(c)` over
arbitrary associative unital rings `R`, establishing exactness (`ker ∂_k = im ∂_{k + 1}`,
`im ∂_0 = ker ε`) and acyclicity (`H_{k + 1}(□(c); R) = 0`, `H_0(□(c); R) ≃ₗ[R] R`) for every
finite-dimensional subcube `c`.

## Main declarations

- `CubicalComplex.facetFalseDimCell`, `CubicalComplex.prismRetractToFacet`,
  `CubicalComplex.prismRetract`, `CubicalComplex.prismExtendDimCell`: single-coordinate facet
  retractions and prism cell extensions on closed cubes `cube c hc`.
- `CubicalComplex.prismHomotopy`, `CubicalComplex.cubicalBoundary_comp_prismHomotopy_zero`,
  `CubicalComplex.cubicalBoundary_comp_prismHomotopy_succ`,
  `CubicalComplex.cubicalBoundary_comp_prismRetract`,
  `CubicalComplex.cubicalBoundary_comp_prismRetractToFacet`: single-coordinate prism chain homotopy
  identities and chain-map properties on `cube c hc`.
- `CubicalComplex.ker_cubicalBoundary_cube_eq_range`,
  `CubicalComplex.subsingleton_cubicalHomology_cube_succ`,
  `CubicalComplex.range_cubicalBoundary_zero_cube_eq_ker_augmentation`,
  `CubicalComplex.cubicalHomologyZeroCubeEquiv`: exactness and acyclicity of closed cubes over any
  associative unital ring.

## References

* Hehui Wu, Ningyuan Yang, *A Chain-Level Borsuk--Ulam Obstruction Proof of Norine's
  Antipodal-Coloring Conjecture*, arXiv:2607.19276 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
universe u v

namespace CubicalComplex

section PrismRetract
variable {ι : Type u}
/-- Package `δ_{i, 0}(e)` as an `n`-cell of `□(δ_{i, 0}(c))` when `e(i) = some b`. -/
noncomputable def facetFalseDimCell {c : Subcube ι} (hc : c.IsFiniteDim) {i : ι} {n : ℕ}
    (e : (cube c hc).DimCell n) {b : Bool} (hei : (e : Subcube ι) i = some b) :
    (cube (c.facet i false) (hc.isFiniteDim_facet i false)).DimCell n :=
  ⟨(e : Subcube ι).facet i false, mem_cube_iff.mpr (by
      rw [Subcube.le_iff]; intro j b' hcj; by_cases hji : j = i
      · subst hji; rw [Subcube.facet_apply_self] at hcj ⊢; exact hcj
      · rw [Subcube.facet_apply_of_ne hji] at hcj ⊢
        exact Subcube.le_iff.mp (mem_cube_iff.mp e.mem) j b' hcj),
    by
      have hni : i ∉ (e : Subcube ι).freeSet := by simp [hei]
      rw [Subcube.dim_def, Subcube.freeSet_facet,
        sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hni), ← Subcube.dim_def, e.dim_coe]⟩

/-- Underlying subcube of `facetFalseDimCell hc e hei` is `(e : Subcube ι).facet i false`. -/
@[simp, grind =]
theorem coe_facetFalseDimCell {c : Subcube ι} (hc : c.IsFiniteDim) {i : ι} {n : ℕ}
    (e : (cube c hc).DimCell n) {b : Bool} (hei : (e : Subcube ι) i = some b) :
    (facetFalseDimCell hc e hei : Subcube ι) = (e : Subcube ι).facet i false := rfl

/-- Single-coordinate facet retraction `C_n(□(c); R) →ₗ[R] C_n(□(δ_{i, 0}(c)); R)` sending `[e]`
to `[δ_{i, 0}(e)]` when `e(i) ∈ {0, 1}` and to `0` when `e(i) = *`. -/
noncomputable def prismRetractToFacet (R : Type v) [Semiring R] {c : Subcube ι}
    (hc : c.IsFiniteDim) (i : ι) (n : ℕ) :
    (cube c hc).CubicalChain R n →ₗ[R]
      (cube (c.facet i false) (hc.isFiniteDim_facet i false)).CubicalChain R n :=
  Finsupp.linearCombination R fun e ↦ match hei : (e : Subcube ι) i with
    | none => 0
    | some _ => Finsupp.single (facetFalseDimCell hc e hei) (1 : R)

/-- Single-coordinate facet retraction `ρ_i : C_n(□(c); R) →ₗ[R] C_n(□(c); R)` factoring through
`C_n(□(δ_{i, 0}(c)); R)`. -/
noncomputable def prismRetract (R : Type v) [Semiring R] {c : Subcube ι} (hc : c.IsFiniteDim)
    {i : ι} (hi : i ∈ c.freeSet) (n : ℕ) :
    (cube c hc).CubicalChain R n →ₗ[R] (cube c hc).CubicalChain R n :=
  let hle : cube (c.facet i false) (hc.isFiniteDim_facet i false) ≤ cube c hc :=
    cube_le_iff.mpr (mem_cube_iff.mpr (Subcube.facet_le_of_mem_freeSet hi false))
  (chainInclusion R hle n).comp (prismRetractToFacet R hc i n)

/-- Definitional expansion of `CubicalComplex.prismRetract`. -/
lemma prismRetract_def (R : Type v) [Semiring R] {c : Subcube ι} (hc : c.IsFiniteDim)
    {i : ι} (hi : i ∈ c.freeSet) (n : ℕ) : prismRetract R hc hi n =
      (chainInclusion R (K := cube (c.facet i false) (hc.isFiniteDim_facet i false))
        (cube_le_iff.mpr (mem_cube_iff.mpr (Subcube.facet_le_of_mem_freeSet hi false))) n).comp
        (prismRetractToFacet R hc i n) := rfl

private theorem prismRetractToFacet_single_of_eq_none (R : Type v) [Semiring R] {c : Subcube ι}
    (hc : c.IsFiniteDim) (i : ι) {n : ℕ}
    (e : (cube c hc).DimCell n) (hei : (e : Subcube ι) i = none) (r : R) :
    prismRetractToFacet R hc i n (Finsupp.single e r) = 0 := by
  rw [prismRetractToFacet, Finsupp.linearCombination_single]; split
  · exact smul_zero r
  · rename_i b hb; exact (Option.some_ne_none b (hb.symm.trans hei)).elim

private theorem prismRetractToFacet_single_of_eq_some (R : Type v) [Semiring R] {c : Subcube ι}
    (hc : c.IsFiniteDim) (i : ι) {n : ℕ}
    (e : (cube c hc).DimCell n) {b : Bool} (hei : (e : Subcube ι) i = some b) (r : R) :
    prismRetractToFacet R hc i n (Finsupp.single e r) =
      Finsupp.single (facetFalseDimCell hc e hei) r := by
  rw [prismRetractToFacet, Finsupp.linearCombination_single]; split
  · rename_i hnone; exact (Option.some_ne_none b (hei.symm.trans hnone)).elim
  · rw [Finsupp.smul_single, smul_eq_mul, mul_one]; rfl

private theorem prismRetract_single_of_eq_none (R : Type v) [Semiring R] {c : Subcube ι}
    (hc : c.IsFiniteDim) {i : ι} (hi : i ∈ c.freeSet) {n : ℕ}
    (e : (cube c hc).DimCell n) (hei : (e : Subcube ι) i = none) (r : R) :
    prismRetract R hc hi n (Finsupp.single e r) = 0 := by
  rw [prismRetract_def, LinearMap.comp_apply, prismRetractToFacet_single_of_eq_none R hc i e hei,
    map_zero]

private theorem prismRetract_single_of_eq_some (R : Type v) [Semiring R] {c : Subcube ι}
    (hc : c.IsFiniteDim) {i : ι} (hi : i ∈ c.freeSet) {n : ℕ}
    (e : (cube c hc).DimCell n) {b : Bool} (hei : (e : Subcube ι) i = some b) (r : R) :
    prismRetract R hc hi n (Finsupp.single e r) =
      Finsupp.single (dimCellInclusion
        (cube_le_iff.mpr (mem_cube_iff.mpr (Subcube.facet_le_of_mem_freeSet hi false)))
        (facetFalseDimCell hc e hei)) r := by
  rw [prismRetract_def, LinearMap.comp_apply, prismRetractToFacet_single_of_eq_some R hc i e hei,
    chainInclusion_single]

/-- `prismRetractToFacet` is a left inverse to the subcomplex chain inclusion from
`cube (c.facet i false) _` into `cube c hc`. -/
@[simp, grind =]
theorem prismRetractToFacet_comp_chainInclusion (R : Type v) [Semiring R] {c : Subcube ι}
    (hc : c.IsFiniteDim) {i : ι} (hi : i ∈ c.freeSet) (n : ℕ) :
    (prismRetractToFacet R hc i n).comp
      (chainInclusion R (K := cube (c.facet i false) (hc.isFiniteDim_facet i false))
        (cube_le_iff.mpr (mem_cube_iff.mpr (Subcube.facet_le_of_mem_freeSet hi false))) n) =
      LinearMap.id := by
  refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, chainInclusion_single,
    LinearMap.id_apply]
  let hle : cube (c.facet i false) (hc.isFiniteDim_facet i false) ≤ cube c hc :=
    cube_le_iff.mpr (mem_cube_iff.mpr (Subcube.facet_le_of_mem_freeSet hi false))
  have hei : (dimCellInclusion hle e : Subcube ι) i = some false :=
    Subcube.le_iff.mp (mem_cube_iff.mp e.mem) i false (Subcube.facet_apply_self c i false)
  rw [prismRetractToFacet_single_of_eq_some R hc i (dimCellInclusion hle e) hei]
  exact congrArg (Finsupp.single · 1) (DimCell.ext (Subcube.facet_eq_self_of_apply_eq_some hei))

/-- `prismRetract` acts as the identity on chains supported in `cube (c.facet i false) _`. -/
theorem prismRetract_comp_chainInclusion (R : Type v) [Semiring R] {c : Subcube ι}
    (hc : c.IsFiniteDim) {i : ι} (hi : i ∈ c.freeSet) (n : ℕ) :
    (prismRetract R hc hi n).comp
      (chainInclusion R (K := cube (c.facet i false) (hc.isFiniteDim_facet i false))
        (cube_le_iff.mpr (mem_cube_iff.mpr (Subcube.facet_le_of_mem_freeSet hi false))) n) =
      chainInclusion R (K := cube (c.facet i false) (hc.isFiniteDim_facet i false))
        (cube_le_iff.mpr (mem_cube_iff.mpr (Subcube.facet_le_of_mem_freeSet hi false))) n := by
  rw [prismRetract_def, LinearMap.comp_assoc, prismRetractToFacet_comp_chainInclusion R hc hi n,
    LinearMap.comp_id]

/-- `prismRetractToFacet` preserves the degree-`0` augmentation map. -/
@[simp, grind =]
theorem augmentation_comp_prismRetractToFacet (R : Type v) [Semiring R] {c : Subcube ι}
    (hc : c.IsFiniteDim) (i : ι) :
    ((cube (c.facet i false) (hc.isFiniteDim_facet i false)).augmentation R).comp
      (prismRetractToFacet R hc i 0) = (cube c hc).augmentation R := by
  refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, augmentation_single]
  obtain ⟨x, hx⟩ := e.isFiniteDim.dim_eq_zero_iff.mp e.dim_coe
  have hei : (e : Subcube ι) i = some (x i) := by rw [hx, Subcube.vertex_apply]
  rw [prismRetractToFacet_single_of_eq_some R hc i e hei, augmentation_single]

/-- `prismRetract` preserves the degree-`0` augmentation map `ε ∘ ρ_i = ε`. -/
@[simp, grind =]
theorem augmentation_comp_prismRetract (R : Type v) [Semiring R] {c : Subcube ι}
    (hc : c.IsFiniteDim) {i : ι} (hi : i ∈ c.freeSet) :
    ((cube c hc).augmentation R).comp (prismRetract R hc hi 0) = (cube c hc).augmentation R := by
  rw [prismRetract_def, ← LinearMap.comp_assoc, augmentation_comp_chainInclusion,
    augmentation_comp_prismRetractToFacet]

/-- Package `e.prismExtend i` as an `(n + 1)`-cell of `□(c)` when `e(i) = some true`. -/
noncomputable def prismExtendDimCell {c : Subcube ι} (hc : c.IsFiniteDim) {i : ι}
    (hi : i ∈ c.freeSet) {n : ℕ} (e : (cube c hc).DimCell n)
    (hei : (e : Subcube ι) i = some true) : (cube c hc).DimCell (n + 1) :=
  have hni : i ∉ (e : Subcube ι).freeSet := by simp [hei]
  ⟨(e : Subcube ι).prismExtend i,
    mem_cube_iff.mpr (Subcube.prismExtend_le (mem_cube_iff.mp e.mem) hi),
    (e.isFiniteDim.dim_prismExtend_of_notMem_freeSet hni).trans (congrArg (· + 1) e.dim_coe)⟩

/-- Underlying subcube of `prismExtendDimCell hc hi e hei` is `(e : Subcube ι).prismExtend i`. -/
@[simp, grind =]
theorem coe_prismExtendDimCell {c : Subcube ι} (hc : c.IsFiniteDim) {i : ι} (hi : i ∈ c.freeSet)
    {n : ℕ} (e : (cube c hc).DimCell n) (hei : (e : Subcube ι) i = some true) :
    (prismExtendDimCell hc hi e hei : Subcube ι) = (e : Subcube ι).prismExtend i := rfl

private theorem freeFinset_facet [DecidableEq ι] {c : Subcube ι} (hc : c.IsFiniteDim)
    (i : ι) (b : Bool) : (hc.isFiniteDim_facet i b).freeFinset = hc.freeFinset.erase i := by
  ext j; rw [Subcube.mem_freeFinset_iff, Finset.mem_erase, Subcube.mem_freeFinset_iff]
  by_cases hji : j = i
  · subst hji; simp
  · simp [Subcube.facet_apply_of_ne hji, hji]

private theorem freeFinset_prismExtend [DecidableEq ι] {e : Subcube ι} (he : e.IsFiniteDim)
    (i : ι) : (he.prismExtend i).freeFinset = insert i he.freeFinset := by
  ext j; rw [Subcube.mem_freeFinset_iff, Finset.mem_insert, Subcube.mem_freeFinset_iff]
  by_cases hji : j = i
  · subst hji; simp
  · simp [Subcube.prismExtend_apply_of_ne hji, hji]

private theorem chainInclusion_injective (R : Type v) [Semiring R] {K L : CubicalComplex ι}
    (hKL : K ≤ L) (n : ℕ) : Function.Injective (chainInclusion R hKL n) := by
  rw [chainInclusion_def]
  exact Finsupp.mapDomain_injective fun _ _ h ↦
    DimCell.ext (congrArg (fun d : L.DimCell n ↦ d.subcube) h)
end PrismRetract

section PrismHomotopyAndAcyclicity
variable {ι : Type u} [LinearOrder ι]
/-- Single-coordinate prism chain homotopy `h_i : C_n(□(c); R) →ₗ[R] C_{n + 1}(□(c); R)` sending
`[e]` to `(-1) ^ pos(Free(e), i) • [prismExtend e i]` when `e(i) = 1` (`some true`) and to `0`
when `e(i) ∈ {0, *}`. -/
noncomputable def prismHomotopy (R : Type v) [Ring R] {c : Subcube ι} (hc : c.IsFiniteDim)
    {i : ι} (hi : i ∈ c.freeSet) (n : ℕ) :
    (cube c hc).CubicalChain R n →ₗ[R] (cube c hc).CubicalChain R (n + 1) :=
  Finsupp.linearCombination R fun e ↦ match hei : (e : Subcube ι) i with
    | some true =>
      ((-1 : ℤ) ^ coordPos e.isFiniteDim.freeFinset i) •
        Finsupp.single (prismExtendDimCell hc hi e hei) (1 : R)
    | some false => 0
    | none => 0

private theorem prismHomotopy_single_of_eq_some_true (R : Type v) [Ring R] {c : Subcube ι}
    (hc : c.IsFiniteDim) {i : ι} (hi : i ∈ c.freeSet) {n : ℕ}
    (e : (cube c hc).DimCell n) (hei : (e : Subcube ι) i = some true) (r : R) :
    prismHomotopy R hc hi n (Finsupp.single e r) =
      r • (((-1 : ℤ) ^ coordPos e.isFiniteDim.freeFinset i) •
        Finsupp.single (prismExtendDimCell hc hi e hei) (1 : R)) := by
  rw [prismHomotopy, Finsupp.linearCombination_single]; congr 1; split
  · rfl
  · rename_i h; cases hei.symm.trans h
  · rename_i h; cases hei.symm.trans h

private theorem prismHomotopy_single_of_eq_some_false (R : Type v) [Ring R] {c : Subcube ι}
    (hc : c.IsFiniteDim) {i : ι} (hi : i ∈ c.freeSet) {n : ℕ}
    (e : (cube c hc).DimCell n) (hei : (e : Subcube ι) i = some false) (r : R) :
    prismHomotopy R hc hi n (Finsupp.single e r) = 0 := by
  rw [prismHomotopy, Finsupp.linearCombination_single]; split
  · rename_i h; cases hei.symm.trans h
  · exact smul_zero r
  · exact smul_zero r

private theorem prismHomotopy_single_of_eq_none (R : Type v) [Ring R] {c : Subcube ι}
    (hc : c.IsFiniteDim) {i : ι} (hi : i ∈ c.freeSet) {n : ℕ}
    (e : (cube c hc).DimCell n) (hei : (e : Subcube ι) i = none) (r : R) :
    prismHomotopy R hc hi n (Finsupp.single e r) = 0 := by
  rw [prismHomotopy, Finsupp.linearCombination_single]; split
  · rename_i h; cases hei.symm.trans h
  · exact smul_zero r
  · exact smul_zero r

/-- Degree-`0` prism homotopy identity `∂_0 ∘ h_i = id - ρ_i` on `C_0(□(c); R)`. -/
theorem cubicalBoundary_comp_prismHomotopy_zero (R : Type v) [Ring R] {c : Subcube ι}
    (hc : c.IsFiniteDim) {i : ι} (hi : i ∈ c.freeSet) :
    ((cube c hc).cubicalBoundary R 0).comp (prismHomotopy R hc hi 0) =
      LinearMap.id - prismRetract R hc hi 0 := by
  classical
  refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
    LinearMap.id_apply]
  have hempty : e.isFiniteDim.freeFinset = ∅ :=
    Finset.card_eq_zero.mp (e.isFiniteDim.card_freeFinset.trans e.dim_coe)
  cases hei : (e : Subcube ι) i with
  | none =>
    exact (Finset.notMem_empty i (hempty ▸ (Subcube.mem_freeFinset_iff _).mpr hei)).elim
  | some b =>
    cases b with
    | false =>
      rw [prismHomotopy_single_of_eq_some_false R hc hi e hei, map_zero,
        prismRetract_single_of_eq_some R hc hi e hei,
        show dimCellInclusion _ (facetFalseDimCell hc e hei) = e from
          DimCell.ext (Subcube.facet_eq_self_of_apply_eq_some hei), sub_self]
    | true =>
      rw [prismHomotopy_single_of_eq_some_true R hc hi e hei, one_smul,
        prismRetract_single_of_eq_some R hc hi e hei]
      set e' := prismExtendDimCell hc hi e hei
      rw [show coordPos e.isFiniteDim.freeFinset i = 0 by rw [hempty, coordPos_empty], pow_zero,
        one_smul, cubicalBoundary_single, one_smul, cubicalBoundaryCell_def]
      have hff : e'.isFiniteDim.freeFinset = {i} :=
        (freeFinset_prismExtend e.isFiniteDim i).trans (by rw [hempty]; rfl)
      have hi_mem : i ∈ e'.isFiniteDim.freeFinset := hff ▸ Finset.mem_singleton_self i
      rw [Finset.sum_eq_single ⟨i, hi_mem⟩
        (fun x _ hne ↦ (hne (Subtype.ext (Finset.mem_singleton.mp (hff ▸ x.property)))).elim)
        (fun h ↦ (h (Finset.mem_attach _ _)).elim)]
      dsimp only
      rw [show coordPos e'.isFiniteDim.freeFinset i = 0 by rw [hff, coordPos_singleton_self],
        pow_zero, one_smul,
        show facetDimCell e' hi_mem true = e from DimCell.ext
          ((Subcube.facet_prismExtend_self _ i true).trans
            (Subcube.facet_eq_self_of_apply_eq_some hei)),
        show facetDimCell e' hi_mem false = dimCellInclusion _ (facetFalseDimCell hc e hei) from
          DimCell.ext (Subcube.facet_prismExtend_self _ i false)]

/-- Positive-degree prism homotopy identity `∂_{n + 1} ∘ h_i + h_i ∘ ∂_n = id - ρ_i` on
`C_{n + 1}(□(c); R)` for all `n ≥ 0`. -/
theorem cubicalBoundary_comp_prismHomotopy_succ (R : Type v) [Ring R] {c : Subcube ι}
    (hc : c.IsFiniteDim) {i : ι} (hi : i ∈ c.freeSet) (n : ℕ) :
    ((cube c hc).cubicalBoundary R (n + 1)).comp (prismHomotopy R hc hi (n + 1)) +
      (prismHomotopy R hc hi n).comp ((cube c hc).cubicalBoundary R n) =
      LinearMap.id - prismRetract R hc hi (n + 1) := by
  classical
  refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    LinearMap.sub_apply, LinearMap.id_apply]
  set S := e.isFiniteDim.freeFinset
  cases hei : (e : Subcube ι) i with
  | none =>
    rw [prismHomotopy_single_of_eq_none R hc hi e hei, map_zero, zero_add,
      prismRetract_single_of_eq_none R hc hi e hei, sub_zero,
      cubicalBoundary_single, one_smul, cubicalBoundaryCell_def, map_sum]
    have hiS : i ∈ S := (Subcube.mem_freeFinset_iff e.isFiniteDim).mpr hei
    rw [Finset.sum_eq_single ⟨i, hiS⟩]
    · simp only [map_zsmul, map_sub]
      have hf0 : ((facetDimCell e hiS false : Subcube ι) i) = some false :=
        Subcube.facet_apply_self _ i false
      have hf1 : ((facetDimCell e hiS true : Subcube ι) i) = some true :=
        Subcube.facet_apply_self _ i true
      have hp : coordPos (facetDimCell e hiS true).isFiniteDim.freeFinset i = coordPos S i :=
        (congrArg (coordPos · i) (freeFinset_facet e.isFiniteDim i true)).trans
          (coordPos_erase_self S i)
      rw [prismHomotopy_single_of_eq_some_false R hc hi _ hf0, sub_zero,
        prismHomotopy_single_of_eq_some_true R hc hi _ hf1, one_smul, hp,
        smul_smul, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), one_smul]
      exact congrArg (Finsupp.single · 1) (DimCell.ext
        (Subcube.prismExtend_facet_self_of_mem_freeSet (Subcube.mem_freeSet_iff.mpr hei) true))
    · intro j _ hji; have hjne : j.val ≠ i := fun h ↦ hji (Subtype.ext h)
      simp only [map_zsmul, map_sub]
      rw [prismHomotopy_single_of_eq_none R hc hi _
          ((Subcube.facet_apply_of_ne hjne.symm true).trans hei),
        prismHomotopy_single_of_eq_none R hc hi _
          ((Subcube.facet_apply_of_ne hjne.symm false).trans hei), sub_self, smul_zero]
    · exact fun h ↦ (h (Finset.mem_attach _ _)).elim
  | some b =>
    cases b with
    | false =>
      rw [prismHomotopy_single_of_eq_some_false R hc hi e hei, map_zero, zero_add,
        prismRetract_single_of_eq_some R hc hi e hei,
        show dimCellInclusion _ (facetFalseDimCell hc e hei) = e from
          DimCell.ext (Subcube.facet_eq_self_of_apply_eq_some hei),
        sub_self, cubicalBoundary_single, one_smul, cubicalBoundaryCell_def, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hjne : j.val ≠ i := fun h ↦ by
        have hm := (Subcube.mem_freeFinset_iff e.isFiniteDim).mp j.property; rw [h, hei] at hm;
            cases hm
      simp only [map_zsmul, map_sub]
      rw [prismHomotopy_single_of_eq_some_false R hc hi _
          ((Subcube.facet_apply_of_ne hjne.symm true).trans hei),
        prismHomotopy_single_of_eq_some_false R hc hi _
          ((Subcube.facet_apply_of_ne hjne.symm false).trans hei), sub_self, smul_zero]
    | true =>
      have hniS : i ∉ S := fun h ↦ by
        have hm := (Subcube.mem_freeFinset_iff e.isFiniteDim).mp h; rw [hei] at hm; cases hm
      rw [prismHomotopy_single_of_eq_some_true R hc hi e hei, one_smul,
        prismRetract_single_of_eq_some R hc hi e hei]
      set e' := prismExtendDimCell hc hi e hei
      rw [map_zsmul, cubicalBoundary_single, one_smul, cubicalBoundary_single, one_smul]
      have hff' : e'.isFiniteDim.freeFinset = insert i S := freeFinset_prismExtend e.isFiniteDim i
      have hi_mem' : i ∈ e'.isFiniteDim.freeFinset := hff' ▸ Finset.mem_insert_self i S
      rw [cubicalBoundaryCell_def (cube c hc) R e',
        ← Finset.add_sum_erase _ _ (Finset.mem_attach _ ⟨i, hi_mem'⟩), smul_add]
      have hterm_i :
          ((-1 : ℤ) ^ coordPos S i) • (((-1 : ℤ) ^ coordPos e'.isFiniteDim.freeFinset i) •
            (Finsupp.single (facetDimCell e' hi_mem' true) (1 : R) -
              Finsupp.single (facetDimCell e' hi_mem' false) (1 : R))) =
          Finsupp.single e (1 : R) - Finsupp.single (dimCellInclusion
            (cube_le_iff.mpr (mem_cube_iff.mpr (Subcube.facet_le_of_mem_freeSet hi false)))
            (facetFalseDimCell hc e hei)) (1 : R) := by
        rw [show coordPos e'.isFiniteDim.freeFinset i = coordPos S i by
            rw [hff', coordPos_insert_self],
          smul_smul, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), one_smul,
          show facetDimCell e' hi_mem' true = e from DimCell.ext
            ((Subcube.facet_prismExtend_self _ i true).trans
              (Subcube.facet_eq_self_of_apply_eq_some hei)),
          show facetDimCell e' hi_mem' false = dimCellInclusion _ (facetFalseDimCell hc e hei) from
            DimCell.ext (Subcube.facet_prismExtend_self _ i false)]
      rw [hterm_i, add_assoc]
      suffices hcancel :
          ((-1 : ℤ) ^ coordPos S i) • ∑ x ∈ e'.isFiniteDim.freeFinset.attach.erase ⟨i, hi_mem'⟩,
            ((-1 : ℤ) ^ coordPos e'.isFiniteDim.freeFinset x.val) •
              (Finsupp.single (facetDimCell e' x.property true) (1 : R) -
                Finsupp.single (facetDimCell e' x.property false) (1 : R)) +
          prismHomotopy R hc hi n ((cube c hc).cubicalBoundaryCell R e) = 0 by
        rw [hcancel, add_zero]
      rw [Finset.smul_sum, cubicalBoundaryCell_def (cube c hc) R e, map_sum]
      have hj_mem' (j : {a // a ∈ S}) : j.val ∈ e'.isFiniteDim.freeFinset := by
        rw [hff']; exact Finset.mem_insert_of_mem j.property
      have hsum_erase :
          (∑ x ∈ e'.isFiniteDim.freeFinset.attach.erase ⟨i, hi_mem'⟩, ((-1 : ℤ) ^ coordPos S i) •
            (((-1 : ℤ) ^ coordPos e'.isFiniteDim.freeFinset x.val) •
              (Finsupp.single (facetDimCell e' x.property true) (1 : R) -
                Finsupp.single (facetDimCell e' x.property false) (1 : R)))) =
          ∑ j ∈ S.attach, ((-1 : ℤ) ^ (coordPos S i + coordPos (insert i S) j.val)) •
            (Finsupp.single (facetDimCell e' (hj_mem' j) true) (1 : R) -
              Finsupp.single (facetDimCell e' (hj_mem' j) false) (1 : R)) := by
        refine Finset.sum_bij
          (fun x hx ↦ (⟨x.val, by
            have hm : x.val ∈ insert i S := by rw [← hff']; exact x.property
            exact (Finset.mem_insert.mp hm).resolve_left fun h ↦
              (Finset.mem_erase.mp hx).1 (Subtype.ext h)⟩ : {a // a ∈ S}))
          (fun _ _ ↦ Finset.mem_attach _ _)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : {a // a ∈ S} ↦ z.val) h))
          (fun (j : {a // a ∈ S}) _ ↦ ⟨⟨j.val, hj_mem' j⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ by
              have hji : j.val = i := congrArg Subtype.val h
              exact hniS (hji ▸ j.property), Finset.mem_attach _ _⟩, rfl⟩)
          (fun x _ ↦ by
            dsimp only; rw [congrArg (coordPos · x.val) hff', smul_smul, ← pow_add])
      rw [hsum_erase, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hjne : j.val ≠ i := fun h ↦ hniS (h ▸ j.property)
      simp only [map_zsmul, map_sub]
      have hjt : ((facetDimCell e j.property true : Subcube ι) i) = some true :=
        (Subcube.facet_apply_of_ne hjne.symm true).trans hei
      have hjf : ((facetDimCell e j.property false : Subcube ι) i) = some true :=
        (Subcube.facet_apply_of_ne hjne.symm false).trans hei
      have hpt : coordPos (facetDimCell e j.property true).isFiniteDim.freeFinset i =
          coordPos (S.erase j.val) i :=
        congrArg (coordPos · i) (freeFinset_facet e.isFiniteDim j.val true)
      have hpf : coordPos (facetDimCell e j.property false).isFiniteDim.freeFinset i =
          coordPos (S.erase j.val) i :=
        congrArg (coordPos · i) (freeFinset_facet e.isFiniteDim j.val false)
      rw [prismHomotopy_single_of_eq_some_true R hc hi _ hjt,
        prismHomotopy_single_of_eq_some_true R hc hi _ hjf, one_smul, one_smul, hpt, hpf,
        show prismExtendDimCell hc hi (facetDimCell e j.property true) hjt =
          facetDimCell e' (hj_mem' j) true from
          DimCell.ext (Subcube.prismExtend_facet_comm hjne true),
        show prismExtendDimCell hc hi (facetDimCell e j.property false) hjf =
          facetDimCell e' (hj_mem' j) false from
          DimCell.ext (Subcube.prismExtend_facet_comm hjne false)]
      have hpull (a b d : ℤ) (x y : (cube c hc).CubicalChain R (n + 1)) :
          a • (x - y) + b • (d • x - d • y) = (a + b * d) • (x - y) := by
        rw [← smul_sub d x y, smul_smul, add_zsmul]
      rw [hpull, ← pow_add]
      suffices hpow :
          (-1 : ℤ) ^ (coordPos S i + coordPos (insert i S) j.val) +
            (-1 : ℤ) ^ (coordPos S j.val + coordPos (S.erase j.val) i) = 0 by rw [hpow, zero_smul]
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · rw [coordPos_insert_gt S hlt, ← coordPos_erase_lt j.property hlt, pow_add, pow_add, pow_add,
          pow_one, mul_neg_one, neg_mul, mul_comm ((-1 : ℤ) ^ _), neg_add_cancel]
      · rw [coordPos_insert_lt hniS hgt, coordPos_erase_gt S hgt, pow_add, pow_add, pow_add,
          pow_one, mul_neg_one, mul_neg, mul_comm ((-1 : ℤ) ^ _), neg_add_cancel]

/-- `prismRetract` is a chain map: `∂_k ∘ ρ_i = ρ_i ∘ ∂_k` for all `k ≥ 0`. -/
theorem cubicalBoundary_comp_prismRetract (R : Type v) [Ring R] {c : Subcube ι}
    (hc : c.IsFiniteDim) {i : ι} (hi : i ∈ c.freeSet) (k : ℕ) :
    ((cube c hc).cubicalBoundary R k).comp (prismRetract R hc hi (k + 1)) =
      (prismRetract R hc hi k).comp ((cube c hc).cubicalBoundary R k) := by
  refine LinearMap.ext fun z ↦ ?_
  have hleft := congrArg ((cube c hc).cubicalBoundary R k)
    (LinearMap.congr_fun (cubicalBoundary_comp_prismHomotopy_succ R hc hi k) z)
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, map_add, map_sub, cubicalBoundary_cubicalBoundary_eq_zero, zero_add]
    at hleft
  cases k with
  | zero =>
    have h0 := LinearMap.congr_fun (cubicalBoundary_comp_prismHomotopy_zero R hc hi)
      ((cube c hc).cubicalBoundary R 0 z)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
      at h0 ⊢
    rw [hleft] at h0; exact sub_right_inj.mp h0
  | succ m =>
    have hm := LinearMap.congr_fun (cubicalBoundary_comp_prismHomotopy_succ R hc hi m)
      ((cube c hc).cubicalBoundary R (m + 1) z)
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, cubicalBoundary_cubicalBoundary_eq_zero, map_zero, add_zero] at hm ⊢
    rw [hleft] at hm; exact sub_right_inj.mp hm

/-- `prismRetractToFacet` is a chain map from `C_•(□(c); R)` to `C_•(□(δ_{i, 0}(c)); R)`. -/
theorem cubicalBoundary_comp_prismRetractToFacet (R : Type v) [Ring R] {c : Subcube ι}
    (hc : c.IsFiniteDim) {i : ι} (hi : i ∈ c.freeSet) (k : ℕ) :
    ((cube (c.facet i false) (hc.isFiniteDim_facet i false)).cubicalBoundary R k).comp
      (prismRetractToFacet R hc i (k + 1)) =
      (prismRetractToFacet R hc i k).comp ((cube c hc).cubicalBoundary R k) := by
  let hle : cube (c.facet i false) (hc.isFiniteDim_facet i false) ≤ cube c hc :=
    cube_le_iff.mpr (mem_cube_iff.mpr (Subcube.facet_le_of_mem_freeSet hi false))
  refine LinearMap.ext fun z ↦ chainInclusion_injective R hle k ?_
  exact (chainInclusion_cubicalBoundary R hle k _).trans
    (LinearMap.congr_fun (cubicalBoundary_comp_prismRetract R hc hi k) z)

private theorem acyclicity_cube_aux (R : Type v) [Ring R] :
    ∀ (m : ℕ) (c : Subcube ι) (hc : c.IsFiniteDim), c.dim = m →
      (∀ k : ℕ, LinearMap.ker ((cube c hc).cubicalBoundary R k) =
        LinearMap.range ((cube c hc).cubicalBoundary R (k + 1))) ∧
      LinearMap.range ((cube c hc).cubicalBoundary R 0) =
        LinearMap.ker ((cube c hc).augmentation R)
  | 0, c, hc, hm => by
    refine ⟨fun k ↦ ?_, le_antisymm
      (LinearMap.range_le_ker_iff.mpr ((cube c hc).augmentation_comp_cubicalBoundary R)) ?_⟩
    · have : IsEmpty ((cube c hc).DimCell (k + 1)) :=
        ⟨fun e ↦ by have := hc.dim_mono (mem_cube_iff.mp e.mem); have := e.dim_coe; omega⟩
      have : Subsingleton ((cube c hc).CubicalChain R (k + 1)) := inferInstance
      exact Subsingleton.elim _ _
    · intro z hz; rw [LinearMap.mem_ker] at hz
      obtain ⟨x, rfl⟩ := hc.dim_eq_zero_iff.mp hm
      let v0 : (cube (Subcube.vertex x) hc).DimCell 0 :=
        ⟨Subcube.vertex x, self_mem_cube _ hc, Subcube.dim_vertex x⟩
      have huniq (e : (cube (Subcube.vertex x) hc).DimCell 0) : e = v0 :=
        DimCell.ext (Subcube.le_vertex_iff.mp (mem_cube_iff.mp e.mem))
      have hz_eq : z = Finsupp.single v0 (z v0) := by ext e; rw [huniq e, Finsupp.single_eq_same]
      rw [hz_eq, augmentation_single] at hz; rw [hz_eq, hz, Finsupp.single_zero]
      exact Submodule.zero_mem _
  | m + 1, c, hc, hm => by
    have hne : c.freeSet.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [Subcube.dim_def, hempty, Set.ncard_empty] at hm; omega
    obtain ⟨i, hi⟩ := hne
    obtain ⟨ih_pos, ih_zero⟩ := acyclicity_cube_aux R m (c.facet i false)
      (hc.isFiniteDim_facet i false) (by have := hc.dim_facet_of_mem_freeSet hi false; omega)
    let hle : cube (c.facet i false) (hc.isFiniteDim_facet i false) ≤ cube c hc :=
      cube_le_iff.mpr (mem_cube_iff.mpr (Subcube.facet_le_of_mem_freeSet hi false))
    refine ⟨fun k ↦ le_antisymm ?_
      (LinearMap.range_le_ker_iff.mpr ((cube c hc).cubicalBoundary_comp_cubicalBoundary R k)),
      le_antisymm
        (LinearMap.range_le_ker_iff.mpr ((cube c hc).augmentation_comp_cubicalBoundary R)) ?_⟩
    · intro z hz; rw [LinearMap.mem_ker] at hz
      have hz₀ : prismRetractToFacet R hc i (k + 1) z ∈
          LinearMap.ker ((cube (c.facet i false) (hc.isFiniteDim_facet i false)).cubicalBoundary
            R k) := LinearMap.mem_ker.mpr
        ((LinearMap.congr_fun (cubicalBoundary_comp_prismRetractToFacet R hc hi k) z).trans
          (by rw [LinearMap.comp_apply, hz, map_zero]))
      rw [ih_pos k] at hz₀; obtain ⟨w₀, hw₀⟩ := hz₀
      have hρ : prismRetract R hc hi (k + 1) z =
          (cube c hc).cubicalBoundary R (k + 1) (chainInclusion R hle (k + 2) w₀) := by
        rw [prismRetract_def, LinearMap.comp_apply, ← hw₀,
          chainInclusion_cubicalBoundary R hle (k + 1) w₀]
      have hhom := LinearMap.congr_fun (cubicalBoundary_comp_prismHomotopy_succ R hc hi k) z
      simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.sub_apply, LinearMap.id_apply, hz, map_zero, add_zero] at hhom
      exact ⟨prismHomotopy R hc hi (k + 1) z + chainInclusion R hle (k + 2) w₀,
        by rw [map_add, hhom, ← hρ, sub_add_cancel]⟩
    · intro z hz; rw [LinearMap.mem_ker] at hz
      have hz₀ : prismRetractToFacet R hc i 0 z ∈
          LinearMap.ker ((cube (c.facet i false) (hc.isFiniteDim_facet i false)).augmentation R) :=
        LinearMap.mem_ker.mpr
          ((LinearMap.congr_fun (augmentation_comp_prismRetractToFacet R hc i) z).trans hz)
      rw [← ih_zero] at hz₀; obtain ⟨w₀, hw₀⟩ := hz₀
      have hρ : prismRetract R hc hi 0 z =
          (cube c hc).cubicalBoundary R 0 (chainInclusion R hle 1 w₀) := by
        rw [prismRetract_def, LinearMap.comp_apply, ← hw₀,
          chainInclusion_cubicalBoundary R hle 0 w₀]
      have hhom := LinearMap.congr_fun (cubicalBoundary_comp_prismHomotopy_zero R hc hi) z
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply] at hhom
      exact ⟨prismHomotopy R hc hi 0 z + chainInclusion R hle 1 w₀,
        by rw [map_add, hhom, ← hρ, sub_add_cancel]⟩

/-- Positive-degree exactness of closed cubes: for every finite-dimensional subcube `c` and unital
ring `R`, `ker ∂_k = im ∂_{k + 1}` in `C_{k + 1}(□(c); R)` for all `k ≥ 0`. -/
theorem ker_cubicalBoundary_cube_eq_range (c : Subcube ι) (hc : c.IsFiniteDim)
    (R : Type v) [Ring R] (k : ℕ) :
    LinearMap.ker ((cube c hc).cubicalBoundary R k) =
      LinearMap.range ((cube c hc).cubicalBoundary R (k + 1)) :=
  (acyclicity_cube_aux R c.dim c hc rfl).1 k

/-- Vanishing of positive-degree cubical homology of closed cubes: `H_{k + 1}(□(c); R)` is a
subsingleton for every finite-dimensional subcube `c`, every unital ring `R`, and every `k ≥ 0`. -/
theorem subsingleton_cubicalHomology_cube_succ (c : Subcube ι) (hc : c.IsFiniteDim)
    (R : Type v) [Ring R] (k : ℕ) : Subsingleton ((cube c hc).CubicalHomology R (k + 1)) := by
  refine Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun ⟨z, hz⟩ _ ↦ ?_)
  rw [Submodule.mem_comap, Submodule.coe_subtype, ← ker_cubicalBoundary_cube_eq_range c hc R k]
  exact hz

/-- Degree-`0` augmentation exactness of closed cubes: `im ∂_0 = ker ε` in `C_0(□(c); R)`. -/
theorem range_cubicalBoundary_zero_cube_eq_ker_augmentation (c : Subcube ι) (hc : c.IsFiniteDim)
    (R : Type v) [Ring R] : LinearMap.range ((cube c hc).cubicalBoundary R 0) =
      LinearMap.ker ((cube c hc).augmentation R) :=
  (acyclicity_cube_aux R c.dim c hc rfl).2

/-- Canonical `R`-linear isomorphism `H_0(□(c); R) ≃ₗ[R] R` induced by `augmentation` for every
finite-dimensional subcube `c` and every unital ring `R`. -/
noncomputable def cubicalHomologyZeroCubeEquiv (c : Subcube ι) (hc : c.IsFiniteDim)
    (R : Type v) [Ring R] : (cube c hc).CubicalHomology R 0 ≃ₗ[R] R :=
  homologyZeroEquivOfRangeEqKerAugmentation R
    ⟨Subcube.vertex c.lowerVertex,
      mem_cube_iff.mpr (Subcube.vertex_le_iff.mpr c.lowerVertex_mem_verts),
      Subcube.dim_vertex c.lowerVertex⟩
    (range_cubicalBoundary_zero_cube_eq_ker_augmentation c hc R)
end PrismHomotopyAndAcyclicity
end CubicalComplex
