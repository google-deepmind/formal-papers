/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
public import PaperLib.AlgebraicTopology.Sphere.BouquetCohomology

import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
import TauCeti.Topology.Homotopy.Extension.CWComplex
import TauCeti.Topology.Homotopy.Extension.Collapse

/-!
# Spanning Facets and Homotopy Type of Shellable Simplicial Complexes

Combinatorial and topological theory of spanning facets in pure shellable simplicial complexes and
Kozlov's homotopy theorem (*Combinatorial Algebraic Topology*, Theorem 12.3), established under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace PaperLib`:

1. **Single-vertex difference shelling criterion `(*)`**: `isShellingOrder_iff_sdiff_singleton` and
   `isShellingOrder_iff_diff_singleton`.
2. **Spanning facets and `h`-vector identities**: `IsSpanningFacet`, `spanningFacets`,
   `spanningFacetCount`, codimension-one and proper-subface characterizations,
   `IsShellingOrder.hNumber_top_eq_spanningFacetCount`, and
   `IsShellingOrder.reducedEulerChar_eq_neg_one_pow_mul_spanningFacetCount`.
3. **Non-spanning sub-shelling and collapsibility**: the order-preserving subsequence
   `nonSpanningFacets F` of non-spanning facets is a shelling order with no spanning facets, its
   generated sub-precomplex `nonSpanningComplex F` is collapsible and contains every nonempty proper
   subface of every spanning facet.
4. **Kozlov's homotopy theorem**: for any pure shellable simplicial complex `K` of dimension `d`,
   the weak geometric realization `K.Realization` is homotopy equivalent to a wedge/bouquet of
   `d`-spheres indexed by the spanning facets (`TopCat.sphereWedge` and
   `TopCat.sphereBouquet (spanningFacetCount F) d` across arbitrary vertex universes `ι : Type u`),
   uniformly for all `d : ℕ` (including `d = 0`) and any number of spanning facets (including `0`).

## Main definitions

Inside `namespace PaperLib.PreAbstractSimplicialComplex`:

- `IsSpanningFacet`, `spanningFacets`, `spanningFacetCount`: spanning facet predicate, index
  finset, and count.
- `nonSpanningIndices`, `nonSpanningCount`, `nonSpanningIndex`, `nonSpanningFacets`,
  `nonSpanningComplex`: non-spanning facet indices, order-preserving sub-shelling, and generated
  sub-precomplex.

Inside `namespace PaperLib.AbstractSimplicialComplex`:

- `realizationHomotopyEquivSphereWedge`, `realizationHomotopyEquivSphereBouquet`: explicit homotopy
  equivalences from `K.Realization` to a wedge or finite bouquet of `d`-spheres.
- `topRealizationHomotopyEquivSphereBouquetZero`,
  `standardSuccSimplexBoundaryHomotopyEquivSphereBouquetOne`: concrete homotopy-equivalence
  witnesses on the full `d`-simplex (`β = 0`) and simplex boundary `∂Δ^{d+1}` (`β = 1`).

## Main results

Inside `namespace PaperLib.PreAbstractSimplicialComplex`:

- `isShellingOrder_iff_sdiff_singleton`, `isShellingOrder_iff_diff_singleton`: single-element
  difference shelling criterion `(*)`.
- `not_isSpanningFacet_zero`, `IsShellingOrder.isSpanningFacet_iff_forall_inter_eq_diff`,
  `IsShellingOrder.isSpanningFacet_iff_inter_eq_erase`,
  `IsShellingOrder.isSpanningFacet_iff_ssubset`: spanning-facet criteria.
- `IsShellingOrder.hNumber_top_eq_spanningFacetCount`,
  `IsShellingOrder.reducedEulerChar_eq_neg_one_pow_mul_spanningFacetCount`: top `h`-number and
  reduced Euler characteristic formulas.
- `IsShellingOrder.nonSpanningCount_pos`,
  `IsShellingOrder.exists_lt_not_isSpanningFacet_inter_eq_diff`,
  `IsShellingOrder.isShellingOrder_nonSpanningFacets`, `not_isSpanningFacet_nonSpanningFacets`,
  `IsShellingOrder.collapsesTo_point_nonSpanningComplex`,
  `IsShellingOrder.collapsible_nonSpanningComplex`,
  `IsShellingOrder.mem_nonSpanningComplex_of_ssubset`,
  `IsShellingOrder.notMem_nonSpanningComplex_of_isSpanningFacet`,
  `IsShellingOrder.mem_ofFacets_and_notMem_nonSpanningComplex_iff`: non-spanning sub-shelling,
  collapsibility, and spanning-boundary containment.
- `spanningFacetCount_fin_three_simplex_eq_zero`, `spanningFacetCount_fin_three_boundary_eq_one`:
  concrete spanning-facet count computations on `Fin 3`.

Inside `namespace PaperLib.AbstractSimplicialComplex`:

- `IsShellable.exists_realizationHomotopyEquivSphereWedge`,
  `IsShellable.exists_realizationHomotopyEquivSphereBouquet`: existence forms of Kozlov's homotopy
  theorem.

## References

- Anders Björner and Michelle L. Wachs, *Shellable Nonpure Complexes and Posets. I*,
  Trans. Amer. Math. Soc. **348** (1996), no. 4, 1299–1327,
  `doi:10.1090/s0002-9947-96-01534-6`.
- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, `ISBN 0-521-79540-0`.
- Dmitry N. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics
  **21**, Springer-Verlag, Berlin, 2007, `doi:10.1007/978-3-540-71962-5` (Theorem 12.3).
- Richard P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Progress in Mathematics
  **41**, Birkhäuser Boston, 1996, `doi:10.1007/b139094`.
* Himanshu Chandrakar, *On Shellability of 3-Cut Complexes of Hexagonal Grid Graphs*,
  arXiv:2512.21755 (2025) (source licensed under CC BY 4.0).

## Tags

shellable simplicial complex, spanning facet, non-spanning sub-shelling, Kozlov homotopy theorem,
sphere bouquet
-/

public section

open scoped ContinuousMap

namespace PaperLib

/-! ### 1. Single-element difference shelling criterion and spanning facets -/

namespace PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

section SpanningFacets

variable {ι : Type*}

/-- Every facet `F j` in a shelling order `F` of dimension `d` has cardinality `d + 1`. -/
theorem IsShellingOrder.card_eq {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F) (j : Fin m) : (F j).card = d + 1 :=
  (isShellingOrder_iff.mp hF).1 j

/-- Decidability-free single-element difference characterization `(*)` of `IsShellingOrder d F`:
every `F j` has cardinality `d + 1`, and for all `i < j` there exist `k < j` and
`x ∈ (F j : Set ι) \ (F i : Set ι)` such that
`(F k : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x}`. -/
theorem isShellingOrder_iff_sdiff_singleton {d m : ℕ} {F : Fin m → Finset ι} :
    IsShellingOrder d F ↔ (∀ j : Fin m, (F j).card = d + 1) ∧ ∀ i j : Fin m, i < j →
      ∃ k < j, ∃ x ∈ (F j : Set ι) \ (F i : Set ι),
        (F k : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x} := by
  rw [isShellingOrder_iff]
  refine and_congr_right' (forall₃_congr fun i j _ ↦ ?_)
  constructor
  · rintro ⟨k, x, hkj, hxj, hsub, hker⟩
    refine ⟨k, hkj, x, ⟨hxj, fun hxi ↦ ?_⟩, hker⟩
    have hxmem : x ∈ (F j : Set ι) \ {x} := hker ▸ hsub ⟨hxi, hxj⟩
    exact hxmem.2 rfl
  · rintro ⟨k, hkj, x, ⟨hxj, hxni⟩, hker⟩
    refine ⟨k, x, hkj, hxj, ?_, hker⟩
    rw [hker]
    exact fun y ⟨hyi, hyj⟩ ↦ ⟨hyj, fun hyx ↦ hxni (hyx ▸ hyi)⟩

/-- Under `[DecidableEq ι]`, `IsShellingOrder d F` is equivalent to the single-element difference
criterion `(*)`: `∀ j, (F j).card = d + 1` and for all `i < j` there exist `k < j` and
`x ∈ F j \ F i` such that `F k ∩ F j = (F j).erase x`. -/
theorem isShellingOrder_iff_diff_singleton [DecidableEq ι] {d m : ℕ} {F : Fin m → Finset ι} :
    IsShellingOrder d F ↔ (∀ j : Fin m, (F j).card = d + 1) ∧ ∀ i j : Fin m, i < j →
      ∃ k < j, ∃ x ∈ F j \ F i, F k ∩ F j = (F j).erase x := by
  rw [isShellingOrder_iff_sdiff_singleton]
  refine and_congr_right' (forall₃_congr fun i j _ ↦ exists_congr fun k ↦
    and_congr_right' (exists_congr fun x ↦ ?_))
  rw [← Finset.coe_sdiff, Finset.mem_coe, ← Finset.coe_inter, ← Finset.coe_erase, Finset.coe_inj]

/-- Facet index `j : Fin m` is a *spanning facet* of `F` if its restriction set equals the entire
facet `F j` (`restrictionSet F j = F j`). -/
def IsSpanningFacet {m : ℕ} (F : Fin m → Finset ι) (j : Fin m) : Prop :=
  restrictionSet F j = F j

/-- Unfolding equivalence for `IsSpanningFacet F j`. -/
@[grind =]
theorem isSpanningFacet_iff {m : ℕ} {F : Fin m → Finset ι} {j : Fin m} :
    IsSpanningFacet F j ↔ restrictionSet F j = F j :=
  Iff.rfl

/-- When `F ⟨0, hm⟩` is nonempty, the initial facet index `⟨0, hm⟩` is never spanning. -/
theorem not_isSpanningFacet_zero_of_nonempty {m : ℕ} {F : Fin m → Finset ι} (hm : 0 < m)
    (hne : (F ⟨0, hm⟩).Nonempty) : ¬ IsSpanningFacet F ⟨0, hm⟩ := by
  rw [isSpanningFacet_iff, restrictionSet_zero]
  exact hne.ne_empty.symm

/-- In any pure family `∀ j, (F j).card = d + 1` with `0 < m`, index `⟨0, hm⟩` is never spanning.
-/
theorem not_isSpanningFacet_zero {d m : ℕ} {F : Fin m → Finset ι} (hm : 0 < m)
    (hcard : ∀ j : Fin m, (F j).card = d + 1) : ¬ IsSpanningFacet F ⟨0, hm⟩ :=
  not_isSpanningFacet_zero_of_nonempty hm (Finset.card_pos.mp (by rw [hcard ⟨0, hm⟩]; omega))

/-- In a shelling order `F` of dimension `d`, if `i < j` and `(F j : Set ι) \ {x} ⊆ (F i : Set ι)`
for `x ∈ F j`, then `(F i : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x}`. -/
theorem IsShellingOrder.inter_eq_diff_of_diff_subset {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F) {i j : Fin m} (hij : i < j) {x : ι} (hx : x ∈ F j)
    (hsub : (F j : Set ι) \ {x} ⊆ (F i : Set ι)) :
    (F i : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x} := by
  classical
  have hsub' : (F j).erase x ⊆ F i := by
    rwa [← Finset.coe_subset, Finset.coe_erase]
  have hxni : x ∉ F i := fun hxi ↦ by
    have hFj_sub : F j ⊆ F i := by
      rw [← Finset.insert_erase hx]
      exact Finset.insert_subset hxi hsub'
    have heq : F j = F i :=
      Finset.eq_of_subset_of_card_le hFj_sub
        (by rw [IsShellingOrder.card_eq hF i, IsShellingOrder.card_eq hF j])
    exact hij.ne (hF.injective heq.symm)
  apply Set.Subset.antisymm
  · exact fun y ⟨hyi, hyj⟩ ↦ ⟨hyj, fun hyx ↦ hxni (hyx ▸ hyi)⟩
  · exact fun y hy ↦ ⟨hsub hy, hy.1⟩

/-- Decidability-free codimension-one intersection characterization `(#)` of spanning facets in a
shelling order `F` of dimension `d` (valid for all `d : ℕ`, including `d = 0`): `j` is spanning iff
for every `x ∈ F j` there exists `i < j` with
`(F i : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x}`. -/
theorem IsShellingOrder.isSpanningFacet_iff_forall_inter_eq_diff {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F) {j : Fin m} :
    IsSpanningFacet F j ↔ ∀ x ∈ F j, ∃ i < j,
      (F i : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x} := by
  rw [isSpanningFacet_iff]
  constructor
  · intro hspan x hxj
    have hxR : x ∈ restrictionSet F j := hspan ▸ hxj
    obtain ⟨_, i, hij, hsub⟩ := mem_restrictionSet_iff.mp hxR
    exact ⟨i, hij, IsShellingOrder.inter_eq_diff_of_diff_subset hF hij hxj hsub⟩
  · intro hall
    refine Finset.Subset.antisymm (restrictionSet_subset F j) fun x hxj ↦ ?_
    obtain ⟨i, hij, hinter⟩ := hall x hxj
    exact mem_restrictionSet_iff.mpr ⟨hxj, i, hij, hinter ▸ Set.inter_subset_left⟩

/-- Under `[DecidableEq ι]`, a facet `j` in a shelling order `F` of dimension `d` is spanning iff
for every `x ∈ F j` there exists `i < j` with `F i ∩ F j = (F j).erase x` (valid for all `d : ℕ`).
-/
theorem IsShellingOrder.isSpanningFacet_iff_inter_eq_erase [DecidableEq ι] {d m : ℕ}
    {F : Fin m → Finset ι} (hF : IsShellingOrder d F) {j : Fin m} :
    IsSpanningFacet F j ↔ ∀ x ∈ F j, ∃ i < j, F i ∩ F j = (F j).erase x := by
  rw [IsShellingOrder.isSpanningFacet_iff_forall_inter_eq_diff hF]
  refine forall₂_congr fun x _ ↦ exists_congr fun i ↦ and_congr_right' ?_
  rw [← Finset.coe_inter, ← Finset.coe_erase, Finset.coe_inj]

/-- For `1 ≤ d`, a facet `j` in a shelling order `F` of dimension `d` is spanning iff every
nonempty proper subface `σ ⊂ F j` is contained in some earlier facet `F i` (`i < j`). -/
theorem IsShellingOrder.isSpanningFacet_iff_ssubset {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F) (hd : 1 ≤ d) {j : Fin m} :
    IsSpanningFacet F j ↔ ∀ σ : Finset ι, σ.Nonempty → σ ⊂ F j → ∃ i < j, σ ⊆ F i := by
  classical
  rw [isSpanningFacet_iff]
  constructor
  · intro hspan σ _ hσj
    rw [hF.exists_lt_subset_iff hσj.subset, hspan]
    exact fun h ↦ hσj.not_ge h
  · intro hall
    refine Finset.Subset.antisymm (restrictionSet_subset F j) fun x hxj ↦ ?_
    have hne : ((F j).erase x).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hxj, IsShellingOrder.card_eq hF j]; omega)
    obtain ⟨i, hij, hsub⟩ := hall ((F j).erase x) hne (Finset.erase_ssubset hxj)
    exact mem_restrictionSet_iff_erase_subset.mpr ⟨hxj, i, hij, hsub⟩

/-- The finite set `{j : Fin m | IsSpanningFacet F j}` of spanning facet indices of `F`. -/
noncomputable def spanningFacets {m : ℕ} (F : Fin m → Finset ι) : Finset (Fin m) :=
  @Finset.filter (Fin m) (IsSpanningFacet F) (Classical.decPred _) Finset.univ

/-- Membership characterization for `spanningFacets F`. -/
@[simp, grind =]
theorem mem_spanningFacets_iff {m : ℕ} {F : Fin m → Finset ι} {j : Fin m} :
    j ∈ spanningFacets F ↔ IsSpanningFacet F j := by
  unfold spanningFacets
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  simp only [Finset.mem_univ, true_and]

/-- The number `(spanningFacets F).card` of spanning facets in `F`. -/
noncomputable def spanningFacetCount {m : ℕ} (F : Fin m → Finset ι) : ℕ :=
  (spanningFacets F).card

/-- Definitional formula for `spanningFacetCount F`. -/
theorem spanningFacetCount_def {m : ℕ} (F : Fin m → Finset ι) :
    spanningFacetCount F = (spanningFacets F).card := by
  rfl

/-- Top `h`-number identity: for a nonempty shelling order `F` (`0 < m`) of dimension `d`,
`(ofFacets F).hNumber (d + 1) (d + 1) = spanningFacetCount F`. -/
theorem IsShellingOrder.hNumber_top_eq_spanningFacetCount {d m : ℕ} {F : Fin m → Finset ι}
    (hm : 0 < m) (hF : IsShellingOrder d F) :
    (ofFacets F).hNumber (d + 1) (d + 1) = (spanningFacetCount F : ℤ) := by
  rw [hF.hNumber_ofFacets hm (d + 1), spanningFacetCount_def]
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_spanningFacets_iff,
    isSpanningFacet_iff]
  exact ⟨fun hc ↦ Finset.eq_of_subset_of_card_le (restrictionSet_subset F j)
    (by rw [hc, IsShellingOrder.card_eq hF j]), fun heq ↦ heq ▸ IsShellingOrder.card_eq hF j⟩

/-- Reduced Euler characteristic in terms of `spanningFacetCount`: for a nonempty shelling order
`F` (`0 < m`) of dimension `d`,
`(ofFacets F).reducedEulerChar = (-1)^d * spanningFacetCount F`. -/
theorem IsShellingOrder.reducedEulerChar_eq_neg_one_pow_mul_spanningFacetCount {d m : ℕ}
    {F : Fin m → Finset ι} (hm : 0 < m) (hF : IsShellingOrder d F) :
    (ofFacets F).reducedEulerChar = (-1 : ℤ) ^ d * (spanningFacetCount F : ℤ) := by
  classical
  rw [hF.reducedEulerChar_ofFacets hm, spanningFacetCount_def]
  congr 3
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_spanningFacets_iff,
    isSpanningFacet_iff]

end SpanningFacets

/-! ### 2. The non-spanning sub-shelling and collapsible sub-precomplex -/

section NonSpanningSubshelling

variable {ι : Type*}

/-- The finite set `Finset.univ \ spanningFacets F` of non-spanning facet indices of `F`. -/
noncomputable def nonSpanningIndices {m : ℕ} (F : Fin m → Finset ι) : Finset (Fin m) :=
  Finset.univ \ spanningFacets F

/-- Membership characterization for `nonSpanningIndices F`. -/
@[simp, grind =]
theorem mem_nonSpanningIndices_iff {m : ℕ} {F : Fin m → Finset ι} {j : Fin m} :
    j ∈ nonSpanningIndices F ↔ ¬ IsSpanningFacet F j := by
  unfold nonSpanningIndices
  rw [Finset.mem_sdiff, mem_spanningFacets_iff]
  simp only [Finset.mem_univ, true_and]

/-- The number `(nonSpanningIndices F).card` of non-spanning facets in `F`. -/
noncomputable def nonSpanningCount {m : ℕ} (F : Fin m → Finset ι) : ℕ :=
  (nonSpanningIndices F).card

/-- Definitional formula for `nonSpanningCount F`. -/
theorem nonSpanningCount_def {m : ℕ} (F : Fin m → Finset ι) :
    nonSpanningCount F = (nonSpanningIndices F).card := by
  rfl

/-- Partition of facet count into spanning and non-spanning facets:
`nonSpanningCount F + spanningFacetCount F = m`. -/
theorem nonSpanningCount_add_spanningFacetCount {m : ℕ} (F : Fin m → Finset ι) :
    nonSpanningCount F + spanningFacetCount F = m := by
  rw [nonSpanningCount_def, spanningFacetCount_def]
  unfold nonSpanningIndices
  rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_fin]

/-- The order-preserving enumeration `Fin (nonSpanningCount F) ↪o Fin m` of the non-spanning facet
indices of `F`. -/
noncomputable def nonSpanningIndex {m : ℕ} (F : Fin m → Finset ι) :
    Fin (nonSpanningCount F) ↪o Fin m :=
  (nonSpanningIndices F).orderEmbOfFin (nonSpanningCount_def F).symm

/-- Every index in the image of `nonSpanningIndex F` is non-spanning. -/
theorem not_isSpanningFacet_nonSpanningIndex {m : ℕ} (F : Fin m → Finset ι)
    (b : Fin (nonSpanningCount F)) : ¬ IsSpanningFacet F (nonSpanningIndex F b) :=
  mem_nonSpanningIndices_iff.mp
    ((nonSpanningIndices F).orderEmbOfFin_mem (nonSpanningCount_def F).symm b)

/-- Range characterization of `nonSpanningIndex F`: `j : Fin m` lies in `Set.range` iff `j` is not
spanning in `F`. -/
theorem mem_range_nonSpanningIndex_iff {m : ℕ} {F : Fin m → Finset ι} {j : Fin m} :
    j ∈ Set.range (nonSpanningIndex F) ↔ ¬ IsSpanningFacet F j := by
  unfold nonSpanningIndex
  rw [Finset.range_orderEmbOfFin, Finset.mem_coe, mem_nonSpanningIndices_iff]

/-- The order-preserving subsequence `b ↦ F (nonSpanningIndex F b)` of non-spanning facets of `F`.
-/
noncomputable def nonSpanningFacets {m : ℕ} (F : Fin m → Finset ι) :
    Fin (nonSpanningCount F) → Finset ι :=
  fun b ↦ F (nonSpanningIndex F b)

/-- Pointwise evaluation of `nonSpanningFacets F`. -/
@[grind =]
theorem nonSpanningFacets_apply {m : ℕ} (F : Fin m → Finset ι) (b : Fin (nonSpanningCount F)) :
    nonSpanningFacets F b = F (nonSpanningIndex F b) := by
  rfl

/-- The sub-precomplex `ofFacets (nonSpanningFacets F)` generated by the non-spanning facets of `F`.
-/
noncomputable def nonSpanningComplex {m : ℕ} (F : Fin m → Finset ι) :
    PreAbstractSimplicialComplex ι :=
  ofFacets (nonSpanningFacets F)

/-- Definitional formula for `nonSpanningComplex F`. -/
theorem nonSpanningComplex_def {m : ℕ} (F : Fin m → Finset ι) :
    nonSpanningComplex F = ofFacets (nonSpanningFacets F) := by
  rfl

/-- Membership characterization for `nonSpanningComplex F`: a finite set `σ` belongs to
`nonSpanningComplex F` iff `σ` is nonempty and contained in `F j` for some non-spanning index `j`.
-/
@[grind =]
theorem mem_nonSpanningComplex_iff {m : ℕ} {F : Fin m → Finset ι} {σ : Finset ι} :
    σ ∈ nonSpanningComplex F ↔ σ.Nonempty ∧ ∃ j : Fin m, ¬ IsSpanningFacet F j ∧ σ ⊆ F j := by
  rw [nonSpanningComplex_def, mem_ofFacets_iff]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    exact ⟨nonSpanningIndex F b, not_isSpanningFacet_nonSpanningIndex F b, hb⟩
  · rintro ⟨j, hj, hσj⟩
    obtain ⟨b, rfl⟩ := mem_range_nonSpanningIndex_iff.mpr hj
    exact ⟨b, hσj⟩

/-- `nonSpanningComplex F` is a sub-precomplex of `ofFacets F`. -/
theorem nonSpanningComplex_le_ofFacets {m : ℕ} (F : Fin m → Finset ι) :
    nonSpanningComplex F ≤ ofFacets F := fun _ hσ ↦ by
  obtain ⟨hne, j, _, hsub⟩ := mem_nonSpanningComplex_iff.mp hσ
  exact mem_ofFacets_iff.mpr ⟨hne, j, hsub⟩

/-- For any nonempty shelling order `F` (`0 < m`), `nonSpanningCount F` is positive. -/
theorem IsShellingOrder.nonSpanningCount_pos {d m : ℕ} {F : Fin m → Finset ι} (hm : 0 < m)
    (hF : IsShellingOrder d F) : 0 < nonSpanningCount F :=
  Finset.card_pos.mpr
    ⟨⟨0, hm⟩, mem_nonSpanningIndices_iff.mpr
      (not_isSpanningFacet_zero hm (IsShellingOrder.card_eq hF))⟩

/-- For any nonempty shelling order `F` (`0 < m`), the initial non-spanning index is `⟨0, hm⟩`. -/
theorem IsShellingOrder.nonSpanningIndex_zero {d m : ℕ} {F : Fin m → Finset ι} (hm : 0 < m)
    (hF : IsShellingOrder d F) :
    nonSpanningIndex F ⟨0, IsShellingOrder.nonSpanningCount_pos hm hF⟩ = ⟨0, hm⟩ := by
  have h0 : (⟨0, hm⟩ : Fin m) ∈ Set.range (nonSpanningIndex F) :=
    mem_range_nonSpanningIndex_iff.mpr (not_isSpanningFacet_zero hm (IsShellingOrder.card_eq hF))
  obtain ⟨b, hb⟩ := h0
  have hb0 : b = ⟨0, IsShellingOrder.nonSpanningCount_pos hm hF⟩ := by
    apply le_antisymm
    · rw [← (nonSpanningIndex F).le_iff_le, hb]
      exact Nat.zero_le _
    · exact Nat.zero_le b.val
  exact hb0 ▸ hb

/-- Minimum-index codimension-one attachment into a non-spanning facet: for a shelling order `F` of
dimension `d`, every `j : Fin m`, and every `x ∈ restrictionSet F j`, there exists a non-spanning
index `i < j` such that `(F i : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x}`. -/
theorem IsShellingOrder.exists_lt_not_isSpanningFacet_inter_eq_diff {d m : ℕ}
    {F : Fin m → Finset ι} (hF : IsShellingOrder d F) {j : Fin m} {x : ι}
    (hx : x ∈ restrictionSet F j) :
    ∃ i < j, ¬ IsSpanningFacet F i ∧
      (F i : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x} := by
  classical
  obtain ⟨hxj, i_wit, hi_wit_lt, hi_wit_sub⟩ := mem_restrictionSet_iff_erase_subset.mp hx
  let M : Finset (Fin m) := Finset.univ.filter fun i ↦ i < j ∧ (F j).erase x ⊆ F i
  have hMne : M.Nonempty :=
    ⟨i_wit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_wit_lt, hi_wit_sub⟩⟩
  let i₀ : Fin m := M.min' hMne
  obtain ⟨_, hi₀_lt, hi₀_sub⟩ := Finset.mem_filter.mp (Finset.min'_mem M hMne)
  have hi₀_sub_set : (F j : Set ι) \ {x} ⊆ (F i₀ : Set ι) := by
    rwa [← Finset.coe_erase, Finset.coe_subset]
  refine ⟨i₀, hi₀_lt, fun hspan ↦ ?_,
    IsShellingOrder.inter_eq_diff_of_diff_subset hF hi₀_lt hxj hi₀_sub_set⟩
  have hcard_lt : ((F j).erase x).card < (F i₀).card := by
    rw [Finset.card_erase_of_mem hxj, IsShellingOrder.card_eq hF j, IsShellingOrder.card_eq hF i₀]
    omega
  have hssub : (F j).erase x ⊂ F i₀ := Finset.ssubset_iff_subset_ne.mpr
    ⟨hi₀_sub, fun heq ↦ hcard_lt.ne (congrArg Finset.card heq)⟩
  obtain ⟨y, hyi₀, hynot⟩ := Finset.exists_of_ssubset hssub
  have heq_erase : (F j).erase x = (F i₀).erase y := Finset.eq_of_subset_of_card_le
    (Finset.subset_erase.mpr ⟨hi₀_sub, hynot⟩)
    (by rw [Finset.card_erase_of_mem hxj, Finset.card_erase_of_mem hyi₀,
      IsShellingOrder.card_eq hF j, IsShellingOrder.card_eq hF i₀])
  have hyR : y ∈ restrictionSet F i₀ := (isSpanningFacet_iff.mp hspan) ▸ hyi₀
  obtain ⟨_, i₁, hi₁_lt, hi₁_sub⟩ := mem_restrictionSet_iff_erase_subset.mp hyR
  have hi₁_mem : i₁ ∈ M := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hi₁_lt.trans hi₀_lt, heq_erase ▸ hi₁_sub⟩
  exact hi₁_lt.not_ge (Finset.min'_le M i₁ hi₁_mem)

/-- The order-preserving subsequence `nonSpanningFacets F` of a shelling order `F` of dimension `d`
is itself a shelling order of dimension `d`. -/
theorem IsShellingOrder.isShellingOrder_nonSpanningFacets {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F) : IsShellingOrder d (nonSpanningFacets F) := by
  rw [isShellingOrder_iff_sdiff_singleton]
  refine ⟨fun b ↦ IsShellingOrder.card_eq hF (nonSpanningIndex F b), fun a b hab ↦ ?_⟩
  have hab' : nonSpanningIndex F a < nonSpanningIndex F b := (nonSpanningIndex F).lt_iff_lt.mpr hab
  obtain ⟨k, hkb, x, hx_diff, hker⟩ := (isShellingOrder_iff_sdiff_singleton.mp hF).2 _ _ hab'
  have hxR : x ∈ restrictionSet F (nonSpanningIndex F b) :=
    mem_restrictionSet_iff.mpr ⟨hx_diff.1, k, hkb, hker ▸ Set.inter_subset_left⟩
  obtain ⟨i₀, hi₀_lt, hi₀_ns, hi₀_inter⟩ :=
    IsShellingOrder.exists_lt_not_isSpanningFacet_inter_eq_diff hF hxR
  obtain ⟨c, hc⟩ := mem_range_nonSpanningIndex_iff.mpr hi₀_ns
  have hcb : c < b := (nonSpanningIndex F).lt_iff_lt.mp (hc ▸ hi₀_lt)
  refine ⟨c, hcb, x, hx_diff, ?_⟩
  simpa only [nonSpanningFacets_apply, hc] using hi₀_inter

/-- The non-spanning sub-sequence `nonSpanningFacets F` has zero spanning facets:
`¬ IsSpanningFacet (nonSpanningFacets F) b` for every `b`. -/
theorem not_isSpanningFacet_nonSpanningFacets {m : ℕ} (F : Fin m → Finset ι)
    (b : Fin (nonSpanningCount F)) :
    ¬ IsSpanningFacet (nonSpanningFacets F) b := by
  rw [isSpanningFacet_iff]
  intro hspan
  have hsub : restrictionSet (nonSpanningFacets F) b ⊆
      restrictionSet F (nonSpanningIndex F b) := fun x hx ↦ by
    obtain ⟨hxb, a, hab, ha_sub⟩ := mem_restrictionSet_iff.mp hx
    exact mem_restrictionSet_iff.mpr
      ⟨hxb, nonSpanningIndex F a, (nonSpanningIndex F).lt_iff_lt.mpr hab, ha_sub⟩
  have heq : restrictionSet F (nonSpanningIndex F b) = F (nonSpanningIndex F b) :=
    Finset.Subset.antisymm (restrictionSet_subset F _)
      (by simpa only [nonSpanningFacets_apply, hspan] using hsub)
  exact not_isSpanningFacet_nonSpanningIndex F b (isSpanningFacet_iff.mpr heq)

/-- For a nonempty shelling order `F` (`0 < m`) of dimension `d` and any vertex `v ∈ F ⟨0, hm⟩`,
`nonSpanningComplex F` collapses combinatorially to `point v`. -/
theorem IsShellingOrder.collapsesTo_point_nonSpanningComplex {d m : ℕ} {F : Fin m → Finset ι}
    (hm : 0 < m) (hF : IsShellingOrder d F) {v : ι} (hv : v ∈ F ⟨0, hm⟩) :
    CollapsesTo (nonSpanningComplex F) (point v) := by
  rw [nonSpanningComplex_def]
  have hv' : v ∈ nonSpanningFacets F ⟨0, IsShellingOrder.nonSpanningCount_pos hm hF⟩ := by
    simpa only [nonSpanningFacets_apply, IsShellingOrder.nonSpanningIndex_zero hm hF] using hv
  exact (IsShellingOrder.isShellingOrder_nonSpanningFacets hF).collapsesTo_point_ofFacets
    (IsShellingOrder.nonSpanningCount_pos hm hF)
    (fun b ↦ not_isSpanningFacet_nonSpanningFacets F b) hv'

/-- For any nonempty shelling order `F` (`0 < m`) of dimension `d`, `nonSpanningComplex F` is
collapsible. -/
theorem IsShellingOrder.collapsible_nonSpanningComplex {d m : ℕ} {F : Fin m → Finset ι}
    (hm : 0 < m) (hF : IsShellingOrder d F) : Collapsible (nonSpanningComplex F) := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [IsShellingOrder.card_eq hF ⟨0, hm⟩]; omega)
  exact collapsible_iff.mpr ⟨v, IsShellingOrder.collapsesTo_point_nonSpanningComplex hm hF hv⟩

/-- Every nonempty proper subface `σ ⊂ F j` of a spanning facet `j` belongs to
`nonSpanningComplex F`. -/
theorem IsShellingOrder.mem_nonSpanningComplex_of_ssubset {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F) {j : Fin m} (hj : IsSpanningFacet F j) {σ : Finset ι}
    (hσne : σ.Nonempty) (hσ : σ ⊂ F j) : σ ∈ nonSpanningComplex F := by
  classical
  obtain ⟨x, hxj, hxσ⟩ := Finset.exists_of_ssubset hσ
  have hxR : x ∈ restrictionSet F j := (isSpanningFacet_iff.mp hj) ▸ hxj
  obtain ⟨i, _, hi_ns, hinter⟩ :=
    IsShellingOrder.exists_lt_not_isSpanningFacet_inter_eq_diff hF hxR
  refine mem_nonSpanningComplex_iff.mpr ⟨hσne, i, hi_ns, fun y hy ↦ ?_⟩
  have hy_diff : y ∈ (F j : Set ι) \ {x} := ⟨hσ.subset hy, fun hyx ↦ hxσ (hyx ▸ hy)⟩
  exact (hinter ▸ hy_diff).1

/-- No spanning facet `F j` (`IsSpanningFacet F j`) belongs to `nonSpanningComplex F`. -/
theorem IsShellingOrder.notMem_nonSpanningComplex_of_isSpanningFacet {d m : ℕ}
    {F : Fin m → Finset ι} (hF : IsShellingOrder d F) {j : Fin m} (hj : IsSpanningFacet F j) :
    F j ∉ nonSpanningComplex F := by
  intro hmem
  obtain ⟨_, i, hi_ns, hsub⟩ := mem_nonSpanningComplex_iff.mp hmem
  have heq : F j = F i := Finset.eq_of_subset_of_card_le hsub
    (by rw [IsShellingOrder.card_eq hF i, IsShellingOrder.card_eq hF j])
  exact hi_ns (hF.injective heq ▸ hj)

/-- The faces of `ofFacets F` outside `nonSpanningComplex F` are in bijection with
`spanningFacets F`: `σ ∈ ofFacets F ∧ σ ∉ nonSpanningComplex F` iff `σ = F j` for a unique
`j ∈ spanningFacets F`. -/
theorem IsShellingOrder.mem_ofFacets_and_notMem_nonSpanningComplex_iff {d m : ℕ}
    {F : Fin m → Finset ι} (hF : IsShellingOrder d F) {σ : Finset ι} :
    (σ ∈ ofFacets F ∧ σ ∉ nonSpanningComplex F) ↔
      ∃! j : Fin m, j ∈ spanningFacets F ∧ σ = F j := by
  constructor
  · rintro ⟨hσF, hσnot⟩
    obtain ⟨hσne, j, hσj⟩ := mem_ofFacets_iff.mp hσF
    have hj_span : IsSpanningFacet F j := by
      by_contra hj_ns
      exact hσnot (mem_nonSpanningComplex_iff.mpr ⟨hσne, j, hj_ns, hσj⟩)
    have hσeq : σ = F j := by
      by_contra hne
      exact hσnot (IsShellingOrder.mem_nonSpanningComplex_of_ssubset hF hj_span hσne
        (Finset.ssubset_iff_subset_ne.mpr ⟨hσj, hne⟩))
    refine ⟨j, ⟨mem_spanningFacets_iff.mpr hj_span, hσeq⟩, fun k ⟨_, hσk⟩ ↦ ?_⟩
    exact hF.injective (hσk.symm.trans hσeq)
  · rintro ⟨j, ⟨hj, rfl⟩, _⟩
    have hne : (F j).Nonempty := Finset.card_pos.mp (by rw [IsShellingOrder.card_eq hF j]; omega)
    exact ⟨mem_ofFacets_iff.mpr ⟨hne, j, Finset.Subset.rfl⟩,
      IsShellingOrder.notMem_nonSpanningComplex_of_isSpanningFacet hF
        (mem_spanningFacets_iff.mp hj)⟩

end NonSpanningSubshelling

end PreAbstractSimplicialComplex

/-! ### 3. Pointed sphere homeomorphism and CW quotient homotopy equivalence (Kozlov 12.3) -/

namespace AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex

section KozlovHomotopy

open Metric Set Topology
open PaperLib.PreAbstractSimplicialComplex
open _root_.PreAbstractSimplicialComplex (IsShellingOrder)

universe u v

/-- Pointed homeomorphism
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ≃ₜ TopCat.sphere.{u} d`
sending `TauCeti.spherePole` to `TopCat.sphereBasepoint.{u} d` via Householder reflection in
`EuclideanSpace ℝ (Fin (d + 1))`. -/
private noncomputable def pointedSphereHomeomorph (d : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ≃ₜ TopCat.sphere.{u} d := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let hcard : Fintype.card (Fin (d + 1)) = d + 1 := Fintype.card_fin (d + 1)
  let p : E := TauCeti.spherePole hcard
  let b : E := (TopCat.sphereBasepoint.{u} d).down
  let R : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (p - b))ᗮ
  exact (R.toHomeomorph.subtype fun x ↦ by simp).trans Homeomorph.ulift.symm

private lemma pointedSphereHomeomorph_pole (d : ℕ) :
    pointedSphereHomeomorph.{u} d
      ⟨TauCeti.spherePole (Fintype.card_fin (d + 1)),
        TauCeti.spherePole_mem_sphere (Fintype.card_fin (d + 1))⟩ =
      TopCat.sphereBasepoint.{u} d := by
  apply ULift.ext
  apply Subtype.ext
  change Submodule.reflection
      (ℝ ∙ (TauCeti.spherePole (Fintype.card_fin (d + 1)) -
        ((TopCat.sphereBasepoint.{u} d).down : EuclideanSpace ℝ (Fin (d + 1)))))ᗮ
      (TauCeti.spherePole (Fintype.card_fin (d + 1))) =
    ((TopCat.sphereBasepoint.{u} d).down : EuclideanSpace ℝ (Fin (d + 1)))
  refine Submodule.reflection_sub ?_
  rw [mem_sphere_zero_iff_norm.mp (TauCeti.spherePole_mem_sphere (Fintype.card_fin (d + 1))),
    mem_sphere_zero_iff_norm.mp (TopCat.sphereBasepoint.{u} d).down.property]

private lemma pointedSphereHomeomorph_eq_basepoint_iff {d : ℕ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1} :
    pointedSphereHomeomorph.{u} d x = TopCat.sphereBasepoint.{u} d ↔
      (x : EuclideanSpace ℝ (Fin (d + 1))) = TauCeti.spherePole (Fintype.card_fin (d + 1)) := by
  rw [← pointedSphereHomeomorph_pole.{u} d, (pointedSphereHomeomorph.{u} d).injective.eq_iff,
    Subtype.ext_iff]

/-- Top-cell characteristic map `Fin d → ℝ` into `TopCat.sphere.{u} d` sending `ball 0 1`
bijectively onto `(TopCat.sphere.{u} d) \ {TopCat.sphereBasepoint.{u} d}` and collapsing
`sphere 0 1` to `TopCat.sphereBasepoint.{u} d`. -/
private noncomputable def pointedSphereCellMap (d : ℕ) (y : Fin d → ℝ) : TopCat.sphere.{u} d :=
  pointedSphereHomeomorph.{u} d
    ⟨TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1)) y,
      TauCeti.sphereTopCellMap_mem_sphere (Fintype.card_fin (d + 1)) y⟩

private lemma continuousOn_pointedSphereCellMap (d : ℕ) :
    ContinuousOn (pointedSphereCellMap.{u} d) (closedBall (0 : Fin d → ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (pointedSphereHomeomorph.{u} d).continuous.comp
    ((TauCeti.continuousOn_sphereTopCellMap (Fintype.card_fin (d + 1))).domRestrict.subtype_mk
      fun y ↦ TauCeti.sphereTopCellMap_mem_sphere (Fintype.card_fin (d + 1)) y.val)

private lemma pointedSphereCellMap_of_mem_sphere {d : ℕ} {y : Fin d → ℝ}
    (hy : y ∈ sphere (0 : Fin d → ℝ) 1) :
    pointedSphereCellMap.{u} d y = TopCat.sphereBasepoint.{u} d := by
  rw [pointedSphereCellMap, pointedSphereHomeomorph_eq_basepoint_iff]
  exact TauCeti.sphereTopCellMap_apply_of_norm_eq_one (Fintype.card_fin (d + 1))
    (mem_sphere_zero_iff_norm.mp hy)

private lemma pointedSphereCellMap_ne_basepoint_of_mem_ball {d : ℕ} {y : Fin d → ℝ}
    (hy : y ∈ ball (0 : Fin d → ℝ) 1) :
    pointedSphereCellMap.{u} d y ≠ TopCat.sphereBasepoint.{u} d := by
  rw [pointedSphereCellMap, ne_eq, pointedSphereHomeomorph_eq_basepoint_iff]
  have hsrc : y ∈ (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).source := by
    rwa [TauCeti.sphereTopCellMap_source]
  have htgt := (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).map_source hsrc
  rw [TauCeti.sphereTopCellMap_target] at htgt
  exact htgt.2

private lemma injOn_pointedSphereCellMap_ball (d : ℕ) :
    InjOn (pointedSphereCellMap.{u} d) (ball (0 : Fin d → ℝ) 1) := by
  intro y₁ hy₁ y₂ hy₂ heq
  have h1 := Subtype.ext_iff.mp ((pointedSphereHomeomorph.{u} d).injective heq)
  have hs₁ : y₁ ∈ (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).source := by
    rwa [TauCeti.sphereTopCellMap_source]
  have hs₂ : y₂ ∈ (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).source := by
    rwa [TauCeti.sphereTopCellMap_source]
  exact (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).injOn hs₁ hs₂ h1

private lemma exists_mem_ball_pointedSphereCellMap_eq {d : ℕ} {z : TopCat.sphere.{u} d}
    (hz : z ≠ TopCat.sphereBasepoint.{u} d) :
    ∃ y ∈ ball (0 : Fin d → ℝ) 1, pointedSphereCellMap.{u} d y = z := by
  let s := (pointedSphereHomeomorph.{u} d).symm z
  have hs_ne : (s : EuclideanSpace ℝ (Fin (d + 1))) ≠
      TauCeti.spherePole (Fintype.card_fin (d + 1)) := by
    intro hp
    apply hz
    rw [← (pointedSphereHomeomorph.{u} d).apply_symm_apply z]
    exact pointedSphereHomeomorph_eq_basepoint_iff.mpr hp
  have hs_tgt : (s : EuclideanSpace ℝ (Fin (d + 1))) ∈
      (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).target := by
    rw [TauCeti.sphereTopCellMap_target]
    exact ⟨s.property, hs_ne⟩
  have hmem_src := (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).map_target hs_tgt
  rw [TauCeti.sphereTopCellMap_source] at hmem_src
  refine ⟨(TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).symm s.val, hmem_src, ?_⟩
  rw [pointedSphereCellMap]
  have hright := (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).right_inv hs_tgt
  have hsub : (⟨TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))
        ((TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).symm s.val),
      TauCeti.sphereTopCellMap_mem_sphere _ _⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) = s := Subtype.ext hright
  rw [hsub]
  exact (pointedSphereHomeomorph.{u} d).apply_symm_apply z

/-- If `K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F`, then
the ambient vertex type `ι` is finite because every singleton `{v}` is a face of `K`. -/
private theorem finite_of_eq_ofFacets {ι : Type u} {K : AbstractSimplicialComplex ι} {m : ℕ}
    {F : Fin m → Finset ι}
    (hK : K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F) :
    Finite ι := by
  classical
  let V : Finset ι := Finset.univ.biUnion F
  have hmem : ∀ v : ι, v ∈ V := fun v ↦ by
    have hvK : ({v} : Finset ι) ∈ _root_.PreAbstractSimplicialComplex.ofFacets F :=
      hK ▸ K.singleton_mem v
    obtain ⟨_, j, hvj⟩ := _root_.PreAbstractSimplicialComplex.mem_ofFacets_iff.mp hvK
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.singleton_subset_iff.mp hvj⟩
  exact Finite.of_injective (fun v : ι ↦ (⟨v, hmem v⟩ : V)) fun _ _ h ↦ congrArg Subtype.val h

/-- CW subcomplex of `K.Realization` carved out by `nonSpanningComplex F`. -/
private noncomputable def nonSpanningCWSubcomplex {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {m : ℕ} {F : Fin m → Finset ι}
    (hK : K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F) :
    let _ : CWComplex (univ : Set K.Realization) := realizationCWComplex K
    CWComplex.Subcomplex (univ : Set K.Realization) :=
  let _ : CWComplex (univ : Set K.Realization) := realizationCWComplex K
  let L := nonSpanningComplex F
  { carrier := {x : K.Realization | x.val.support ∈ L}
    I := fun n ↦ {c | (realizationCellEquiv K n c).val.val ∈ L}
    closed' := isClosed_setOf_support_mem (hK ▸ nonSpanningComplex_le_ofFacets F)
    union' := by
      ext x
      simp only [empty_union, mem_iUnion]
      constructor
      · rintro ⟨n, ⟨c, hcL⟩, hxc⟩
        have hxsupp : x.val.support = (realizationCellEquiv K n c).val.val := by
          have := openCell_realizationCellEquiv_symm K (realizationCellEquiv K n c)
          rw [Equiv.symm_apply_apply] at this
          simpa only [this, mem_ofPred_eq] using hxc
        change x.val.support ∈ L
        rwa [hxsupp]
      · intro hxL
        have hface : x.val.support ∈ K := support_mem K x
        have hne : x.val.support.Nonempty := K.isRelLowerSet_faces.prop_of_mem hface
        let n := x.val.support.card - 1
        have hcard : x.val.support.card = n + 1 :=
          (Nat.sub_add_cancel (Finset.card_pos.mpr hne)).symm
        let cell_x : RealizationCell K n := ⟨⟨x.val.support, hface⟩, hcard⟩
        refine ⟨n, ⟨(realizationCellEquiv K n).symm cell_x, ?_⟩, ?_⟩
        · change (realizationCellEquiv K n ((realizationCellEquiv K n).symm cell_x)).val.val ∈ L
          rw [Equiv.apply_symm_apply]
          exact hxL
        · rw [openCell_realizationCellEquiv_symm]
          rfl }

/-- Homotopy extension property for the closed realization subspace of `nonSpanningComplex F`. -/
private lemma hasHomotopyExtensionProperty_nonSpanningSet {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {m : ℕ} {F : Fin m → Finset ι}
    (hK : K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F) :
    TauCeti.HasHomotopyExtensionProperty
      ({x : K.Realization | x.val.support ∈ nonSpanningComplex F}) := by
  let _ : CWComplex (univ : Set K.Realization) := realizationCWComplex K
  let E := nonSpanningCWSubcomplex K hK
  let A : Set K.Realization := E
  have hHEP_univ :
      TauCeti.HasHomotopyExtensionProperty
        (Subtype.val ⁻¹' A : Set (univ : Set K.Realization)) := by
    let _ : RelCWComplex (univ : Set K.Realization) E := E.relCWComplex
    exact TauCeti.hasHomotopyExtensionProperty_base
      (C := (univ : Set K.Realization)) (D := (E : Set K.Realization))
  have himg : (Homeomorph.Set.univ K.Realization) ''
      (Subtype.val ⁻¹' A : Set (univ : Set K.Realization)) = A := by
    ext x
    simp [Homeomorph.Set.univ]
  change TauCeti.HasHomotopyExtensionProperty A
  rw [← himg]
  exact hHEP_univ.image (Homeomorph.Set.univ K.Realization)

private lemma notMem_nonSpanningSet_iff {ι : Type u} (K : AbstractSimplicialComplex ι)
    {d m : ℕ} {F : Fin m → Finset ι} (hF : IsShellingOrder d F)
    (hK : K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F)
    (x : K.Realization) :
    x ∉ ({x : K.Realization | x.val.support ∈ nonSpanningComplex F}) ↔
      ∃ j : {j : ULift.{u} (Fin m) // IsSpanningFacet F j.down},
        x.val.support = F j.val.down := by
  have hxF : x.val.support ∈ _root_.PreAbstractSimplicialComplex.ofFacets F := hK ▸ support_mem K x
  constructor
  · intro hxnotA
    obtain ⟨j, ⟨hj_mem, hsupp⟩, _⟩ :=
      (IsShellingOrder.mem_ofFacets_and_notMem_nonSpanningComplex_iff hF).mp ⟨hxF, hxnotA⟩
    exact ⟨⟨ULift.up j, mem_spanningFacets_iff.mp hj_mem⟩, hsupp⟩
  · rintro ⟨j, hsupp⟩ hxA
    exact IsShellingOrder.notMem_nonSpanningComplex_of_isSpanningFacet hF j.property (hsupp ▸ hxA)

private noncomputable def nonSpanningSpanIndex {ι : Type u} (K : AbstractSimplicialComplex ι)
    {d m : ℕ} {F : Fin m → Finset ι} (hF : IsShellingOrder d F)
    (hK : K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F)
    {x : K.Realization} (hx : x ∉ ({x : K.Realization | x.val.support ∈ nonSpanningComplex F})) :
    {j : ULift.{u} (Fin m) // IsSpanningFacet F j.down} :=
  ((notMem_nonSpanningSet_iff K hF hK x).mp hx).choose

private lemma nonSpanningSpanIndex_eq {ι : Type u} (K : AbstractSimplicialComplex ι)
    {d m : ℕ} {F : Fin m → Finset ι} (hF : IsShellingOrder d F)
    (hK : K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F)
    {x : K.Realization} (hx : x ∉ ({x : K.Realization | x.val.support ∈ nonSpanningComplex F}))
    {j : {j : ULift.{u} (Fin m) // IsSpanningFacet F j.down}}
    (hsupp : x.val.support = F j.val.down) :
    nonSpanningSpanIndex K hF hK hx = j :=
  Subtype.ext (ULift.ext (hF.injective
    (((notMem_nonSpanningSet_iff K hF hK x).mp hx).choose_spec.symm.trans hsupp)))

private lemma facet_mem_of_eq_ofFacets {ι : Type u} (K : AbstractSimplicialComplex ι)
    {d m : ℕ} {F : Fin m → Finset ι} (hF : IsShellingOrder d F)
    (hK : K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F)
    (j : Fin m) : F j ∈ K := by
  have hne : (F j).Nonempty := Finset.card_pos.mp (by rw [IsShellingOrder.card_eq hF j]; omega)
  rw [← mem_toPreAbstractSimplicialComplex, hK]
  exact _root_.PreAbstractSimplicialComplex.mem_ofFacets_iff.mpr ⟨hne, j, Finset.Subset.rfl⟩

private noncomputable def nonSpanningCollapseFun {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F)
    (hK : K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F) :
    K.Realization →
      TauCeti.WedgeSum (fun _ : {j : ULift.{u} (Fin m) // IsSpanningFacet F j.down} ↦
        TopCat.sphereBasepoint.{u} d) := fun x ↦ by
  classical
  let J := {j : ULift.{u} (Fin m) // IsSpanningFacet F j.down}
  let baseFam : J → TopCat.sphere.{u} d := fun _ ↦ TopCat.sphereBasepoint.{u} d
  let A : Set K.Realization := {x | x.val.support ∈ nonSpanningComplex F}
  exact if hx : x ∈ A then TauCeti.WedgeSum.base baseFam
  else
    let j : J := nonSpanningSpanIndex K hF hK hx
    let spanCell : RealizationCell K d :=
      ⟨⟨F j.val.down, facet_mem_of_eq_ofFacets K hF hK j.val.down⟩,
        IsShellingOrder.card_eq hF j.val.down⟩
    TauCeti.WedgeSum.incl baseFam j (pointedSphereCellMap.{u} d (spanCell.characteristicMap.symm x))

private lemma nonSpanningCollapseFun_of_mem {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F)
    (hK : K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F)
    {x : K.Realization} (hx : x.val.support ∈ nonSpanningComplex F) :
    nonSpanningCollapseFun K hF hK x =
      TauCeti.WedgeSum.base (fun _ : {j : ULift.{u} (Fin m) // IsSpanningFacet F j.down} ↦
        TopCat.sphereBasepoint.{u} d) := by
  dsimp only [nonSpanningCollapseFun]
  exact dite_eq_left hx

private lemma nonSpanningCollapseFun_span_ball {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F)
    (hK : K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F)
    (j : {j : ULift.{u} (Fin m) // IsSpanningFacet F j.down})
    (hj_mem : F j.val.down ∈ K) {y : Fin d → ℝ} (hy : y ∈ ball 0 1) :
    let spanCell : RealizationCell K d :=
      ⟨⟨F j.val.down, hj_mem⟩, IsShellingOrder.card_eq hF j.val.down⟩
    nonSpanningCollapseFun K hF hK (spanCell.characteristicMap y) =
      TauCeti.WedgeSum.incl (fun _ ↦ TopCat.sphereBasepoint.{u} d) j
        (pointedSphereCellMap.{u} d y) := by
  intro spanCell
  have hysrc : y ∈ spanCell.characteristicMap.source := by
    rwa [RealizationCell.characteristicMap_source]
  have hsupp : (spanCell.characteristicMap y).val.support = F j.val.down := by
    have hmem := spanCell.characteristicMap.map_source hysrc
    rwa [RealizationCell.characteristicMap_target, mem_ofPred_eq] at hmem
  have hnotA : spanCell.characteristicMap y ∉
      ({x : K.Realization | x.val.support ∈ nonSpanningComplex F}) :=
    (notMem_nonSpanningSet_iff K hF hK _).mpr ⟨j, hsupp⟩
  dsimp only [nonSpanningCollapseFun]
  rw [dite_eq_right hnotA]
  simp only [nonSpanningSpanIndex_eq K hF hK hnotA hsupp]
  have hcell_eq : (⟨⟨F j.val.down, facet_mem_of_eq_ofFacets K hF hK j.val.down⟩,
      IsShellingOrder.card_eq hF j.val.down⟩ : RealizationCell K d) = spanCell := rfl
  rw [hcell_eq, spanCell.characteristicMap.left_inv hysrc]

private lemma nonSpanningCollapseFun_span_closedBall {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F)
    (hK : K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F)
    (j : {j : ULift.{u} (Fin m) // IsSpanningFacet F j.down})
    (hj_mem : F j.val.down ∈ K) {y : Fin d → ℝ} (hy : y ∈ closedBall 0 1) :
    let spanCell : RealizationCell K d :=
      ⟨⟨F j.val.down, hj_mem⟩, IsShellingOrder.card_eq hF j.val.down⟩
    nonSpanningCollapseFun K hF hK (spanCell.characteristicMap y) =
      TauCeti.WedgeSum.incl (fun _ ↦ TopCat.sphereBasepoint.{u} d) j
        (pointedSphereCellMap.{u} d y) := by
  intro spanCell
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hy) with hlt | heq
  · exact nonSpanningCollapseFun_span_ball K hF hK j hj_mem (mem_ball_zero_iff.mpr hlt)
  · have hysph : y ∈ sphere (0 : Fin d → ℝ) 1 := mem_sphere_zero_iff_norm.mpr heq
    have hssub : (spanCell.characteristicMap y).val.support ⊂ F j.val.down := by
      have himg : spanCell.characteristicMap y ∈ spanCell.characteristicMap '' sphere 0 1 :=
        ⟨y, hysph, rfl⟩
      simpa only [RealizationCell.image_characteristicMap_sphere, mem_ofPred_eq] using himg
    have hne : (spanCell.characteristicMap y).val.support.Nonempty :=
      K.isRelLowerSet_faces.prop_of_mem (support_mem K _)
    rw [nonSpanningCollapseFun_of_mem K hF hK
        (IsShellingOrder.mem_nonSpanningComplex_of_ssubset hF j.property hne hssub),
      pointedSphereCellMap_of_mem_sphere hysph, TauCeti.WedgeSum.incl_apply_self]

private lemma continuous_nonSpanningCollapseFun {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F)
    (hK : K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F) :
    let _ : Finite ι := finite_of_eq_ofFacets hK
    Continuous (nonSpanningCollapseFun K hF hK) := by
  classical
  let _ : Finite ι := finite_of_eq_ofFacets hK
  let _ : CWComplex (univ : Set K.Realization) := realizationCWComplex K
  rw [← (Homeomorph.Set.univ K.Realization).comp_continuous_iff']
  refine TauCeti.continuous_complex_iff
    (C := (univ : Set K.Realization)) (D := (∅ : Set K.Realization)).mpr ⟨fun n c ↦ ?_,
      continuous_of_discreteTopology⟩
  let rc : RealizationCell K n := realizationCellEquiv K n c
  rw [((realizationCellEquiv K n).symm_apply_apply c).symm]
  by_cases hrcL : rc.val.val ∈ nonSpanningComplex F
  · have hconst : (fun y : closedBall (0 : Fin n → ℝ) 1 ↦
        nonSpanningCollapseFun K hF hK (RelCWComplex.map (C := (univ : Set K.Realization)) n
          ((realizationCellEquiv K n).symm rc) y)) =
        fun _ ↦ TauCeti.WedgeSum.base _ := by
      funext y
      rw [map_realizationCellEquiv_symm]
      refine nonSpanningCollapseFun_of_mem K hF hK ?_
      have hsub : (rc.characteristicMap y).val.support ⊆ rc.val.val := by
        have himg : rc.characteristicMap y ∈ rc.characteristicMap '' closedBall 0 1 :=
            ⟨y, y.property, rfl⟩
        simpa only [RealizationCell.image_characteristicMap_closedBall, mem_ofPred_eq] using himg
      exact ((nonSpanningComplex F).isRelLowerSet_faces hrcL).2 hsub
        (K.isRelLowerSet_faces.prop_of_mem (support_mem K _))
    change Continuous fun y : closedBall (0 : Fin n → ℝ) 1 ↦
      nonSpanningCollapseFun K hF hK (RelCWComplex.map (C := (univ : Set K.Realization)) n
        ((realizationCellEquiv K n).symm rc) y)
    rw [hconst]
    exact continuous_const
  · obtain ⟨j₀, ⟨hj₀_span, hj₀_eq⟩, _⟩ :=
      (IsShellingOrder.mem_ofFacets_and_notMem_nonSpanningComplex_iff hF).mp ⟨hK ▸
          rc.val.property, hrcL⟩
    have hnd : n = d := by
      have hc1 := rc.property
      rw [hj₀_eq, IsShellingOrder.card_eq hF j₀] at hc1
      omega
    subst hnd
    let j : {j : ULift.{u} (Fin m) // IsSpanningFacet F j.down} :=
      ⟨ULift.up j₀, mem_spanningFacets_iff.mp hj₀_span⟩
    have hj_mem : F j.val.down ∈ K := by rw [← hj₀_eq]; exact rc.val.property
    let spanCell : RealizationCell K n :=
      ⟨⟨F j.val.down, hj_mem⟩, IsShellingOrder.card_eq hF j.val.down⟩
    have hrc_span : rc = spanCell := Subtype.ext (Subtype.ext hj₀_eq)
    change Continuous fun y : closedBall (0 : Fin n → ℝ) 1 ↦
      nonSpanningCollapseFun K hF hK (RelCWComplex.map (C := (univ : Set K.Realization)) n
        ((realizationCellEquiv K n).symm rc) y)
    have hfun_eq : (fun y : closedBall (0 : Fin n → ℝ) 1 ↦
        nonSpanningCollapseFun K hF hK (RelCWComplex.map (C := (univ : Set K.Realization)) n
          ((realizationCellEquiv K n).symm rc) y)) =
        fun y : closedBall (0 : Fin n → ℝ) 1 ↦
          TauCeti.WedgeSum.incl (fun _ ↦ TopCat.sphereBasepoint.{u} n) j
            (pointedSphereCellMap.{u} n y.val) := by
      funext y
      rw [map_realizationCellEquiv_symm, hrc_span]
      exact nonSpanningCollapseFun_span_closedBall K hF hK j hj_mem y.property
    rw [hfun_eq]
    exact (TauCeti.WedgeSum.incl _ j).continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp (continuousOn_pointedSphereCellMap.{u} n))

private lemma surjective_nonSpanningCollapseFun {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F)
    (hK : K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F)
    [Nonempty {x : K.Realization | x.val.support ∈ nonSpanningComplex F}] :
    Function.Surjective (nonSpanningCollapseFun K hF hK) := fun w ↦ by
  induction w using TauCeti.WedgeSum.ind with
  | base =>
    obtain ⟨a₀⟩ := ‹Nonempty {x : K.Realization | x.val.support ∈ nonSpanningComplex F}›
    exact ⟨a₀.val, nonSpanningCollapseFun_of_mem K hF hK a₀.property⟩
  | incl j z =>
    by_cases hz : z = TopCat.sphereBasepoint.{u} d
    · subst hz
      rw [TauCeti.WedgeSum.incl_apply_self]
      obtain ⟨a₀⟩ := ‹Nonempty {x : K.Realization | x.val.support ∈ nonSpanningComplex F}›
      exact ⟨a₀.val, nonSpanningCollapseFun_of_mem K hF hK a₀.property⟩
    · have hj_mem := facet_mem_of_eq_ofFacets K hF hK j.val.down
      let spanCell : RealizationCell K d :=
        ⟨⟨F j.val.down, hj_mem⟩, IsShellingOrder.card_eq hF j.val.down⟩
      obtain ⟨y, hy_ball, hy_eq⟩ := exists_mem_ball_pointedSphereCellMap_eq.{u} hz
      refine ⟨spanCell.characteristicMap y, ?_⟩
      rw [nonSpanningCollapseFun_span_ball K hF hK j hj_mem hy_ball, hy_eq]

private lemma fiber_nonSpanningCollapseFun {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F)
    (hK : K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F)
    (x₁ x₂ : K.Realization) :
    nonSpanningCollapseFun K hF hK x₁ = nonSpanningCollapseFun K hF hK x₂ ↔
      x₁ = x₂ ∨
        x₁ ∈ ({x : K.Realization | x.val.support ∈ nonSpanningComplex F}) ∧
        x₂ ∈ ({x : K.Realization | x.val.support ∈ nonSpanningComplex F}) := by
  let A : Set K.Realization := {x | x.val.support ∈ nonSpanningComplex F}
  have hF_mem_K : ∀ j : Fin m, F j ∈ K := facet_mem_of_eq_ofFacets K hF hK
  have hnotA_repr : ∀ {x : K.Realization}, x ∉ A →
      ∃ (j : {j : ULift.{u} (Fin m) // IsSpanningFacet F j.down}) (y : Fin d → ℝ),
        y ∈ ball 0 1 ∧
        RealizationCell.characteristicMap
          (⟨⟨F j.val.down, hF_mem_K j.val.down⟩, IsShellingOrder.card_eq hF j.val.down⟩ :
            RealizationCell K d) y = x := by
    intro x hx
    obtain ⟨j, hsupp⟩ := (notMem_nonSpanningSet_iff K hF hK x).mp hx
    let cell : RealizationCell K d :=
      ⟨⟨F j.val.down, hF_mem_K j.val.down⟩, IsShellingOrder.card_eq hF j.val.down⟩
    have hxtgt : x ∈ cell.characteristicMap.target := by
      rw [RealizationCell.characteristicMap_target, mem_ofPred_eq]; exact hsupp
    refine ⟨j, cell.characteristicMap.symm x, ?_, cell.characteristicMap.right_inv hxtgt⟩
    rw [← RealizationCell.characteristicMap_source cell]
    exact cell.characteristicMap.map_target hxtgt
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_cases hx₁ : x₁ ∈ A
    · by_cases hx₂ : x₂ ∈ A
      · exact Or.inr ⟨hx₁, hx₂⟩
      · obtain ⟨j₂, y₂, hy₂, rfl⟩ := hnotA_repr hx₂
        rw [nonSpanningCollapseFun_of_mem K hF hK hx₁,
          nonSpanningCollapseFun_span_ball K hF hK j₂ (hF_mem_K j₂.val.down) hy₂, eq_comm,
          TauCeti.WedgeSum.incl_eq_base_iff] at heq
        exact absurd heq (pointedSphereCellMap_ne_basepoint_of_mem_ball hy₂)
    · by_cases hx₂ : x₂ ∈ A
      · obtain ⟨j₁, y₁, hy₁, rfl⟩ := hnotA_repr hx₁
        rw [nonSpanningCollapseFun_span_ball K hF hK j₁ (hF_mem_K j₁.val.down) hy₁,
          nonSpanningCollapseFun_of_mem K hF hK hx₂, TauCeti.WedgeSum.incl_eq_base_iff] at heq
        exact absurd heq (pointedSphereCellMap_ne_basepoint_of_mem_ball hy₁)
      · obtain ⟨j₁, y₁, hy₁, rfl⟩ := hnotA_repr hx₁
        obtain ⟨j₂, y₂, hy₂, rfl⟩ := hnotA_repr hx₂
        rw [nonSpanningCollapseFun_span_ball K hF hK j₁ (hF_mem_K j₁.val.down) hy₁,
          nonSpanningCollapseFun_span_ball K hF hK j₂ (hF_mem_K j₂.val.down) hy₂,
          TauCeti.WedgeSum.incl_eq_incl_iff] at heq
        rcases heq with ⟨hb₁, _⟩ | hsig
        · exact absurd hb₁ (pointedSphereCellMap_ne_basepoint_of_mem_ball hy₁)
        · obtain ⟨rfl, hz⟩ := Sigma.mk.inj hsig
          exact Or.inl (congrArg _ (injOn_pointedSphereCellMap_ball.{u} d hy₁ hy₂ (eq_of_heq hz)))
  · rintro (rfl | ⟨hx₁, hx₂⟩)
    · rfl
    · rw [nonSpanningCollapseFun_of_mem K hF hK hx₁, nonSpanningCollapseFun_of_mem K hF hK hx₂]

/-- Linear-ordered core of Kozlov's shellable homotopy equivalence: assuming `[LinearOrder ι]`,
constructs the quotient homotopy equivalence collapsing the contractible CW subcomplex of
`nonSpanningComplex F` onto a wedge of `d`-spheres indexed by
`{j : ULift.{u} (Fin m) // IsSpanningFacet F j.down}`. -/
private noncomputable def realizationHomotopyEquivSphereWedgeOfLinearOrder {ι : Type u}
    [LinearOrder ι] (K : AbstractSimplicialComplex ι) {d m : ℕ} (hm : 0 < m)
    {F : Fin m → Finset ι} (hF : IsShellingOrder d F)
    (hK : K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F) :
    K.Realization ≃ₕ
      TopCat.sphereWedge.{u}
        (fun _ : {j : ULift.{u} (Fin m) // IsSpanningFacet F j.down} ↦ d) := by
  classical
  -- Step 1: Compactness of `K.Realization` and contractibility + HEP of `A`.
  have _ : Finite ι := finite_of_eq_ofFacets hK
  let A : Set K.Realization := {x | x.val.support ∈ nonSpanningComplex F}
  have hL_coll : _root_.PreAbstractSimplicialComplex.Collapsible (nonSpanningComplex F) :=
    IsShellingOrder.collapsible_nonSpanningComplex hm hF
  have _ : ContractibleSpace A :=
    hL_coll.contractibleSpace (hK ▸ nonSpanningComplex_le_ofFacets F)
  have hHEP_A : TauCeti.HasHomotopyExtensionProperty A :=
    hasHomotopyExtensionProperty_nonSpanningSet K hK
  -- Step 2: Hausdorff property of the sphere wedge target.
  let J := {j : ULift.{u} (Fin m) // IsSpanningFacet F j.down}
  have _ : ∀ _ : J, T2Space (TopCat.sphere.{u} d) :=
    fun _ ↦ TauCeti.t2Space_diskBoundary.{u} (d + 1)
  -- Step 3: Collapse quotient map `K.Realization → W` gives `K.Realization ≃ₕ W`.
  have hq_cont : Continuous (nonSpanningCollapseFun K hF hK) :=
    continuous_nonSpanningCollapseFun K hF hK
  let qMap : C(K.Realization, TopCat.sphereWedge.{u} (fun _ : J ↦ d)) :=
    ⟨nonSpanningCollapseFun K hF hK, hq_cont⟩
  exact hHEP_A.collapseHomotopyEquiv (q := qMap)
    (hq_cont.isClosedMap.isQuotientMap hq_cont (surjective_nonSpanningCollapseFun K hF hK))
    (fiber_nonSpanningCollapseFun K hF hK)

/-- Reindexing homeomorphism for `TopCat.sphereWedge` across universes along an equivalence
`J₁ ≃ J₂` of constant dimension `d`. -/
private noncomputable def sphereWedgeReindexHomeomorph {J₁ : Type u} {J₂ : Type v}
    (e : J₁ ≃ J₂) (d : ℕ) :
    TopCat.sphereWedge.{u} (fun _ : J₁ ↦ d) ≃ₜ TopCat.sphereWedge.{v} (fun _ : J₂ ↦ d) :=
  let b₁ : J₁ → TopCat.sphere.{u} d := fun _ ↦ TopCat.sphereBasepoint.{u} d
  let b₂ : J₂ → TopCat.sphere.{v} d := fun _ ↦ TopCat.sphereBasepoint.{v} d
  let sEquiv : TopCat.sphere.{u} d ≃ₜ TopCat.sphere.{v} d :=
    Homeomorph.ulift.trans Homeomorph.ulift.symm
  have hs_base : sEquiv (TopCat.sphereBasepoint.{u} d) = TopCat.sphereBasepoint.{v} d := by
    rw [TopCat.sphereBasepoint_def, TopCat.sphereBasepoint_def]
    rfl
  have hs_symm_base :
      sEquiv.symm (TopCat.sphereBasepoint.{v} d) = TopCat.sphereBasepoint.{u} d := by
    rw [← hs_base]
    exact sEquiv.symm_apply_apply _
  let fwd : C(TauCeti.WedgeSum b₁, TauCeti.WedgeSum b₂) :=
    TauCeti.WedgeSum.lift
      (fun i ↦ (TauCeti.WedgeSum.incl b₂ (e i)).comp sEquiv.toContinuousMap)
      (TauCeti.WedgeSum.base b₂)
      (fun i ↦ by dsimp; rw [hs_base, TauCeti.WedgeSum.incl_apply_self])
  let bwd : C(TauCeti.WedgeSum b₂, TauCeti.WedgeSum b₁) :=
    TauCeti.WedgeSum.lift
      (fun j ↦ (TauCeti.WedgeSum.incl b₁ (e.symm j)).comp sEquiv.symm.toContinuousMap)
      (TauCeti.WedgeSum.base b₁)
      (fun j ↦ by dsimp; rw [hs_symm_base, TauCeti.WedgeSum.incl_apply_self])
  { toFun := fwd
    invFun := bwd
    left_inv := fun w ↦ by
      induction w using TauCeti.WedgeSum.ind with
      | base =>
        rw [TauCeti.WedgeSum.lift_base, TauCeti.WedgeSum.lift_base]
      | incl i z =>
        rw [TauCeti.WedgeSum.lift_incl, ContinuousMap.comp_apply,
          TauCeti.WedgeSum.lift_incl, ContinuousMap.comp_apply, Equiv.symm_apply_apply]
        exact congrArg _ (sEquiv.symm_apply_apply z)
    right_inv := fun w ↦ by
      induction w using TauCeti.WedgeSum.ind with
      | base =>
        rw [TauCeti.WedgeSum.lift_base, TauCeti.WedgeSum.lift_base]
      | incl j z =>
        rw [TauCeti.WedgeSum.lift_incl, ContinuousMap.comp_apply,
          TauCeti.WedgeSum.lift_incl, ContinuousMap.comp_apply, Equiv.apply_symm_apply]
        exact congrArg _ (sEquiv.apply_symm_apply z)
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

/-- Homeomorphism identifying `TopCat.sphereWedge.{0} (fun _ : Fin β ↦ d)` with
`TopCat.sphereBouquet β d` via `TopCat.sphereBouquet_def`. -/
private noncomputable def sphereWedgeHomeomorphSphereBouquet (β d : ℕ) :
    TopCat.sphereWedge.{0} (fun _ : Fin β ↦ d) ≃ₜ TopCat.sphereBouquet β d :=
  TopCat.homeoOfIso (CategoryTheory.eqToIso (TopCat.sphereBouquet_def β d).symm)

private lemma pos_of_eq_ofFacets {ι : Type u} [Nonempty ι] {K : AbstractSimplicialComplex ι}
    {m : ℕ} {F : Fin m → Finset ι}
    (heq : K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F) :
    0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · obtain ⟨v⟩ := ‹Nonempty ι›
    have hv : ({v} : Finset ι) ∈ _root_.PreAbstractSimplicialComplex.ofFacets F :=
      heq ▸ K.singleton_mem v
    rw [_root_.PreAbstractSimplicialComplex.ofFacets_zero] at hv
    exact hv.elim
  · exact hm_pos

/-- **Kozlov's homotopy theorem (universe-polymorphic wedge form).** For any abstract simplicial
complex `K` on `ι : Type u` whose underlying precomplex is generated by a nonempty shelling order
`F : Fin m → Finset ι` (`0 < m`) of dimension `d`, `K.Realization` is homotopy equivalent to the
wedge of `d`-spheres indexed by the spanning facets of `F` (uniformly for all `d : ℕ`). -/
noncomputable def realizationHomotopyEquivSphereWedge {ι : Type u}
    (K : AbstractSimplicialComplex ι) {d m : ℕ} (hm : 0 < m) {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F)
    (hK : K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F) :
    K.Realization ≃ₕ
      TopCat.sphereWedge.{u}
        (fun _ : {j : ULift.{u} (Fin m) // IsSpanningFacet F j.down} ↦ d) := by
  have _ : Finite ι := finite_of_eq_ofFacets hK
  let eFin : ι ≃ Fin (Nat.card ι) := Finite.equivFin ι
  let instLO : LinearOrder ι := LinearOrder.lift' eFin eFin.injective
  exact @realizationHomotopyEquivSphereWedgeOfLinearOrder ι instLO K d m hm F hF hK

/-- **Kozlov's homotopy theorem (`TopCat.sphereBouquet` form).** For any abstract simplicial
complex `K` on `ι : Type u` whose underlying precomplex is generated by a nonempty shelling order
`F : Fin m → Finset ι` (`0 < m`) of dimension `d`, `K.Realization` is homotopy equivalent to
`TopCat.sphereBouquet (spanningFacetCount F) d`, valid uniformly for all `d : ℕ` (including `d = 0`)
and all spanning-facet counts (including `0`). -/
noncomputable def realizationHomotopyEquivSphereBouquet {ι : Type u}
    (K : AbstractSimplicialComplex ι) {d m : ℕ} (hm : 0 < m) {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F)
    (hK : K.toPreAbstractSimplicialComplex = _root_.PreAbstractSimplicialComplex.ofFacets F) :
    K.Realization ≃ₕ TopCat.sphereBouquet (spanningFacetCount F) d := by
  let β := spanningFacetCount F
  let J := {j : ULift.{u} (Fin m) // IsSpanningFacet F j.down}
  let eSpan : J ≃ Fin β :=
    (Equiv.subtypeEquiv Equiv.ulift fun j ↦ mem_spanningFacets_iff.symm).trans
      ((spanningFacets F).orderIsoOfFin (spanningFacetCount_def F).symm).symm.toEquiv
  exact (realizationHomotopyEquivSphereWedge K hm hF hK).trans
    (((sphereWedgeReindexHomeomorph.{u, 0} eSpan d).trans
      (sphereWedgeHomeomorphSphereBouquet β d)).toHomotopyEquiv)

/-- Universe-polymorphic existence form of Kozlov's homotopy theorem for a shellable abstract
simplicial complex `K` on a nonempty vertex type `ι : Type u`: there exists `β : ℕ` with
`(K.toPreAbstractSimplicialComplex.hNumber (d + 1) (d + 1) : ℤ) = β` such that `K.Realization` is
homotopy equivalent to `TopCat.sphereWedge.{u} (fun _ : ULift.{u} (Fin β) ↦ d)`. -/
theorem IsShellable.exists_realizationHomotopyEquivSphereWedge {ι : Type u} [Nonempty ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hK : K.IsShellable d) :
    ∃ β : ℕ, K.toPreAbstractSimplicialComplex.hNumber (d + 1) (d + 1) = (β : ℤ) ∧
      Nonempty (K.Realization ≃ₕ TopCat.sphereWedge.{u} (fun _ : ULift.{u} (Fin β) ↦ d)) := by
  obtain ⟨m, F, hF, heq⟩ := isShellable_iff.mp hK
  have hm : 0 < m := pos_of_eq_ofFacets heq
  let β := spanningFacetCount F
  let J := {j : ULift.{u} (Fin m) // IsSpanningFacet F j.down}
  let eSpan : J ≃ ULift.{u} (Fin β) :=
    ((Equiv.subtypeEquiv Equiv.ulift fun j ↦ mem_spanningFacets_iff.symm).trans
      ((spanningFacets F).orderIsoOfFin (spanningFacetCount_def F).symm).symm.toEquiv).trans
      Equiv.ulift.symm
  refine ⟨β, heq ▸ IsShellingOrder.hNumber_top_eq_spanningFacetCount hm hF,
    ⟨(realizationHomotopyEquivSphereWedge K hm hF heq).trans
      (sphereWedgeReindexHomeomorph.{u, u} eSpan d).toHomotopyEquiv⟩⟩

/-- Existence form of Kozlov's homotopy theorem for a shellable abstract simplicial complex `K` on
a nonempty vertex type `ι : Type u`: `K.Realization` is homotopy equivalent to
`TopCat.sphereBouquet β d` with
`(β : ℤ) = K.toPreAbstractSimplicialComplex.hNumber (d + 1) (d + 1)`. -/
theorem IsShellable.exists_realizationHomotopyEquivSphereBouquet {ι : Type u} [Nonempty ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hK : K.IsShellable d) :
    ∃ β : ℕ, K.toPreAbstractSimplicialComplex.hNumber (d + 1) (d + 1) = (β : ℤ) ∧
      Nonempty (K.Realization ≃ₕ TopCat.sphereBouquet β d) := by
  obtain ⟨m, F, hF, heq⟩ := isShellable_iff.mp hK
  have hm : 0 < m := pos_of_eq_ofFacets heq
  exact ⟨spanningFacetCount F, heq ▸ IsShellingOrder.hNumber_top_eq_spanningFacetCount hm hF,
    ⟨realizationHomotopyEquivSphereBouquet K hm hF heq⟩⟩

end KozlovHomotopy

end AbstractSimplicialComplex

/-! ### 4. Concrete witnesses: full simplices and simplex boundaries -/

namespace PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

section Witnesses

/-- On `Fin 3`, the single-facet shelling of the `2`-simplex `{0, 1, 2}` has `0` spanning facets.
-/
theorem spanningFacetCount_fin_three_simplex_eq_zero :
    spanningFacetCount (fun _ : Fin 1 ↦ ({0, 1, 2} : Finset (Fin 3))) = 0 := by
  rw [spanningFacetCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro j hj
  obtain rfl : j = 0 := Fin.ext (by omega)
  exact not_isSpanningFacet_zero_of_nonempty (by decide) (by simp)
    (mem_spanningFacets_iff.mp hj)

/-- On `Fin 3`, the standard shelling `j ↦ Finset.univ.erase j` of the hollow triangle
`∂Δ^2` has spanning facet count `1` (uniquely attained at `j = 2`). -/
theorem spanningFacetCount_fin_three_boundary_eq_one :
    spanningFacetCount (fun j : Fin 3 ↦ (Finset.univ : Finset (Fin 3)).erase j) = 1 := by
  let F : Fin 3 → Finset (Fin 3) := fun j ↦ Finset.univ.erase j
  have hshell : IsShellingOrder 1 F := by
    refine isShellingOrder_iff_finset.mpr ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases j <;> decide
    · refine ⟨i, i, hij, Finset.mem_erase.mpr ⟨hij.ne, Finset.mem_univ _⟩, Finset.Subset.rfl, ?_⟩
      dsimp only [F]
      ext y
      simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ]
      tauto
  have hspan_iff : ∀ j : Fin 3, j ∈ spanningFacets F ↔ j = 2 := by
    intro j
    rw [mem_spanningFacets_iff, IsShellingOrder.isSpanningFacet_iff_inter_eq_erase hshell]
    have hjcases : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hjcases with rfl | rfl | rfl
    · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
      obtain ⟨i, hi, _⟩ := h 1 (by decide)
      exact absurd hi (Nat.not_lt_zero i.val)
    · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
      obtain ⟨i, hi, hier⟩ := h 2 (by decide)
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
      exact absurd hier (by decide)
    · refine ⟨fun _ ↦ rfl, fun _ x hx ↦ ?_⟩
      have hxcases : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
      rcases hxcases with rfl | rfl | rfl
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact absurd hx (by decide)
  have heq : spanningFacets F = {2} := Finset.ext fun j ↦ by
    rw [hspan_iff, Finset.mem_singleton]
  rw [spanningFacetCount_def, heq, Finset.card_singleton]

end Witnesses

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex

section Witnesses

/-- Witness (`β = 0`): the weak geometric realization of the full `d`-simplex
`(⊤ : AbstractSimplicialComplex (Fin (d + 1)))` is homotopy equivalent to
`TopCat.sphereBouquet 0 d` via Kozlov's homotopy theorem. -/
noncomputable def topRealizationHomotopyEquivSphereBouquetZero (d : ℕ) :
    (⊤ : AbstractSimplicialComplex (Fin (d + 1))).Realization ≃ₕ TopCat.sphereBouquet 0 d := by
  let F : Fin 1 → Finset (Fin (d + 1)) := fun _ ↦ Finset.univ
  have hF : _root_.PreAbstractSimplicialComplex.IsShellingOrder d F :=
    _root_.PreAbstractSimplicialComplex.isShellingOrder_iff.mpr
      ⟨fun _ ↦ Finset.card_fin (d + 1), fun i j hij ↦ absurd hij (by omega)⟩
  have htop : (⊤ : AbstractSimplicialComplex (Fin (d + 1))).toPreAbstractSimplicialComplex =
      _root_.PreAbstractSimplicialComplex.ofFacets F :=
    SetLike.ext fun σ ↦ by
      rw [mem_toPreAbstractSimplicialComplex, TauCeti.AbstractSimplicialComplex.mem_top_iff,
        _root_.PreAbstractSimplicialComplex.ofFacets_singleton,
        _root_.PreAbstractSimplicialComplex.mem_simplex]
      exact ⟨fun hne ↦ ⟨hne, Finset.subset_univ σ⟩, fun ⟨hne, _⟩ ↦ hne⟩
  have hcount : spanningFacetCount F = 0 := by
    rw [spanningFacetCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    obtain rfl : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    exact not_isSpanningFacet_zero Nat.zero_lt_one (IsShellingOrder.card_eq hF)
      (mem_spanningFacets_iff.mp hj)
  exact hcount ▸ realizationHomotopyEquivSphereBouquet
    (⊤ : AbstractSimplicialComplex (Fin (d + 1))) Nat.zero_lt_one hF htop

/-- Witness (`β = 1`): for every `d : ℕ` (including `d = 0`), the weak geometric realization of
`standardSuccSimplexBoundary d` on `Fin (d + 2)` is homotopy equivalent to
`TopCat.sphereBouquet 1 d` via Kozlov's homotopy theorem. -/
noncomputable def standardSuccSimplexBoundaryHomotopyEquivSphereBouquetOne (d : ℕ) :
    (standardSuccSimplexBoundary d).Realization ≃ₕ TopCat.sphereBouquet 1 d := by
  let F : Fin (d + 2) → Finset (Fin (d + 2)) := fun j ↦ Finset.univ.erase j
  have hF : _root_.PreAbstractSimplicialComplex.IsShellingOrder d F := by
    refine _root_.PreAbstractSimplicialComplex.isShellingOrder_iff_finset.mpr
      ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · dsimp only [F]
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      omega
    · refine ⟨i, i, hij, Finset.mem_erase.mpr ⟨hij.ne, Finset.mem_univ i⟩, Finset.Subset.rfl, ?_⟩
      dsimp only [F]
      ext y
      simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ]
      tauto
  have hbd : (standardSuccSimplexBoundary d).toPreAbstractSimplicialComplex =
      _root_.PreAbstractSimplicialComplex.ofFacets F := by
    rw [standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
    refine SetLike.ext fun σ ↦ ?_
    rw [_root_.PreAbstractSimplicialComplex.mem_simplexBoundary,
      _root_.PreAbstractSimplicialComplex.mem_ofFacets_iff]
    constructor
    · rintro ⟨hne, hssub⟩
      obtain ⟨j, _, hjnot⟩ := Finset.exists_of_ssubset hssub
      exact ⟨hne, j, Finset.subset_erase.mpr ⟨Finset.subset_univ σ, hjnot⟩⟩
    · rintro ⟨hne, j, hsub⟩
      exact ⟨hne, hsub.trans_ssubset (Finset.erase_ssubset (Finset.mem_univ j))⟩
  let topIdx : Fin (d + 2) := ⟨d + 1, by omega⟩
  have hspan_eq : spanningFacets F = {topIdx} := by
    ext j
    rw [mem_spanningFacets_iff, IsShellingOrder.isSpanningFacet_iff_inter_eq_erase hF,
      Finset.mem_singleton]
    constructor
    · intro hall
      by_contra hjne
      have hjlt : j < topIdx := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjne
      have htop_mem : topIdx ∈ F j := Finset.mem_erase.mpr ⟨Ne.symm hjne, Finset.mem_univ _⟩
      obtain ⟨i, hij, hier⟩ := hall topIdx htop_mem
      have hi_mem_er : i ∈ (F j).erase topIdx :=
        Finset.mem_erase.mpr ⟨(hij.trans hjlt).ne, Finset.mem_erase.mpr ⟨hij.ne, Finset.mem_univ _⟩⟩
      rw [← hier] at hi_mem_er
      exact (Finset.mem_erase.mp (Finset.mem_inter.mp hi_mem_er).1).1 rfl
    · rintro rfl x hx
      have hxitop : x ≠ topIdx := (Finset.mem_erase.mp hx).1
      have hxlt : x < topIdx := lt_of_le_of_ne (Nat.le_of_lt_succ x.isLt) hxitop
      refine ⟨x, hxlt, ?_⟩
      dsimp only [F]
      ext y
      simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ]
      tauto
  have hcount : spanningFacetCount F = 1 := by
    rw [spanningFacetCount_def, hspan_eq, Finset.card_singleton]
  exact hcount ▸ realizationHomotopyEquivSphereBouquet
    (standardSuccSimplexBoundary d) (by omega) hF hbd

end Witnesses

end AbstractSimplicialComplex

end PaperLib
