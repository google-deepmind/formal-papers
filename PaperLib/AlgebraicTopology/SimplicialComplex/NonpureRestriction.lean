module

public import PaperLib.AlgebraicTopology.SimplicialComplex.NonpureShellabilityCone
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex

/-!
# Restriction Sets and Homology Facets of Non-Pure Shellable Complexes

Combinatorial restriction-set theory for non-pure shellable simplicial precomplexes and abstract
simplicial complexes in the sense of Björner and Wachs: homology facets, the restriction
criterion for non-pure shelling orders, Boolean interval partitions of augmented face posets,
uniqueness and characterization of the restriction map `restrictionSet`, and non-pure shellability
of order complexes of finite total preorders.

## Main declarations

- `PreAbstractSimplicialComplex.IsHomologyFacet`,
  `PreAbstractSimplicialComplex.isHomologyFacet_def`,
  `PreAbstractSimplicialComplex.isHomologyFacet_iff`,
  `PreAbstractSimplicialComplex.isHomologyFacet_iff_forall_mem`.
- `PreAbstractSimplicialComplex.IsNonpureShellingOrder.antichain`,
  `PreAbstractSimplicialComplex.IsNonpureShellingOrder.exists_lt_subset_iff`,
  `PreAbstractSimplicialComplex.IsNonpureShellingOrder.restrictionSet_nonempty`,
  `PreAbstractSimplicialComplex.IsNonpureShellingOrder.not_isHomologyFacet_zero`.
- `PreAbstractSimplicialComplex.IsNonpureShellingOrder.augMem_iff_unique_interval`,
  `PreAbstractSimplicialComplex.IsNonpureShellingOrder.mem_iff_unique_interval`,
  `PreAbstractSimplicialComplex.IsNonpureShellingOrder.restrictionSet_subset_imp_le`,
  `PreAbstractSimplicialComplex.restrictionSet_eq_of_intervalPartition`,
  `PreAbstractSimplicialComplex.isNonpureShellingOrder_iff_restrictionSet`.
- `AbstractSimplicialComplex.orderComplex_isNonpureShellable_of_total`.
-/

public section

/-! ### 1. Homology facets and basic restriction properties -/

namespace PreAbstractSimplicialComplex
section HomologyFacets

variable {ι : Type*}

/-- A facet `F j` in a facet ordering `F` is a homology facet (spanning facet) if its
restriction set equals the entire facet `F j`. -/
def IsHomologyFacet {m : ℕ} (F : Fin m → Finset ι) (j : Fin m) : Prop :=
  restrictionSet F j = F j

/-- Definitional characterization of `IsHomologyFacet F j`. -/
theorem isHomologyFacet_def {m : ℕ} (F : Fin m → Finset ι) (j : Fin m) :
    IsHomologyFacet F j ↔ restrictionSet F j = F j := by rfl

/-- Unfolding equivalence for `IsHomologyFacet F j`. -/
@[simp, grind =]
theorem isHomologyFacet_iff {m : ℕ} {F : Fin m → Finset ι} {j : Fin m} :
    IsHomologyFacet F j ↔ restrictionSet F j = F j := by rfl

/-- `F j` is a homology facet iff every codimension-one face `F j \ {x}` (`x ∈ F j`) is contained
in some earlier facet `F i` (`i < j`). -/
theorem isHomologyFacet_iff_forall_mem {m : ℕ} {F : Fin m → Finset ι} {j : Fin m} :
    IsHomologyFacet F j ↔ ∀ x ∈ F j, ∃ i < j, (F j : Set ι) \ {x} ⊆ (F i : Set ι) := by
  rw [isHomologyFacet_iff, Finset.Subset.antisymm_iff, and_iff_right (restrictionSet_subset F j),
    Finset.subset_iff]
  exact forall₂_congr fun x hx ↦
    ⟨fun h ↦ (mem_restrictionSet_iff.mp h).2, fun h ↦ mem_restrictionSet_iff.mpr ⟨hx, h⟩⟩

/-- Facets in a non-pure shelling order form an antichain under inclusion. -/
theorem IsNonpureShellingOrder.antichain {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) {i j : Fin m} (hij : F i ⊆ F j) : i = j :=
  ((isNonpureShellingOrder_def F).mp hF).2.1 i j hij

/-- Restriction criterion: for a non-pure shelling order `F`, `j : Fin m`, and `σ ⊆ F j`, `σ` is
contained in an earlier facet `F i` (`i < j`) iff `¬ restrictionSet F j ⊆ σ`. -/
theorem IsNonpureShellingOrder.exists_lt_subset_iff {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) {j : Fin m} {σ : Finset ι} (hσ : σ ⊆ F j) :
    (∃ i < j, σ ⊆ F i) ↔ ¬ restrictionSet F j ⊆ σ := by
  classical
  constructor
  · rintro ⟨i, hij, hσi⟩ hsub
    obtain ⟨k, x, hkj, hxj, hinter, hker⟩ :=
      (isNonpureShellingOrder_iff_finset.mp hF).2.2 i j hij
    have hxR : x ∈ restrictionSet F j := mem_restrictionSet_iff_erase_subset.mpr
      ⟨hxj, k, hkj, hker ▸ Finset.inter_subset_left⟩
    exact Finset.notMem_erase x (F j) (hker ▸ hinter (Finset.subset_inter hσi hσ (hsub hxR)))
  · intro hnot
    obtain ⟨x, hxR, hxσ⟩ := Finset.not_subset.mp hnot
    obtain ⟨_, i, hij, hier⟩ := mem_restrictionSet_iff_erase_subset.mp hxR
    exact ⟨i, hij, (Finset.subset_erase.mpr ⟨hσ, hxσ⟩).trans hier⟩

/-- In a non-pure shelling order `F`, every positive-index facet `F j` (`0 < j.1`) has a nonempty
restriction set. -/
theorem IsNonpureShellingOrder.restrictionSet_nonempty {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) {j : Fin m} (hj : 0 < j.1) : (restrictionSet F j).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
    (hF.exists_lt_subset_iff (Finset.empty_subset (F j))).mp
      ⟨⟨0, hj.trans j.2⟩, hj, Finset.empty_subset _⟩ (hemp ▸ Finset.Subset.rfl)

/-- The initial facet `F ⟨0, hm⟩` in a non-pure shelling order is never a homology facet. -/
theorem IsNonpureShellingOrder.not_isHomologyFacet_zero {m : ℕ} {F : Fin m → Finset ι}
    (hm : 0 < m) (hF : IsNonpureShellingOrder F) : ¬ IsHomologyFacet F ⟨0, hm⟩ := by
  rw [isHomologyFacet_iff, restrictionSet_zero]
  exact (hF.nonempty ⟨0, hm⟩).ne_empty.symm

end HomologyFacets

/-! ### 2. Boolean interval partition and Björner–Wachs restriction characterization -/

section IntervalPartition

variable {ι : Type*}

/-- Augmented Boolean interval partition: for a non-pure shelling order `F`, a finite set `σ` is
either empty (when `0 < m`) or a face of `ofFacets F` iff `σ` belongs to a unique Boolean
interval `[restrictionSet F j, F j]`. -/
theorem IsNonpureShellingOrder.augMem_iff_unique_interval {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) (σ : Finset ι) :
    ((0 < m ∧ σ = ∅) ∨ σ ∈ ofFacets F) ↔ ∃! j : Fin m, restrictionSet F j ⊆ σ ∧ σ ⊆ F j := by
  classical
  constructor
  · intro hσ
    let S : Finset (Fin m) := Finset.univ.filter fun j ↦ σ ⊆ F j
    have hSne : S.Nonempty := by
      rcases hσ with ⟨hm, rfl⟩ | hσF
      · exact ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.empty_subset _⟩⟩
      · obtain ⟨_, j, hj⟩ := mem_ofFacets_iff.mp hσF
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    let j₀ : Fin m := S.min' hSne
    have hj₀S : σ ⊆ F j₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hno_lt : ¬ ∃ i < j₀, σ ⊆ F i := fun ⟨i, hij₀, hσi⟩ ↦
      hij₀.not_ge (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi⟩))
    refine ⟨j₀, ⟨not_not.mp ((hF.exists_lt_subset_iff hj₀S).not.mp hno_lt), hj₀S⟩,
      fun j ⟨hRj, hσj⟩ ↦ ?_⟩
    have hj₀_le : j₀ ≤ j := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσj⟩)
    by_contra hjne
    exact (hF.exists_lt_subset_iff hσj).mp ⟨j₀, lt_of_le_of_ne hj₀_le (Ne.symm hjne), hj₀S⟩ hRj
  · rintro ⟨j, ⟨_, hσj⟩, _⟩
    rcases σ.eq_empty_or_nonempty with rfl | hσne
    · exact Or.inl ⟨Nat.zero_lt_of_lt j.2, rfl⟩
    · exact Or.inr (mem_ofFacets_iff.mpr ⟨hσne, j, hσj⟩)

/-- Boolean interval partition for faces: for a non-pure shelling order `F` and any nonempty finite
set `σ`, `σ ∈ ofFacets F` iff `σ` belongs to a unique interval `[restrictionSet F j, F j]`. -/
theorem IsNonpureShellingOrder.mem_iff_unique_interval {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) {σ : Finset ι} (hσ : σ.Nonempty) :
    σ ∈ ofFacets F ↔ ∃! j : Fin m, restrictionSet F j ⊆ σ ∧ σ ⊆ F j := by
  rw [← hF.augMem_iff_unique_interval σ]
  exact ⟨Or.inr, fun h ↦ h.resolve_left fun ⟨_, hemp⟩ ↦ hσ.ne_empty hemp⟩

/-- In a non-pure shelling order `F`, `restrictionSet F i ⊆ F j` implies `i ≤ j`. -/
theorem IsNonpureShellingOrder.restrictionSet_subset_imp_le {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) {i j : Fin m} (hsub : restrictionSet F i ⊆ F j) : i ≤ j := by
  by_contra hnot
  exact (hF.exists_lt_subset_iff (restrictionSet_subset F i)).mp
    ⟨j, lt_of_not_ge hnot, hsub⟩ Finset.Subset.rfl

private theorem subset_intervalMap_iff_forall_lt {m : ℕ} {F : Fin m → Finset ι}
    {R : Fin m → Finset ι}
    (hpart : ∀ σ : Finset ι, ((0 < m ∧ σ = ∅) ∨ σ ∈ ofFacets F) ↔
      ∃! j : Fin m, R j ⊆ σ ∧ σ ⊆ F j)
    (hle : ∀ i j : Fin m, R i ⊆ F j → i ≤ j)
    {j : Fin m} {σ : Finset ι} (hσ : σ ⊆ F j) :
    R j ⊆ σ ↔ ∀ i < j, ¬ σ ⊆ F i := by
  constructor
  · intro hRj i hij hσi
    exact hij.not_ge (hle j i (hRj.trans hσi))
  · intro hno
    have haug : (0 < m ∧ σ = ∅) ∨ σ ∈ ofFacets F := by
      rcases σ.eq_empty_or_nonempty with rfl | hσne
      · exact Or.inl ⟨Nat.zero_lt_of_lt j.2, rfl⟩
      · exact Or.inr (mem_ofFacets_iff.mpr ⟨hσne, j, hσ⟩)
    obtain ⟨k, ⟨hRk, hσk⟩, _⟩ := (hpart σ).mp haug
    have hkj : k ≤ j := hle k j (hRk.trans hσ)
    have hjk : j ≤ k := by
      by_contra hnot
      exact hno k (lt_of_not_ge hnot) hσk
    obtain rfl : k = j := le_antisymm hkj hjk
    exact hRk

/-- Uniqueness of the restriction map: any map `R : Fin m → Finset ι` inducing a Boolean interval
partition of `(0 < m ∧ σ = ∅) ∨ σ ∈ ofFacets F` with `R i ⊆ F j → i ≤ j` equals
`restrictionSet F`. -/
theorem restrictionSet_eq_of_intervalPartition {m : ℕ} {F : Fin m → Finset ι}
    {R : Fin m → Finset ι} (hRsub : ∀ j : Fin m, R j ⊆ F j)
    (hpart : ∀ σ : Finset ι, ((0 < m ∧ σ = ∅) ∨ σ ∈ ofFacets F) ↔
      ∃! j : Fin m, R j ⊆ σ ∧ σ ⊆ F j)
    (hle : ∀ i j : Fin m, R i ⊆ F j → i ≤ j) :
    R = restrictionSet F := by
  classical
  funext j
  ext x
  rw [mem_restrictionSet_iff_erase_subset]
  constructor
  · intro hxR
    refine ⟨hRsub j hxR, ?_⟩
    have hnot : ¬ R j ⊆ (F j).erase x := fun hsub ↦ Finset.notMem_erase x (F j) (hsub hxR)
    rw [subset_intervalMap_iff_forall_lt hpart hle (Finset.erase_subset x (F j))] at hnot
    push Not at hnot
    exact hnot
  · rintro ⟨hxj, i, hij, hier⟩
    by_contra hxR
    have hRer : R j ⊆ (F j).erase x := Finset.subset_erase.mpr ⟨hRsub j, hxR⟩
    exact hij.not_ge (hle j i (hRer.trans hier))

/-- Björner–Wachs restriction characterization of non-pure shellings: for a family
`F : Fin m → Finset ι` of nonempty incomparable facets, `IsNonpureShellingOrder F` holds iff there
exists a map `R : Fin m → Finset ι` satisfying `R j ⊆ F j`, partitioning the augmented face poset
into Boolean intervals `[R j, F j]`, and satisfying `R i ⊆ F j → i ≤ j` (in which case
`R = restrictionSet F`). -/
theorem isNonpureShellingOrder_iff_restrictionSet {m : ℕ} {F : Fin m → Finset ι}
    (hne : ∀ j : Fin m, (F j).Nonempty) (hanti : ∀ i j : Fin m, F i ⊆ F j → i = j) :
    IsNonpureShellingOrder F ↔
      ∃ R : Fin m → Finset ι,
        (∀ j : Fin m, R j ⊆ F j) ∧
        (∀ σ : Finset ι, ((0 < m ∧ σ = ∅) ∨ σ ∈ ofFacets F) ↔
          ∃! j : Fin m, R j ⊆ σ ∧ σ ⊆ F j) ∧
        (∀ i j : Fin m, R i ⊆ F j → i ≤ j) ∧
        R = restrictionSet F := by
  classical
  constructor
  · intro hF
    exact ⟨restrictionSet F, restrictionSet_subset F, hF.augMem_iff_unique_interval,
      fun _ _ h ↦ hF.restrictionSet_subset_imp_le h, rfl⟩
  · rintro ⟨R, hRsub, hpart, hle, rfl⟩
    refine isNonpureShellingOrder_iff_finset.mpr ⟨hne, hanti, fun i j hij ↦ ?_⟩
    have hnot : ¬ restrictionSet F j ⊆ F i ∩ F j := by
      rw [subset_intervalMap_iff_forall_lt hpart hle Finset.inter_subset_right]
      push Not
      exact ⟨i, hij, Finset.inter_subset_left⟩
    obtain ⟨x, hxR, hxij⟩ := Finset.not_subset.mp hnot
    obtain ⟨hxj, k, hkj, hker⟩ := mem_restrictionSet_iff_erase_subset.mp hxR
    have hxnotk : x ∉ F k ∩ F j := fun hxk ↦ by
      have hFj_sub : F j ⊆ F k := by
        rw [← Finset.insert_erase hxj]
        exact Finset.insert_subset (Finset.mem_inter.mp hxk).1 hker
      exact hkj.ne (hanti j k hFj_sub).symm
    have hinter_eq : F k ∩ F j = (F j).erase x := Finset.Subset.antisymm
      (Finset.subset_erase.mpr ⟨Finset.inter_subset_right, hxnotk⟩)
      (Finset.subset_inter hker (Finset.erase_subset x (F j)))
    refine ⟨k, x, hkj, hxj, ?_, hinter_eq⟩
    rw [hinter_eq]
    exact Finset.subset_erase.mpr ⟨Finset.inter_subset_right, hxij⟩

end IntervalPartition
end PreAbstractSimplicialComplex

/-! ### 3. Order complexes of finite total preorders -/

namespace AbstractSimplicialComplex

/-- The order complex of any finite nonempty total preorder is non-pure shellable. -/
theorem orderComplex_isNonpureShellable_of_total (P : Type*) [Preorder P] [Finite P]
    [Nonempty P] [Std.Total ((· ≤ ·) : P → P → Prop)] :
    (TauCeti.AbstractSimplicialComplex.orderComplex P).IsNonpureShellable := by
  let _ : Fintype P := Fintype.ofFinite P
  rw [isNonpureShellable_iff]
  refine ⟨1, fun _ ↦ (Finset.univ : Finset P),
    PreAbstractSimplicialComplex.isNonpureShellingOrder_def _ |>.mpr
      ⟨fun _ ↦ Finset.univ_nonempty,
       fun i j _ ↦ Fin.ext (by have := i.2; have := j.2; omega),
       fun i j hij ↦ absurd hij (by have := i.2; have := j.2; omega)⟩,
    SetLike.ext fun σ ↦ ?_⟩
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.orderComplex_eq_top,
    TauCeti.AbstractSimplicialComplex.mem_top_iff, PreAbstractSimplicialComplex.mem_ofFacets_iff]
  exact ⟨fun h ↦ ⟨h, 0, Finset.subset_univ σ⟩, fun ⟨h, _⟩ ↦ h⟩

end AbstractSimplicialComplex
