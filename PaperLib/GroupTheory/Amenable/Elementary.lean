module

public import PaperLib.GroupTheory.ArithmeticLattice.Arithmetic
public import PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth

import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.DirectedUnion
import TauCeti.GroupTheory.Amenable.Extension
import TauCeti.GroupTheory.Amenable.FreeGroup
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.GroupTheory.Solvable.Composition.Length
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.GroupTheory.Solvable.DerivedLength
import TauCeti.GroupTheory.Solvable.Radical

/-!
# Solvable and Finite-Index Permanence, Elementary Amenable Groups, and Chou's Theorem

Nilpotent, finite-index, and abstract commensurability permanence for counting-measure Følner sets
(`TauCeti.HasFoelnerSets`) and topological-group amenability (`TauCeti.Amenable`), virtual
solvability (`Group.IsVirtuallySolvable`), Day's class $\mathcal{EG}$ of elementary amenable groups
(`Group.IsElementaryAmenable`), Chou's restricted hierarchy $\mathcal{EG}_0$
(`Group.IsChouElementaryAmenable`), Chou's reduction theorem $\mathcal{EG} = \mathcal{EG}_0$,
permanence of $\mathcal{EG}$ under direct products, exact sequences, finite-index subgroups and
overgroups, abstract commensurability, and local finite generation, membership of virtually
solvable, virtually polycyclic, and dihedral groups, and `[Nontrivial]` separation witnesses on
`Multiplicative ℤ`, `DihedralGroup 0`, and `FreeGroup α`.

Solvable group amenability (`TauCeti.Amenable.of_isSolvable`,
`TauCeti.HasFoelnerSets.of_isSolvable`) and dihedral group amenability
(`DihedralGroup.instIsSolvable`, `DihedralGroup.hasFoelnerSets`, `DihedralGroup.amenable`) are
reused from `PaperLib.GroupTheory.ArithmeticLattice.Arithmetic`, while polycyclicity, virtual
polycyclicity, virtual commutativity, and abstract commensurability (`Group.IsPolycyclic`,
`Group.IsVirtuallyPolycyclic`, `Group.IsVirtuallyCommutative`, `Group.IsAbstractlyCommensurable`)
are reused from `PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth`.

## Main declarations

* `Group.IsVirtuallySolvable`, `Group.isVirtuallySolvable_iff`,
  `Group.instIsVirtuallySolvableOfIsSolvable`, `Group.instIsVirtuallySolvableOfFinite`,
  `Group.instIsVirtuallySolvableOfIsVirtuallyPolycyclic`,
  `Group.IsVirtuallySolvable.of_isVirtuallyNilpotent`, `Group.isVirtuallySolvable_congr`,
  `Group.IsVirtuallySolvable.subgroup`, `Group.IsVirtuallySolvable.of_surjective`,
  `Group.instIsVirtuallySolvableQuotient`, `Group.isVirtuallySolvable_iff_of_finiteIndex`,
  `Group.IsAbstractlyCommensurable.isVirtuallySolvable_iff`,
  `Group.not_isVirtuallySolvable_freeGroup_two`.
* `TauCeti.HasFoelnerSets.of_isNilpotent`, `TauCeti.Amenable.of_isNilpotent`,
  `TauCeti.amenable_iff_of_finiteIndex`, `TauCeti.hasFoelnerSets_iff_of_finiteIndex`,
  `Group.IsAbstractlyCommensurable.hasFoelnerSets_iff`,
  `Group.IsAbstractlyCommensurable.amenable_iff`,
  `TauCeti.HasFoelnerSets.of_isVirtuallySolvable`, `TauCeti.Amenable.of_isVirtuallySolvable`,
  `TauCeti.HasFoelnerSets.of_isVirtuallyNilpotent`, `TauCeti.Amenable.of_isVirtuallyNilpotent`,
  `TauCeti.HasFoelnerSets.of_isPolycyclic`, `TauCeti.Amenable.of_isPolycyclic`,
  `TauCeti.HasFoelnerSets.of_isVirtuallyPolycyclic`, `TauCeti.Amenable.of_isVirtuallyPolycyclic`.
* `Group.IsElementaryAmenable`, `Group.IsElementaryAmenable.of_commGroup`,
  `Group.IsElementaryAmenable.of_directed_iSup`, `Group.IsChouElementaryAmenable`,
  `Group.IsChouElementaryAmenable.of_commGroup`,
  `Group.IsChouElementaryAmenable.of_directed_iSup`.
* `Group.IsChouElementaryAmenable.isElementaryAmenable`,
  `Group.IsChouElementaryAmenable.subgroup`, `Group.IsChouElementaryAmenable.of_surjective`,
  `Group.IsElementaryAmenable.isChouElementaryAmenable`,
  `Group.isElementaryAmenable_iff_isChouElementaryAmenable`.
* `Group.isElementaryAmenable_congr`, `Group.IsElementaryAmenable.quotient`,
  `Group.IsElementaryAmenable.of_injective`, `Group.IsElementaryAmenable.of_ker_le_range`,
  `Group.isElementaryAmenable_iff_subgroup_quotient`, `Group.IsElementaryAmenable.prod`,
  `Group.isElementaryAmenable_prod_iff`, `Group.IsElementaryAmenable.pi`,
  `Group.isElementaryAmenable_pi_iff`, `Group.isElementaryAmenable_iff_of_finiteIndex`,
  `Group.IsAbstractlyCommensurable.isElementaryAmenable_iff`,
  `Group.IsElementaryAmenable.of_forall_fg`, `Group.IsElementaryAmenable.of_isSolvable`,
  `Group.IsElementaryAmenable.of_isNilpotent`, `Group.IsElementaryAmenable.of_isVirtuallySolvable`,
  `Group.IsElementaryAmenable.of_isVirtuallyNilpotent`,
  `Group.IsElementaryAmenable.of_isPolycyclic`,
  `Group.IsElementaryAmenable.of_isVirtuallyPolycyclic`,
  `DihedralGroup.isElementaryAmenable`.
* `Group.IsChouElementaryAmenable.hasFoelnerSets`, `Group.IsElementaryAmenable.hasFoelnerSets`,
  `Group.IsElementaryAmenable.amenable`, `Group.not_isElementaryAmenable_freeGroup`,
  `Group.isElementaryAmenable_multiplicative_int`,
  `Group.exists_nontrivial_isElementaryAmenable`,
  `Group.exists_nontrivial_not_isElementaryAmenable`.

## References

* Tullio Ceccherini-Silberstein, Michel Coornaert, Xuan Kien Phung, *On linear shifts of finite
  type and their endomorphisms*, arXiv:2011.14191 (2020) (source licensed under CC0 1.0).
-/

public section

universe u v

/-! ### Virtual Solvability -/

namespace Group

/-- A group `G` is virtually solvable if it admits a finite-index solvable subgroup. -/
class IsVirtuallySolvable (G : Type*) [Group G] : Prop where
  /-- Existence of a finite-index subgroup of `G` that is solvable. -/
  exists_finiteIndex_isSolvable : ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsSolvable H

/-- A group `G` is virtually solvable if and only if it admits a finite-index solvable
subgroup. -/
@[simp, grind =] theorem isVirtuallySolvable_iff {G : Type*} [Group G] :
    IsVirtuallySolvable G ↔ ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsSolvable H :=
  ⟨fun h ↦ h.exists_finiteIndex_isSolvable, fun h ↦ ⟨h⟩⟩

/-- Every solvable group is virtually solvable. -/
instance (priority := 100) instIsVirtuallySolvableOfIsSolvable {G : Type*} [Group G]
    [Group.IsSolvable G] : IsVirtuallySolvable G :=
  ⟨⟨⊤, inferInstance, inferInstance⟩⟩

/-- Every finite group is virtually solvable (via its trivial subgroup `⊥`). -/
instance (priority := 100) instIsVirtuallySolvableOfFinite {G : Type*} [Group G] [Finite G] :
    IsVirtuallySolvable G :=
  ⟨⟨⊥, inferInstance, inferInstance⟩⟩

/-- Every virtually polycyclic group is virtually solvable. -/
instance (priority := 100) instIsVirtuallySolvableOfIsVirtuallyPolycyclic {G : Type*} [Group G]
    [IsVirtuallyPolycyclic G] : IsVirtuallySolvable G := by
  obtain ⟨H, hFI, _⟩ := IsVirtuallyPolycyclic.exists_finiteIndex_isPolycyclic (G := G)
  exact ⟨⟨H, hFI, inferInstance⟩⟩

/-- Every virtually nilpotent group is virtually solvable. -/
theorem IsVirtuallySolvable.of_isVirtuallyNilpotent {G : Type*} [Group G]
    (h : IsVirtuallyNilpotent G) : IsVirtuallySolvable G := by
  obtain ⟨N, _, hFI⟩ := h
  exact ⟨⟨N, hFI, inferInstance⟩⟩

/-- Virtual solvability is invariant under group isomorphism. -/
theorem isVirtuallySolvable_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsVirtuallySolvable G ↔ IsVirtuallySolvable H := by
  refine ⟨fun ⟨K, hFI, hSolv⟩ ↦ ?_, fun ⟨L, hFI, hSolv⟩ ↦ ?_⟩
  · have : K.FiniteIndex := hFI
    exact ⟨⟨K.map e.toMonoidHom, Subgroup.FiniteIndex.map_of_surjective K e.surjective,
      (K.equivMapOfInjective e.toMonoidHom e.injective).isSolvable_congr.mp hSolv⟩⟩
  · have : L.FiniteIndex := hFI
    exact ⟨⟨L.map e.symm.toMonoidHom, Subgroup.FiniteIndex.map_of_surjective L e.symm.surjective,
      (L.equivMapOfInjective e.symm.toMonoidHom e.symm.injective).isSolvable_congr.mp hSolv⟩⟩

namespace IsVirtuallySolvable

/-- Every subgroup of a virtually solvable group is virtually solvable. -/
instance subgroup {G : Type*} [Group G] [IsVirtuallySolvable G]
    (H : Subgroup G) : IsVirtuallySolvable H := by
  obtain ⟨K, _, _⟩ := IsVirtuallySolvable.exists_finiteIndex_isSolvable (G := G)
  exact ⟨⟨K.subgroupOf H, inferInstance,
    (Subgroup.subgroupOfSymmMulEquiv K H).isSolvable_congr.mpr inferInstance⟩⟩

end IsVirtuallySolvable

/-- Every surjective homomorphic image of a virtually solvable group is virtually solvable. -/
theorem IsVirtuallySolvable.of_surjective {G Q : Type*} [Group G] [Group Q] [IsVirtuallySolvable G]
    (f : G →* Q) (hf : Function.Surjective f) : IsVirtuallySolvable Q := by
  obtain ⟨K, _, _⟩ := IsVirtuallySolvable.exists_finiteIndex_isSolvable (G := G)
  exact ⟨⟨K.map f, Subgroup.FiniteIndex.map_of_surjective K hf,
    Group.isSolvable_of_surjective (f := f.subgroupMap K) (f.subgroupMap_surjective K)⟩⟩

/-- Every quotient of a virtually solvable group by a normal subgroup is virtually solvable. -/
instance instIsVirtuallySolvableQuotient {G : Type*} [Group G] [IsVirtuallySolvable G]
    (N : Subgroup G) [N.Normal] : IsVirtuallySolvable (G ⧸ N) :=
  IsVirtuallySolvable.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- For a finite-index subgroup `H ≤ G`, `G` is virtually solvable if and only if `H` is virtually
solvable. -/
theorem isVirtuallySolvable_iff_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] : IsVirtuallySolvable G ↔ IsVirtuallySolvable H :=
  ⟨fun _ ↦ inferInstance, fun ⟨L, hL, hSolv⟩ ↦ ⟨⟨L.map H.subtype,
    ⟨by rw [Subgroup.index_map_subtype]; exact mul_ne_zero hL.index_ne_zero Subgroup.index_ne_zero⟩,
    (L.equivMapOfInjective H.subtype H.subtype_injective).isSolvable_congr.mp hSolv⟩⟩⟩

/-- Virtual solvability is an abstract commensurability invariant across arbitrary groups. -/
theorem IsAbstractlyCommensurable.isVirtuallySolvable_iff {G₁ : Type u} [Group G₁]
    {G₂ : Type v} [Group G₂] (h : IsAbstractlyCommensurable G₁ G₂) :
    IsVirtuallySolvable G₁ ↔ IsVirtuallySolvable G₂ := by
  obtain ⟨H₁, H₂, _, _, ⟨e⟩⟩ := isAbstractlyCommensurable_iff.mp h
  rw [isVirtuallySolvable_iff_of_finiteIndex H₁, isVirtuallySolvable_congr e,
    ← isVirtuallySolvable_iff_of_finiteIndex H₂]

end Group

/-! ### Solvable, Nilpotent, Finite-Index, and Commensurability Permanence of Amenability -/

namespace TauCeti

/-- Every nilpotent group admits Følner sets for counting measure. -/
theorem HasFoelnerSets.of_isNilpotent {G : Type*} [Group G] [Group.IsNilpotent G] :
    HasFoelnerSets G :=
  HasFoelnerSets.of_isSolvable

/-- Every nilpotent topological group (in particular every discrete nilpotent group) is
amenable. -/
theorem Amenable.of_isNilpotent {G : Type*} [Group G] [Group.IsNilpotent G]
    [TopologicalSpace G] [IsTopologicalGroup G] : Amenable G :=
  Amenable.of_isSolvable

/-- For any subgroup `H ≤ G` of finite index (not assumed normal) in a discrete group `G`, `G` is
amenable if and only if `H` is amenable. -/
theorem amenable_iff_of_finiteIndex {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (H : Subgroup G) [H.FiniteIndex] :
    Amenable G ↔ Amenable H :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ Amenable.of_finiteIndex H⟩

/-- For any subgroup `H ≤ G` of finite index (not assumed normal), `G` admits Følner sets if and
only if `H` admits Følner sets. -/
theorem hasFoelnerSets_iff_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] : HasFoelnerSets G ↔ HasFoelnerSets H := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := discreteTopology_bot G
  rw [← amenable_iff_hasFoelnerSets, ← amenable_iff_hasFoelnerSets,
    amenable_iff_of_finiteIndex H]

end TauCeti

namespace Group

/-- Existence of counting-measure Følner sets is invariant under abstract commensurability across
arbitrary universes. -/
theorem IsAbstractlyCommensurable.hasFoelnerSets_iff {G₁ : Type u} [Group G₁]
    {G₂ : Type v} [Group G₂] (h : IsAbstractlyCommensurable G₁ G₂) :
    TauCeti.HasFoelnerSets G₁ ↔ TauCeti.HasFoelnerSets G₂ := by
  obtain ⟨H₁, H₂, _, _, ⟨e⟩⟩ := isAbstractlyCommensurable_iff.mp h
  rw [TauCeti.hasFoelnerSets_iff_of_finiteIndex H₁, e.hasFoelnerSets_iff,
    ← TauCeti.hasFoelnerSets_iff_of_finiteIndex H₂]

/-- Amenability of discrete groups is invariant under abstract commensurability across arbitrary
universes. -/
theorem IsAbstractlyCommensurable.amenable_iff {G₁ : Type u} [Group G₁]
    [TopologicalSpace G₁] [DiscreteTopology G₁] {G₂ : Type v} [Group G₂]
    [TopologicalSpace G₂] [DiscreteTopology G₂] (h : IsAbstractlyCommensurable G₁ G₂) :
    TauCeti.Amenable G₁ ↔ TauCeti.Amenable G₂ := by
  rw [TauCeti.amenable_iff_hasFoelnerSets, TauCeti.amenable_iff_hasFoelnerSets,
    h.hasFoelnerSets_iff]

end Group

namespace TauCeti

/-- Every virtually solvable group admits Følner sets for counting measure. -/
theorem HasFoelnerSets.of_isVirtuallySolvable {G : Type*} [Group G]
    [Group.IsVirtuallySolvable G] : HasFoelnerSets G := by
  obtain ⟨H, _, _⟩ := Group.IsVirtuallySolvable.exists_finiteIndex_isSolvable (G := G)
  exact (hasFoelnerSets_iff_of_finiteIndex H).mpr HasFoelnerSets.of_isSolvable

/-- Every virtually solvable topological group is amenable under every topological group topology
on `G`. -/
theorem Amenable.of_isVirtuallySolvable {G : Type*} [Group G] [Group.IsVirtuallySolvable G]
    [TopologicalSpace G] [IsTopologicalGroup G] : Amenable G := by
  refine Amenable.of_discrete ?_
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := discreteTopology_bot G
  exact amenable_iff_hasFoelnerSets.mpr HasFoelnerSets.of_isVirtuallySolvable

/-- Every virtually nilpotent group admits Følner sets for counting measure. -/
theorem HasFoelnerSets.of_isVirtuallyNilpotent {G : Type*} [Group G]
    (h : Group.IsVirtuallyNilpotent G) : HasFoelnerSets G :=
  let _ := Group.IsVirtuallySolvable.of_isVirtuallyNilpotent h
  HasFoelnerSets.of_isVirtuallySolvable

/-- Every virtually nilpotent topological group is amenable under every topological group topology
on `G`. -/
theorem Amenable.of_isVirtuallyNilpotent {G : Type*} [Group G]
    (h : Group.IsVirtuallyNilpotent G) [TopologicalSpace G] [IsTopologicalGroup G] :
    Amenable G :=
  let _ := Group.IsVirtuallySolvable.of_isVirtuallyNilpotent h
  Amenable.of_isVirtuallySolvable

/-- Every polycyclic group admits Følner sets for counting measure. -/
theorem HasFoelnerSets.of_isPolycyclic {G : Type*} [Group G] [Group.IsPolycyclic G] :
    HasFoelnerSets G :=
  HasFoelnerSets.of_isSolvable

/-- Every polycyclic topological group is amenable under every topological group topology on `G`. -/
theorem Amenable.of_isPolycyclic {G : Type*} [Group G] [Group.IsPolycyclic G]
    [TopologicalSpace G] [IsTopologicalGroup G] : Amenable G :=
  Amenable.of_isSolvable

/-- Every virtually polycyclic group admits Følner sets for counting measure. -/
theorem HasFoelnerSets.of_isVirtuallyPolycyclic {G : Type*} [Group G]
    [Group.IsVirtuallyPolycyclic G] : HasFoelnerSets G :=
  HasFoelnerSets.of_isVirtuallySolvable

/-- Every virtually polycyclic topological group is amenable under every topological group topology
on `G`. -/
theorem Amenable.of_isVirtuallyPolycyclic {G : Type*} [Group G] [Group.IsVirtuallyPolycyclic G]
    [TopologicalSpace G] [IsTopologicalGroup G] : Amenable G :=
  Amenable.of_isVirtuallySolvable

end TauCeti

namespace Group

/-- The free group `FreeGroup (Fin 2)` on two generators is not virtually solvable. -/
theorem not_isVirtuallySolvable_freeGroup_two : ¬ IsVirtuallySolvable (FreeGroup (Fin 2)) := by
  intro _
  let : TopologicalSpace (FreeGroup (Fin 2)) := ⊥
  have : DiscreteTopology (FreeGroup (Fin 2)) := discreteTopology_bot _
  exact TauCeti.not_amenable_freeGroup
    (TauCeti.Amenable.of_isVirtuallySolvable (G := FreeGroup (Fin 2)))

/-! ### Day's Elementary Amenable Hierarchy and Chou's Restricted Class -/

/-- **Day's class $\mathcal{EG}$ of elementary amenable groups** within universe `u`: the smallest
isomorphism-closed class of groups in `Type u` containing all finite groups and all commutative
groups and closed under subgroups, surjective group homomorphisms, group extensions, and nonempty
directed unions of subgroups. -/
inductive IsElementaryAmenable : ∀ (G : Type u) [Group G], Prop
  /-- Every finite group belongs to $\mathcal{EG}$. -/
  | of_finite (G : Type u) [Group G] [Finite G] : IsElementaryAmenable G
  /-- Every commutative group belongs to $\mathcal{EG}$. -/
  | of_comm (G : Type u) [Group G] [IsMulCommutative G] : IsElementaryAmenable G
  /-- Closure of $\mathcal{EG}$ under group isomorphism within `Type u`. -/
  | of_mulEquiv {G H : Type u} [Group G] [Group H] (e : H ≃* G) :
      IsElementaryAmenable H → IsElementaryAmenable G
  /-- Closure of $\mathcal{EG}$ under taking subgroups. -/
  | subgroup {G : Type u} [Group G] (K : Subgroup G) :
      IsElementaryAmenable G → IsElementaryAmenable K
  /-- Closure of $\mathcal{EG}$ under surjective group homomorphisms within `Type u`. -/
  | of_surjective {G Q : Type u} [Group G] [Group Q] (f : G →* Q)
      (hf : Function.Surjective f) : IsElementaryAmenable G → IsElementaryAmenable Q
  /-- Closure of $\mathcal{EG}$ under group extensions by normal subgroups. -/
  | of_extension {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :
      IsElementaryAmenable N → IsElementaryAmenable (G ⧸ N) → IsElementaryAmenable G
  /-- Closure of $\mathcal{EG}$ under nonempty directed unions of subgroups exhausting `G`. -/
  | of_directedUnion {G : Type u} [Group G] {D : Set (Subgroup G)}
      (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (htop : sSup D = ⊤) :
      (∀ H ∈ D, IsElementaryAmenable H) → IsElementaryAmenable G

/-- Every `CommGroup` in `Type u` is elementary amenable. -/
theorem IsElementaryAmenable.of_commGroup {G : Type u} [CommGroup G] : IsElementaryAmenable G :=
  .of_comm G

/-- Indexed directed-union closure for `Group.IsElementaryAmenable`: if `H : ι → Subgroup G` is a
nonempty directed family of elementary amenable subgroups with `⨆ i, H i = ⊤`, then `G` is
elementary amenable. -/
theorem IsElementaryAmenable.of_directed_iSup {G : Type u} [Group G] {ι : Type*} [Nonempty ι]
    {H : ι → Subgroup G} (hdir : Directed (· ≤ ·) H) (htop : ⨆ i, H i = ⊤)
    (hH : ∀ i, IsElementaryAmenable (H i)) : IsElementaryAmenable G := by
  refine .of_directedUnion (Set.range_nonempty H) ?_ (by rwa [sSup_range]) ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact ⟨H k, ⟨k, rfl⟩, hik, hjk⟩
  · rintro _ ⟨i, rfl⟩
    exact hH i

/-- **Chou's restricted class $\mathcal{EG}_0$** within universe `u`: the smallest
isomorphism-closed class of groups in `Type u` containing all finite groups and all commutative
groups and closed only under group extensions and nonempty directed unions of subgroups. -/
inductive IsChouElementaryAmenable : ∀ (G : Type u) [Group G], Prop
  /-- Every finite group belongs to $\mathcal{EG}_0$. -/
  | of_finite (G : Type u) [Group G] [Finite G] : IsChouElementaryAmenable G
  /-- Every commutative group belongs to $\mathcal{EG}_0$. -/
  | of_comm (G : Type u) [Group G] [IsMulCommutative G] : IsChouElementaryAmenable G
  /-- Closure of $\mathcal{EG}_0$ under group isomorphism within `Type u`. -/
  | of_mulEquiv {G H : Type u} [Group G] [Group H] (e : H ≃* G) :
      IsChouElementaryAmenable H → IsChouElementaryAmenable G
  /-- Closure of $\mathcal{EG}_0$ under group extensions by normal subgroups. -/
  | of_extension {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :
      IsChouElementaryAmenable N → IsChouElementaryAmenable (G ⧸ N) →
      IsChouElementaryAmenable G
  /-- Closure of $\mathcal{EG}_0$ under nonempty directed unions of subgroups exhausting `G`. -/
  | of_directedUnion {G : Type u} [Group G] {D : Set (Subgroup G)}
      (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (htop : sSup D = ⊤) :
      (∀ H ∈ D, IsChouElementaryAmenable H) → IsChouElementaryAmenable G

/-- Every `CommGroup` in `Type u` belongs to Chou's restricted class $\mathcal{EG}_0$. -/
theorem IsChouElementaryAmenable.of_commGroup {G : Type u} [CommGroup G] :
    IsChouElementaryAmenable G :=
  .of_comm G

/-- Indexed directed-union closure for `Group.IsChouElementaryAmenable`. -/
theorem IsChouElementaryAmenable.of_directed_iSup {G : Type u} [Group G] {ι : Type*} [Nonempty ι]
    {H : ι → Subgroup G} (hdir : Directed (· ≤ ·) H) (htop : ⨆ i, H i = ⊤)
    (hH : ∀ i, IsChouElementaryAmenable (H i)) : IsChouElementaryAmenable G := by
  refine .of_directedUnion (Set.range_nonempty H) ?_ (by rwa [sSup_range]) ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact ⟨H k, ⟨k, rfl⟩, hik, hjk⟩
  · rintro _ ⟨i, rfl⟩
    exact hH i

/-! ### Chou's Reduction Theorem ($\mathcal{EG} = \mathcal{EG}_0$) -/

/-- Every group in Chou's restricted class $\mathcal{EG}_0$ belongs to Day's class
$\mathcal{EG}$. -/
theorem IsChouElementaryAmenable.isElementaryAmenable {G : Type u} [Group G]
    (hG : IsChouElementaryAmenable G) : IsElementaryAmenable G := by
  induction hG with
  | of_finite G => exact .of_finite G
  | of_comm G => exact .of_comm G
  | of_mulEquiv e _ ih => exact .of_mulEquiv e ih
  | of_extension N _ _ ihN ihQ => exact .of_extension N ihN ihQ
  | of_directedUnion hne hdir htop _ ih => exact .of_directedUnion hne hdir htop ih

private lemma isChouElementaryAmenable_subgroup_and_surjective {G : Type u} [Group G]
    (hG : IsChouElementaryAmenable G) :
    (∀ K : Subgroup G, IsChouElementaryAmenable K) ∧
      ∀ {Q : Type u} [Group Q] (f : G →* Q), Function.Surjective f →
        IsChouElementaryAmenable Q := by
  induction hG with
  | of_finite G =>
    refine ⟨fun K ↦ .of_finite K, fun {Q} _ f hf ↦ ?_⟩
    have : Finite Q := Finite.of_surjective f hf
    exact .of_finite Q
  | of_comm G =>
    refine ⟨fun K ↦ ?_, fun {Q} _ f hf ↦ ?_⟩
    · have : IsMulCommutative K := ⟨⟨fun a b ↦ Subtype.ext (mul_comm' a.val b.val)⟩⟩
      exact .of_comm K
    · have : IsMulCommutative Q := ⟨⟨fun x y ↦ by
        obtain ⟨a, rfl⟩ := hf x; obtain ⟨b, rfl⟩ := hf y
        rw [← map_mul, mul_comm' a b, map_mul]⟩⟩
      exact .of_comm Q
  | of_mulEquiv e _ ih =>
    refine ⟨fun K ↦ ?_, fun {Q} _ f hf ↦ ih.2 (f.comp e.toMonoidHom) (hf.comp e.surjective)⟩
    let L : Subgroup _ := K.comap e.toMonoidHom
    let eL : L ≃* K := (e.subgroupMap L).trans (MulEquiv.subgroupCongr
      (Subgroup.map_comap_eq_self_of_surjective e.surjective K))
    exact .of_mulEquiv eL (ih.1 L)
  | @of_extension G _ N _ _ _ ihN ihQ =>
    refine ⟨fun K ↦ ?_, fun {Q} _ f hf ↦ ?_⟩
    · let M : Subgroup K := N.subgroupOf K
      have hM : IsChouElementaryAmenable M :=
        .of_mulEquiv (Subgroup.subgroupOfSymmMulEquiv N K).symm (ihN.1 (K.subgroupOf N))
      let φ : K →* G ⧸ N := (QuotientGroup.mk' N).comp K.subtype
      have hker : φ.ker = M := by
        ext x; simp [φ, M, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      let eQ : (K ⧸ M) ≃* φ.range :=
        (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange φ)
      have hQ : IsChouElementaryAmenable (K ⧸ M) :=
        .of_mulEquiv eQ.symm (ihQ.1 φ.range)
      exact .of_extension M hM hQ
    · let M : Subgroup Q := N.map f
      have : M.Normal := Subgroup.Normal.map inferInstance f hf
      have hM : IsChouElementaryAmenable M :=
        ihN.2 (f.subgroupMap N) (f.subgroupMap_surjective N)
      let πM : Q →* Q ⧸ M := QuotientGroup.mk' M
      have hle : N ≤ (πM.comp f).ker := fun x hx ↦
        (QuotientGroup.eq_one_iff (f x)).mpr ⟨x, hx, rfl⟩
      let ψ : G ⧸ N →* Q ⧸ M := QuotientGroup.lift N (πM.comp f) hle
      have hψ : Function.Surjective ψ := fun q ↦ by
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M q
        obtain ⟨x, rfl⟩ := hf y
        exact ⟨QuotientGroup.mk' N x, rfl⟩
      exact .of_extension M hM (ihQ.2 ψ hψ)
  | @of_directedUnion G _ D hne hdir htop _ ih =>
    refine ⟨fun K ↦ ?_, fun {Q} _ f hf ↦ ?_⟩
    · let DK : Set (Subgroup K) := (fun H : Subgroup G ↦ H.subgroupOf K) '' D
      have hneK : DK.Nonempty := hne.image _
      have hdirK : DirectedOn (· ≤ ·) DK := by
        rintro _ ⟨H₁, hH₁, rfl⟩ _ ⟨H₂, hH₂, rfl⟩
        obtain ⟨H₃, hH₃, h13, h23⟩ := hdir H₁ hH₁ H₂ hH₂
        exact ⟨H₃.subgroupOf K, ⟨H₃, hH₃, rfl⟩,
          Subgroup.subgroupOf_mono K h13, Subgroup.subgroupOf_mono K h23⟩
      have htopK : sSup DK = ⊤ := eq_top_iff.mpr fun x _ ↦ by
        have hx : (x : G) ∈ sSup D := htop ▸ Subgroup.mem_top (x : G)
        obtain ⟨H, hHD, hxH⟩ := (Subgroup.mem_sSup_of_directedOn hne hdir).mp hx
        exact le_sSup (s := DK) ⟨H, hHD, rfl⟩ hxH
      refine .of_directedUnion hneK hdirK htopK ?_
      rintro _ ⟨H, hHD, rfl⟩
      exact .of_mulEquiv (Subgroup.subgroupOfSymmMulEquiv H K).symm ((ih H hHD).1 (K.subgroupOf H))
    · let DQ : Set (Subgroup Q) := Subgroup.map f '' D
      have hneQ : DQ.Nonempty := hne.image _
      have hdirQ : DirectedOn (· ≤ ·) DQ := by
        rintro _ ⟨H₁, hH₁, rfl⟩ _ ⟨H₂, hH₂, rfl⟩
        obtain ⟨H₃, hH₃, h13, h23⟩ := hdir H₁ hH₁ H₂ hH₂
        exact ⟨H₃.map f, ⟨H₃, hH₃, rfl⟩, Subgroup.map_mono h13, Subgroup.map_mono h23⟩
      have htopQ : sSup DQ = ⊤ := eq_top_iff.mpr fun y _ ↦ by
        obtain ⟨x, rfl⟩ := hf y
        have hx : x ∈ sSup D := htop ▸ Subgroup.mem_top x
        obtain ⟨H, hHD, hxH⟩ := (Subgroup.mem_sSup_of_directedOn hne hdir).mp hx
        exact le_sSup (s := DQ) ⟨H, hHD, rfl⟩ ⟨x, hxH, rfl⟩
      refine .of_directedUnion hneQ hdirQ htopQ ?_
      rintro _ ⟨H, hHD, rfl⟩
      exact (ih H hHD).2 (f.subgroupMap H) (f.subgroupMap_surjective H)

/-- **Chou's subgroup permanence**: Chou's restricted class $\mathcal{EG}_0$ is automatically
closed under subgroups. -/
theorem IsChouElementaryAmenable.subgroup {G : Type u} [Group G] (K : Subgroup G)
    (hG : IsChouElementaryAmenable G) : IsChouElementaryAmenable K :=
  (isChouElementaryAmenable_subgroup_and_surjective hG).1 K

/-- **Chou's quotient permanence**: Chou's restricted class $\mathcal{EG}_0$ is automatically
closed under surjective group homomorphisms within `Type u`. -/
theorem IsChouElementaryAmenable.of_surjective {G Q : Type u} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) (hG : IsChouElementaryAmenable G) :
    IsChouElementaryAmenable Q :=
  (isChouElementaryAmenable_subgroup_and_surjective hG).2 f hf

/-- Every group in Day's class $\mathcal{EG}$ belongs to Chou's restricted class
$\mathcal{EG}_0$. -/
theorem IsElementaryAmenable.isChouElementaryAmenable {G : Type u} [Group G]
    (hG : IsElementaryAmenable G) : IsChouElementaryAmenable G := by
  induction hG with
  | of_finite G => exact .of_finite G
  | of_comm G => exact .of_comm G
  | of_mulEquiv e _ ih => exact .of_mulEquiv e ih
  | subgroup K _ ih => exact ih.subgroup K
  | of_surjective f hf _ ih => exact ih.of_surjective f hf
  | of_extension N _ _ ihN ihQ => exact .of_extension N ihN ihQ
  | of_directedUnion hne hdir htop _ ih => exact .of_directedUnion hne hdir htop ih

/-- **Chou's Reduction Theorem**: Day's elementary amenable class $\mathcal{EG}$ coincides with
Chou's restricted class $\mathcal{EG}_0$ (without explicit subgroup or quotient constructors). -/
@[grind =] theorem isElementaryAmenable_iff_isChouElementaryAmenable {G : Type u} [Group G] :
    IsElementaryAmenable G ↔ IsChouElementaryAmenable G :=
  ⟨IsElementaryAmenable.isChouElementaryAmenable, IsChouElementaryAmenable.isElementaryAmenable⟩

/-! ### Permanence Properties and Concrete Classes in $\mathcal{EG}$ -/

/-- Elementary amenability is invariant under group isomorphism within `Type u`. -/
theorem isElementaryAmenable_congr {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    IsElementaryAmenable G ↔ IsElementaryAmenable H :=
  ⟨.of_mulEquiv e, .of_mulEquiv e.symm⟩

/-- Quotients of elementary amenable groups by normal subgroups are elementary amenable. -/
theorem IsElementaryAmenable.quotient {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (hG : IsElementaryAmenable G) : IsElementaryAmenable (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Any group in `Type u` embedding injectively into an elementary amenable group in `Type u` is
elementary amenable. -/
theorem IsElementaryAmenable.of_injective {G H : Type u} [Group G] [Group H] (f : H →* G)
    (hf : Function.Injective f) (hG : IsElementaryAmenable G) : IsElementaryAmenable H :=
  .of_mulEquiv (MonoidHom.ofInjective hf).symm (hG.subgroup f.range)

/-- Exact-sequence extension closure for `Group.IsElementaryAmenable`: if `ψ : K →* G` and
`φ : G →* Q` satisfy `φ.ker ≤ ψ.range` with `K` and `Q` elementary amenable in `Type u`, then `G`
is elementary amenable. -/
theorem IsElementaryAmenable.of_ker_le_range {G K Q : Type u} [Group G] [Group K] [Group Q]
    (ψ : K →* G) (φ : G →* Q) (h : φ.ker ≤ ψ.range)
    (hK : IsElementaryAmenable K) (hQ : IsElementaryAmenable Q) : IsElementaryAmenable G := by
  have hker : IsElementaryAmenable φ.ker :=
    (hK.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective).of_injective
      (Subgroup.inclusion h) (Subgroup.inclusion_injective h)
  have hquot : IsElementaryAmenable (G ⧸ φ.ker) :=
    .of_mulEquiv (QuotientGroup.quotientKerEquivRange φ).symm (hQ.subgroup φ.range)
  exact .of_extension φ.ker hker hquot

/-- For a normal subgroup `N ◁ G`, `G` is elementary amenable iff both `N` and `G ⧸ N` are
elementary amenable. -/
theorem isElementaryAmenable_iff_subgroup_quotient {G : Type u} [Group G] (N : Subgroup G)
    [N.Normal] :
    IsElementaryAmenable G ↔ IsElementaryAmenable N ∧ IsElementaryAmenable (G ⧸ N) :=
  ⟨fun hG ↦ ⟨hG.subgroup N, hG.quotient N⟩, fun ⟨hN, hQ⟩ ↦ .of_extension N hN hQ⟩

/-- Binary direct products of elementary amenable groups in `Type u` are elementary amenable. -/
theorem IsElementaryAmenable.prod {G H : Type u} [Group G] [Group H]
    (hG : IsElementaryAmenable G) (hH : IsElementaryAmenable H) :
    IsElementaryAmenable (G × H) :=
  .of_ker_le_range (MonoidHom.inl G H) (MonoidHom.snd G H)
    (fun ⟨x, y⟩ hy ↦ ⟨x, Prod.ext rfl (by simpa using hy.symm)⟩) hG hH

/-- A binary direct product `G × H` in `Type u` is elementary amenable iff both `G` and `H` are
elementary amenable. -/
@[simp, grind =] theorem isElementaryAmenable_prod_iff {G H : Type u} [Group G] [Group H] :
    IsElementaryAmenable (G × H) ↔ IsElementaryAmenable G ∧ IsElementaryAmenable H :=
  ⟨fun h ↦ ⟨h.of_surjective (MonoidHom.fst G H) Prod.fst_surjective,
      h.of_surjective (MonoidHom.snd G H) Prod.snd_surjective⟩,
    fun ⟨hG, hH⟩ ↦ hG.prod hH⟩

/-- Finite indexed direct products of elementary amenable groups in `Type u` (indexed by
`ι : Type u`) are elementary amenable. -/
theorem IsElementaryAmenable.pi {ι : Type u} [Finite ι] {G : ι → Type u} [∀ i, Group (G i)]
    (hG : ∀ i, IsElementaryAmenable (G i)) : IsElementaryAmenable (∀ i, G i) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    let e₀ := Equiv.piCongrLeft' G e.symm
    let φ : (∀ b, G b) →* ∀ a, G (e a) :=
      { toFun := e₀, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    exact (isElementaryAmenable_congr (MulEquiv.ofBijective φ e₀.bijective)).mpr
      (@ih (fun a ↦ G (e a)) _ fun a ↦ hG (e a))
  | h_empty => exact .of_finite _
  | h_option ih =>
    let eOpt : (∀ x : Option _, G x) ≃* G none × (∀ x, G (some x)) :=
      { toFun := fun f ↦ (f none, fun x ↦ f (some x))
        invFun := fun p x ↦ Option.casesOn x p.1 p.2
        left_inv := fun f ↦ funext fun x ↦ by cases x <;> rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact (isElementaryAmenable_congr eOpt).mpr
      ((hG none).prod (@ih (fun x ↦ G (some x)) _ fun x ↦ hG (some x)))

/-- For a finite index type `ι : Type u`, the direct product `∀ i, G i` is elementary amenable iff
every factor `G i` is elementary amenable. -/
theorem isElementaryAmenable_pi_iff {ι : Type u} [Finite ι] {G : ι → Type u} [∀ i, Group (G i)] :
    IsElementaryAmenable (∀ i, G i) ↔ ∀ i, IsElementaryAmenable (G i) :=
  ⟨fun h i ↦ h.of_surjective (Pi.evalMonoidHom G i) (Function.surjective_eval i), .pi⟩

/-- Finite-index subgroup and overgroup permanence for $\mathcal{EG}$: for any subgroup `H ≤ G` of
finite index (not assumed normal), `G` is elementary amenable iff `H` is elementary amenable. -/
theorem isElementaryAmenable_iff_of_finiteIndex {G : Type u} [Group G] (H : Subgroup G)
    [H.FiniteIndex] : IsElementaryAmenable G ↔ IsElementaryAmenable H := by
  refine ⟨.subgroup H, fun hH ↦ ?_⟩
  let N : Subgroup G := H.normalCore
  have hNH : N ≤ H := H.normalCore_le
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  exact .of_extension N
    (hH.of_injective (Subgroup.inclusion hNH) (Subgroup.inclusion_injective hNH))
    (.of_finite (G ⧸ N))

/-- Same-universe abstract commensurability invariance for `Group.IsElementaryAmenable`. -/
theorem IsAbstractlyCommensurable.isElementaryAmenable_iff {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    (h : IsAbstractlyCommensurable G₁ G₂) :
    IsElementaryAmenable G₁ ↔ IsElementaryAmenable G₂ := by
  obtain ⟨H₁, H₂, _, _, ⟨e⟩⟩ := isAbstractlyCommensurable_iff.mp h
  rw [isElementaryAmenable_iff_of_finiteIndex H₁, isElementaryAmenable_congr e,
    ← isElementaryAmenable_iff_of_finiteIndex H₂]

/-- Locally elementary amenable groups are elementary amenable: if every finitely generated
subgroup of `G` belongs to $\mathcal{EG}$, then `G` belongs to $\mathcal{EG}$. -/
theorem IsElementaryAmenable.of_forall_fg {G : Type u} [Group G]
    (h : ∀ K : Subgroup G, K.FG → IsElementaryAmenable K) : IsElementaryAmenable G := by
  let D : Set (Subgroup G) := {K : Subgroup G | K.FG}
  have hne : D.Nonempty := ⟨⊥, Subgroup.FG.bot⟩
  have hdir : DirectedOn (· ≤ ·) D := fun H₁ h₁ H₂ h₂ ↦
    ⟨H₁ ⊔ H₂, Subgroup.FG.sup h₁ h₂, le_sup_left, le_sup_right⟩
  have htop : sSup D = ⊤ := eq_top_iff.mpr fun g _ ↦ by
    have hfg : (Subgroup.closure ({g} : Set G)).FG :=
      (Subgroup.fg_iff _).mpr ⟨{g}, rfl, Set.finite_singleton g⟩
    exact le_sSup (s := D) hfg (Subgroup.subset_closure (Set.mem_singleton g))
  exact .of_directedUnion hne hdir htop fun K hK ↦ h K hK

private lemma isElementaryAmenable_of_derivedSeries_eq_bot :
    ∀ (n : ℕ) {G : Type u} [Group G], Subgroup.derivedSeries G n = ⊥ → IsElementaryAmenable G
  | 0, G, _, hn =>
    let _ : Subsingleton G := ⟨fun x y ↦ (Subgroup.mem_bot.mp (hn ▸ Subgroup.mem_top x)).trans
      (Subgroup.mem_bot.mp (hn ▸ Subgroup.mem_top y)).symm⟩
    .of_finite G
  | n + 1, G, _, hn => by
    let N := Subgroup.derivedSeries G n
    have : N.Normal := Subgroup.derivedSeries_normal G n
    have : IsMulCommutative N := ⟨⟨fun x y ↦ Subtype.ext (by
      have hmem : (x : G) * y * (x : G)⁻¹ * (y : G)⁻¹ ∈ Subgroup.derivedSeries G (n + 1) :=
        Subgroup.commutator_mem_commutator x.property y.property
      exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp (hn ▸ hmem)))⟩⟩
    have hQ : Subgroup.derivedSeries (G ⧸ N) n = ⊥ := by
      rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective N) n, eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩
      exact (QuotientGroup.eq_one_iff x).mpr hx
    exact .of_extension N (.of_comm N) (isElementaryAmenable_of_derivedSeries_eq_bot n hQ)

/-- Every solvable group belongs to Day's class $\mathcal{EG}$ of elementary amenable groups. -/
theorem IsElementaryAmenable.of_isSolvable {G : Type u} [Group G] [Group.IsSolvable G] :
    IsElementaryAmenable G := by
  obtain ⟨n, hn⟩ := ‹Group.IsSolvable G›
  exact isElementaryAmenable_of_derivedSeries_eq_bot n hn

/-- Every nilpotent group belongs to Day's class $\mathcal{EG}$ of elementary amenable groups. -/
theorem IsElementaryAmenable.of_isNilpotent {G : Type u} [Group G] [Group.IsNilpotent G] :
    IsElementaryAmenable G :=
  .of_isSolvable

/-- Every virtually solvable group belongs to Day's class $\mathcal{EG}$ of elementary amenable
groups. -/
theorem IsElementaryAmenable.of_isVirtuallySolvable {G : Type u} [Group G]
    [IsVirtuallySolvable G] : IsElementaryAmenable G := by
  obtain ⟨H, _, _⟩ := IsVirtuallySolvable.exists_finiteIndex_isSolvable (G := G)
  exact (isElementaryAmenable_iff_of_finiteIndex H).mpr .of_isSolvable

/-- Every virtually nilpotent group belongs to Day's class $\mathcal{EG}$ of elementary amenable
groups. -/
theorem IsElementaryAmenable.of_isVirtuallyNilpotent {G : Type u} [Group G]
    (h : IsVirtuallyNilpotent G) : IsElementaryAmenable G :=
  let _ := IsVirtuallySolvable.of_isVirtuallyNilpotent h
  .of_isVirtuallySolvable

/-- Every polycyclic group belongs to Day's class $\mathcal{EG}$ of elementary amenable groups. -/
theorem IsElementaryAmenable.of_isPolycyclic {G : Type u} [Group G] [IsPolycyclic G] :
    IsElementaryAmenable G :=
  .of_isSolvable

/-- Every virtually polycyclic group belongs to Day's class $\mathcal{EG}$ of elementary amenable
groups. -/
theorem IsElementaryAmenable.of_isVirtuallyPolycyclic {G : Type u} [Group G]
    [IsVirtuallyPolycyclic G] : IsElementaryAmenable G :=
  .of_isVirtuallySolvable

end Group

namespace DihedralGroup

/-- Every dihedral group `DihedralGroup n` (including the infinite dihedral group
`DihedralGroup 0`) is elementary amenable. -/
theorem isElementaryAmenable (n : ℕ) : Group.IsElementaryAmenable (DihedralGroup n) :=
  .of_isSolvable

end DihedralGroup

/-! ### Amenability of Elementary Amenable Groups and Non-Elementary Free Group Witnesses -/

namespace Group

/-- Every group in Chou's restricted class $\mathcal{EG}_0$ admits counting-measure Følner sets. -/
theorem IsChouElementaryAmenable.hasFoelnerSets {G : Type u} [Group G]
    (hG : IsChouElementaryAmenable G) : TauCeti.HasFoelnerSets G := by
  induction hG with
  | of_finite G =>
    let : TopologicalSpace G := ⊥
    have : DiscreteTopology G := discreteTopology_bot G
    exact TauCeti.Amenable.hasFoelnerSets
  | of_comm G =>
    let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := mul_comm' }
    let : TopologicalSpace G := ⊥
    have : DiscreteTopology G := discreteTopology_bot G
    exact TauCeti.Amenable.hasFoelnerSets
  | of_mulEquiv e _ ih =>
    exact e.hasFoelnerSets_iff.mp ih
  | @of_extension G _ N _ _ _ ihN ihQ =>
    let : TopologicalSpace G := ⊥
    have : DiscreteTopology G := discreteTopology_bot G
    have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology (isOpen_discrete _)
    have : TauCeti.Amenable N := TauCeti.amenable_iff_hasFoelnerSets.mpr ihN
    have : TauCeti.Amenable (G ⧸ N) := TauCeti.amenable_iff_hasFoelnerSets.mpr ihQ
    have : TauCeti.Amenable G := TauCeti.Amenable.of_subgroup_quotient N
    exact TauCeti.Amenable.hasFoelnerSets
  | @of_directedUnion G _ D hne hdir htop _ ih =>
    let : TopologicalSpace G := ⊥
    have : DiscreteTopology G := discreteTopology_bot G
    have : Nonempty ↥D := hne.to_subtype
    have : ∀ H : ↥D, TauCeti.Amenable ↥H.val := fun H ↦
      TauCeti.amenable_iff_hasFoelnerSets.mpr (ih H.val H.property)
    have : TauCeti.Amenable G :=
      TauCeti.Amenable.of_directed_of_iSup_eq_top hdir.directed_val
        ((sSup_eq_iSup' D).symm.trans htop)
    exact TauCeti.Amenable.hasFoelnerSets

/-- Every elementary amenable group admits counting-measure Følner sets. -/
theorem IsElementaryAmenable.hasFoelnerSets {G : Type u} [Group G]
    (hG : IsElementaryAmenable G) : TauCeti.HasFoelnerSets G :=
  hG.isChouElementaryAmenable.hasFoelnerSets

/-- Every elementary amenable group is amenable under every topological group topology. -/
theorem IsElementaryAmenable.amenable {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : IsElementaryAmenable G) : TauCeti.Amenable G := by
  refine TauCeti.Amenable.of_discrete ?_
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := discreteTopology_bot G
  exact TauCeti.amenable_iff_hasFoelnerSets.mpr hG.hasFoelnerSets

/-- For any nontrivial alphabet `α`, the free group `FreeGroup α` does not belong to Day's class
$\mathcal{EG}$ of elementary amenable groups. -/
theorem not_isElementaryAmenable_freeGroup {α : Type u} [Nontrivial α] :
    ¬ IsElementaryAmenable (FreeGroup α) := fun h ↦ by
  let : TopologicalSpace (FreeGroup α) := ⊥
  have : DiscreteTopology (FreeGroup α) := discreteTopology_bot _
  exact TauCeti.not_amenable_freeGroup h.amenable

/-- The infinite cyclic group `Multiplicative ℤ` is elementary amenable. -/
theorem isElementaryAmenable_multiplicative_int : IsElementaryAmenable (Multiplicative ℤ) :=
  .of_comm (Multiplicative ℤ)

/-- Domain-authentic `[Nontrivial]` positive witness for `Group.IsElementaryAmenable` (witnessed by
the non-commutative infinite dihedral group `DihedralGroup 0`). -/
theorem exists_nontrivial_isElementaryAmenable :
    ∃ (G : Type) (_ : Group G), Nontrivial G ∧ ¬ IsMulCommutative G ∧ IsElementaryAmenable G :=
  ⟨DihedralGroup 0, inferInstance, inferInstance, DihedralGroup.not_isMulCommutative_zero,
    DihedralGroup.isElementaryAmenable 0⟩

/-- Domain-authentic `[Nontrivial]` negative witness for `Group.IsElementaryAmenable` (witnessed by
the non-abelian free group `FreeGroup (Fin 2)`). -/
theorem exists_nontrivial_not_isElementaryAmenable :
    ∃ (G : Type) (_ : Group G), Nontrivial G ∧ ¬ IsElementaryAmenable G :=
  ⟨FreeGroup (Fin 2), inferInstance, ⟨FreeGroup.of 0, 1, FreeGroup.of_ne_one 0⟩,
    not_isElementaryAmenable_freeGroup⟩

end Group

end
