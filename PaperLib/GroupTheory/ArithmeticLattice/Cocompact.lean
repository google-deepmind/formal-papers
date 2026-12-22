module

public import TauCeti.GroupTheory.QuotientGroup.Basic
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
public import TauCeti.Topology.Algebra.Group.Subgroup

public import Mathlib.GroupTheory.Commensurable
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-!
# Cocompact Subgroups, Weil's Compact-Transversal Criterion, and Uniform Lattices

Let $G$ be a topological group and $H \le G$ a subgroup. The subgroup $H$ is *cocompact* if the left
coset space $G / H$ equipped with the quotient topology is compact, and $\Gamma \le G$ is a *uniform
lattice* (or *cocompact lattice*) if $\Gamma$ is discrete in the subspace topology and cocompact in
$G$. This module develops cocompact subgroups and uniform lattices in multiplicative
(`Subgroup.IsCocompact`, `PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice`) and additive
(`AddSubgroup.IsCocompact`,
`AddSubgroup.IsUniformLattice`) groups:

1. **Cocompact subgroups**: typeclass `Subgroup.IsCocompact`, instances on `⊤` and compact ambient
   groups, and `QuotientGroup.quotientBotContinuousMulEquiv : G ⧸ ⊥ ≃ₜ* G` identifying
   cocompactness of `⊥` with `CompactSpace G`.
2. **Weil's compact-transversal criterion**: coset-surjectivity equivalence
   `(QuotientGroup.mk : G → G ⧸ H) '' K = Set.univ ↔ K * (H : Set G) = Set.univ`, sufficiency of a
   compact left or right transversal in topological groups, and existence of compact left and right
   transversals in locally compact groups.
3. **Uniform lattices and permanence**: typeclass
`PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice`, upward monotonicity
   (`Subgroup.IsCocompact.mono`), finite-transversal and finite-relative-index compact-cover
   descent without local compactness (`Subgroup.isCompact_mul_and_mul_eq_univ_of_finite_mul_eq`,
   `Subgroup.IsCocompact.of_isCompact_mul_eq_univ_of_finite_mul_eq`,
   `Subgroup.exists_isCompact_mul_eq_univ_of_isFiniteRelIndex`), finite-index and commensurability
   invariance, transport along `ContinuousMulEquiv`, inner conjugation (`MulAut.conj`, `ConjAct`),
   direct products (`Subgroup.prod`), and equivalence with finiteness in compact `T₁` groups.
4. **Separation witnesses**: `ℤ ≤ ℝ` is a uniform lattice, `{0} ≤ ℝ` is discrete and not cocompact,
   and `ℚ ≤ ℝ` is cocompact and not discrete (with multiplicative counterparts on
   `Multiplicative ℝ`).

## Main declarations

* `Subgroup.IsCocompact`, `AddSubgroup.IsCocompact`, `Subgroup.isCocompact_iff`,
  `QuotientGroup.quotientBotContinuousMulEquiv`, `Subgroup.isCocompact_bot_iff`.
* `Subgroup.IsCocompact.of_isCompact_mul_eq_univ`,
  `Subgroup.IsCocompact.of_isCompact_coe_mul_eq_univ`,
  `Subgroup.isCocompact_iff_exists_isCompact_mul_eq_univ`,
  `Subgroup.isCocompact_iff_exists_isCompact_coe_mul_eq_univ`.
* `PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice`, `AddSubgroup.IsUniformLattice`,
  `Subgroup.isUniformLattice_iff`,
  `Subgroup.IsCocompact.mono`, `Subgroup.isCompact_mul_and_mul_eq_univ_of_finite_mul_eq`,
  `Subgroup.IsCocompact.of_isCompact_mul_eq_univ_of_finite_mul_eq`,
  `Subgroup.exists_isCompact_mul_eq_univ_of_isFiniteRelIndex`,
  `Subgroup.isCocompact_iff_of_isFiniteRelIndex`,
  `Subgroup.isUniformLattice_iff_of_isFiniteRelIndex`, `Subgroup.Commensurable.isCocompact_iff`,
  `Subgroup.Commensurable.isUniformLattice_iff`.
* `ContinuousMulEquiv.quotientHomeomorph`, `ContinuousMulEquiv.subgroupMapEquiv`,
  `Subgroup.isCocompact_map_continuousMulEquiv_iff`,
  `Subgroup.isUniformLattice_map_continuousMulEquiv_iff`,
  `Subgroup.isCocompact_mulAut_conj_smul_iff`, `Subgroup.isUniformLattice_mulAut_conj_smul_iff`,
  `QuotientGroup.prodHomeomorph`, `Subgroup.isCocompact_prod_iff`,
  `Subgroup.isUniformLattice_prod_iff`, `Subgroup.discreteTopology_iff_finite_of_compactSpace`,
  `Subgroup.isUniformLattice_iff_finite_of_compactSpace`.
* `Subgroup.indiscreteTopology_quotient_of_dense`,
  `AddSubgroup.instIsUniformLatticeZMultiplesOneReal`, `AddSubgroup.not_isCocompact_bot_real`,
  `AddSubgroup.dense_range_ratCast_real`,
  `AddSubgroup.instIndiscreteTopologyQuotientRangeRatCastReal`,
  `AddSubgroup.instIsCocompactRangeRatCastReal`,
  `AddSubgroup.not_discreteTopology_range_ratCast_real`,
  `AddSubgroup.exists_isUniformLattice_real`, `AddSubgroup.exists_discrete_not_isCocompact_real`,
  `AddSubgroup.exists_isCocompact_not_discrete_real`.

## References

* Philip Engel, Salim Tayou, *On the non-abelian Hodge locus I*, arXiv:2305.00943 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Topology
open scoped Pointwise

private theorem homeomorph_compactSpace_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : CompactSpace X ↔ CompactSpace Y :=
  ⟨fun _ ↦ e.compactSpace, fun _ ↦ e.symm.compactSpace⟩

/-! ### Cocompact subgroups and boundary coset spaces -/

/-- An additive subgroup `H` of a topological additive group `G` is cocompact if `G ⧸ H` is
compact in the quotient topology. -/
class AddSubgroup.IsCocompact {G : Type*} [AddGroup G] [TopologicalSpace G]
    (H : AddSubgroup G) : Prop where
  /-- The quotient space `G ⧸ H` is compact. -/
  compactSpace_quotient : CompactSpace (G ⧸ H)

/-- A subgroup `H` of a topological group `G` is cocompact if `G ⧸ H` is compact in the quotient
topology. -/
@[to_additive]
class Subgroup.IsCocompact {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) : Prop where
  /-- The left coset space `G ⧸ H` is compact. -/
  compactSpace_quotient : CompactSpace (G ⧸ H)

attribute [instance] Subgroup.IsCocompact.compactSpace_quotient
  AddSubgroup.IsCocompact.compactSpace_quotient

namespace QuotientGroup

section QuotientBot
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The quotient `G ⧸ (⊥ : Subgroup G)` is canonically isomorphic as a topological group to `G`,
upgrading `QuotientGroup.quotientBot` to a `ContinuousMulEquiv`. -/
@[to_additive /-- The quotient `G ⧸ (⊥ : AddSubgroup G)` is canonically isomorphic as a topological
additive group to `G`, upgrading `QuotientAddGroup.quotientBot` to a `ContinuousAddEquiv`. -/]
def quotientBotContinuousMulEquiv : G ⧸ (⊥ : Subgroup G) ≃ₜ* G where
  toMulEquiv := QuotientGroup.quotientBot
  continuous_toFun := (QuotientGroup.isQuotientMap_mk ⊥).continuous_iff.mpr continuous_id
  continuous_invFun := QuotientGroup.continuous_mk

/-- The underlying `MulEquiv` of `quotientBotContinuousMulEquiv` is `QuotientGroup.quotientBot`. -/
@[to_additive (attr := simp) /-- The underlying `AddEquiv` of `quotientBotContinuousAddEquiv` is
`QuotientAddGroup.quotientBot`. -/]
theorem coe_quotientBotContinuousMulEquiv :
    (quotientBotContinuousMulEquiv (G := G) : G ⧸ (⊥ : Subgroup G) ≃* G) =
      QuotientGroup.quotientBot := by rfl

/-- `quotientBotContinuousMulEquiv` sends the coset of `g` to `g`. -/
@[to_additive (attr := simp) /-- `quotientBotContinuousAddEquiv` sends the coset of `g` to `g`. -/]
theorem quotientBotContinuousMulEquiv_mk (g : G) :
    quotientBotContinuousMulEquiv (g : G ⧸ (⊥ : Subgroup G)) = g := by rfl

/-- The inverse of `quotientBotContinuousMulEquiv` sends `g` to its coset in `G ⧸ ⊥`. -/
@[to_additive (attr := simp) /-- The inverse of `quotientBotContinuousAddEquiv` sends `g` to its
coset in `G ⧸ ⊥`. -/]
theorem quotientBotContinuousMulEquiv_symm_apply (g : G) :
    quotientBotContinuousMulEquiv.symm g = (g : G ⧸ (⊥ : Subgroup G)) := by rfl
end QuotientBot
end QuotientGroup

namespace Subgroup

section Basic
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Propositional equality identifying `Subgroup.IsCocompact` with `CompactSpace (G ⧸ H)`. -/
@[to_additive /-- Propositional equality identifying `AddSubgroup.IsCocompact` with
`CompactSpace (G ⧸ H)`. -/]
theorem isCocompact_def (H : Subgroup G) : H.IsCocompact = CompactSpace (G ⧸ H) :=
  propext ⟨fun h ↦ h.compactSpace_quotient, fun h ↦ ⟨h⟩⟩

/-- A subgroup `H` is cocompact in `G` if and only if `G ⧸ H` is compact. -/
@[to_additive (attr := simp, grind =) /-- An additive subgroup `H` is cocompact in `G` if and only
if `G ⧸ H` is compact. -/]
theorem isCocompact_iff (H : Subgroup G) : H.IsCocompact ↔ CompactSpace (G ⧸ H) :=
  ⟨fun h ↦ h.compactSpace_quotient, fun h ↦ ⟨h⟩⟩

/-- The whole group `⊤ : Subgroup G` is always cocompact. -/
@[to_additive /-- The whole additive group `⊤ : AddSubgroup G` is always cocompact. -/]
instance instIsCocompactTop : (⊤ : Subgroup G).IsCocompact where
  compactSpace_quotient := inferInstance

/-- Every subgroup of a compact topological group is cocompact. -/
@[to_additive /-- Every additive subgroup of a compact topological additive group is cocompact. -/]
instance instIsCocompactOfCompactSpace [CompactSpace G] (H : Subgroup G) : H.IsCocompact where
  compactSpace_quotient := inferInstance

/-- The quotient `G ⧸ (⊥ : Subgroup G)` is compact if and only if `G` is compact. -/
@[to_additive (attr := simp) /-- The quotient `G ⧸ (⊥ : AddSubgroup G)` is compact if and only if
`G` is compact. -/]
theorem compactSpace_quotient_bot : CompactSpace (G ⧸ (⊥ : Subgroup G)) ↔ CompactSpace G :=
  homeomorph_compactSpace_iff (QuotientGroup.quotientBotContinuousMulEquiv (G := G)).toHomeomorph

/-- The trivial subgroup `⊥ : Subgroup G` is cocompact if and only if `G` is compact. -/
@[to_additive (attr := grind =) /-- The trivial additive subgroup `⊥ : AddSubgroup G` is cocompact
if and only if `G` is compact. -/]
theorem isCocompact_bot_iff : (⊥ : Subgroup G).IsCocompact ↔ CompactSpace G := by
  rw [isCocompact_iff, compactSpace_quotient_bot]

/-- In a noncompact group `G`, the trivial subgroup `⊥` is not cocompact. -/
@[to_additive /-- In a noncompact additive group `G`, the trivial additive subgroup `⊥` is not
cocompact. -/]
theorem not_isCocompact_bot_of_not_compactSpace (hG : ¬ CompactSpace G) :
    ¬ (⊥ : Subgroup G).IsCocompact :=
  mt isCocompact_bot_iff.mp hG
end Basic

/-! ### Weil's compact-transversal characterization of cocompactness -/

section CompactCover
/-- For `H ≤ G` and `K ⊆ G`, `(H : Set G) * K = Set.univ` iff `K⁻¹ * (H : Set G) = Set.univ`. -/
@[to_additive /-- For `H ≤ G` and `K ⊆ G`, `(H : Set G) + K = Set.univ` iff
`(-K) + (H : Set G) = Set.univ`. -/]
theorem coe_mul_eq_univ_iff_inv_mul_eq_univ {G : Type*} [Group G] (H : Subgroup G) (K : Set G) :
    (H : Set G) * K = Set.univ ↔ K⁻¹ * (H : Set G) = Set.univ := by
  rw [Set.eq_univ_iff_forall, Set.eq_univ_iff_forall]
  refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · obtain ⟨x, hx, k, hk, hxk⟩ := Set.mem_mul.mp (h g⁻¹)
    refine Set.mem_mul.mpr ⟨k⁻¹, Set.mem_inv.mpr (by simpa only [inv_inv] using hk),
      x⁻¹, H.inv_mem hx, ?_⟩
    rw [← mul_inv_rev, hxk, inv_inv]
  · obtain ⟨k, hk, x, hx, hkx⟩ := Set.mem_mul.mp (h g⁻¹)
    refine Set.mem_mul.mpr ⟨x⁻¹, H.inv_mem hx, k⁻¹, by simpa using hk, ?_⟩
    rw [← mul_inv_rev, hkx, inv_inv]

/-- If a compact subset `K ⊆ G` maps onto `G ⧸ H`, then `H` is cocompact. -/
@[to_additive /-- If a compact subset `K ⊆ G` maps onto `G ⧸ H`, then the additive subgroup `H` is
cocompact. -/]
theorem IsCocompact.of_isCompact_image_mk_eq_univ {G : Type*} [Group G] [TopologicalSpace G]
    {H : Subgroup G} {K : Set G} (hK : IsCompact K)
    (hKH : (QuotientGroup.mk : G → G ⧸ H) '' K = Set.univ) : H.IsCocompact :=
  ⟨⟨hKH ▸ hK.image QuotientGroup.continuous_mk⟩⟩

/-- If `K ⊆ G` is compact and `K * H = Set.univ`, then `H` is cocompact in `G`. -/
@[to_additive /-- If `K ⊆ G` is compact and `K + H = Set.univ`, then `H` is cocompact in `G`. -/]
theorem IsCocompact.of_isCompact_mul_eq_univ {G : Type*} [Group G] [TopologicalSpace G]
    {H : Subgroup G} {K : Set G} (hK : IsCompact K) (hKH : K * (H : Set G) = Set.univ) :
    H.IsCocompact :=
  IsCocompact.of_isCompact_image_mk_eq_univ hK (QuotientGroup.image_mk_eq_univ_iff.mpr hKH)

/-- In a group with continuous inversion, if `K ⊆ G` is compact and `H * K = Set.univ`, then `H` is
cocompact in `G`. -/
@[to_additive /-- In an additive group with continuous negation, if `K ⊆ G` is compact and
`H + K = Set.univ`, then `H` is cocompact in `G`. -/]
theorem IsCocompact.of_isCompact_coe_mul_eq_univ {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousInv G] {H : Subgroup G} {K : Set G} (hK : IsCompact K)
    (hHK : (H : Set G) * K = Set.univ) : H.IsCocompact :=
  IsCocompact.of_isCompact_mul_eq_univ hK.inv ((H.coe_mul_eq_univ_iff_inv_mul_eq_univ K).mp hHK)

/-- **Weil's compact-transversal theorem (left form, necessity).** Every cocompact subgroup `H` of a
locally compact group `G` with separately continuous multiplication admits a compact `K ⊆ G` with
`K * H = Set.univ`. -/
@[to_additive /-- **Weil's compact-transversal theorem (left form, necessity).** Every cocompact
additive subgroup `H` of a locally compact additive group `G` with separately continuous addition
admits a compact `K ⊆ G` with `K + H = Set.univ`. -/]
theorem IsCocompact.exists_isCompact_mul_eq_univ {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [LocallyCompactSpace G] (H : Subgroup G) [H.IsCocompact] :
    ∃ K : Set G, IsCompact K ∧ K * (H : Set G) = Set.univ := by
  choose g hg using QuotientGroup.mk_surjective (s := H)
  choose U hU_comp hU_nhds using fun q : G ⧸ H ↦ exists_compact_mem_nhds (g q)
  have hopen : ∀ q : G ⧸ H, IsOpen ((QuotientGroup.mk : G → G ⧸ H) '' interior (U q)) :=
    fun q ↦ QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_interior
  have hcover : (Set.univ : Set (G ⧸ H)) ⊆
      ⋃ q : G ⧸ H, (QuotientGroup.mk : G → G ⧸ H) '' interior (U q) := fun q _ ↦
    Set.mem_iUnion.mpr ⟨q, g q, mem_interior_iff_mem_nhds.mpr (hU_nhds q), hg q⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
  refine ⟨⋃ q ∈ s, U q, s.isCompact_biUnion fun q _ ↦ hU_comp q, ?_⟩
  rw [← QuotientGroup.image_mk_eq_univ_iff, Set.eq_univ_iff_forall]
  intro q
  obtain ⟨q₀, hq₀s, x, hx, hxq⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ q))
  exact ⟨x, Set.mem_biUnion hq₀s (interior_subset hx), hxq⟩

/-- **Weil's compact-transversal theorem (right form, necessity).** Every cocompact subgroup `H` of
a locally compact topological group `G` admits a compact `K ⊆ G` with `H * K = Set.univ`. -/
@[to_additive /-- **Weil's compact-transversal theorem (right form, necessity).** Every cocompact
additive subgroup `H` of a locally compact additive topological group `G` admits a compact `K ⊆ G`
with `H + K = Set.univ`. -/]
theorem IsCocompact.exists_isCompact_coe_mul_eq_univ {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (H : Subgroup G) [H.IsCocompact] :
    ∃ K : Set G, IsCompact K ∧ (H : Set G) * K = Set.univ := by
  obtain ⟨K, hK, hKH⟩ := IsCocompact.exists_isCompact_mul_eq_univ H
  exact ⟨K⁻¹, hK.inv, (coe_mul_eq_univ_iff_inv_mul_eq_univ H K⁻¹).mpr (by rwa [inv_inv])⟩

/-- **Weil's compact-transversal characterization (left form).** In a locally compact group `G` with
separately continuous multiplication, `H` is cocompact iff `K * H = Set.univ` for some compact
`K ⊆ G`. -/
@[to_additive /-- **Weil's compact-transversal characterization (left form).** In a locally compact
additive group `G` with separately continuous addition, `H` is cocompact iff `K + H = Set.univ` for
some compact `K ⊆ G`. -/]
theorem isCocompact_iff_exists_isCompact_mul_eq_univ {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [LocallyCompactSpace G] (H : Subgroup G) :
    H.IsCocompact ↔ ∃ K : Set G, IsCompact K ∧ K * (H : Set G) = Set.univ :=
  ⟨fun _ ↦ IsCocompact.exists_isCompact_mul_eq_univ H,
    fun ⟨_, hK, hKH⟩ ↦ IsCocompact.of_isCompact_mul_eq_univ hK hKH⟩

/-- **Weil's compact-transversal characterization (right form).** In a locally compact topological
group `G`, `H` is cocompact iff `H * K = Set.univ` for some compact `K ⊆ G`. -/
@[to_additive /-- **Weil's compact-transversal characterization (right form).** In a locally compact
additive topological group `G`, `H` is cocompact iff `H + K = Set.univ` for some compact
`K ⊆ G`. -/]
theorem isCocompact_iff_exists_isCompact_coe_mul_eq_univ {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (H : Subgroup G) :
    H.IsCocompact ↔ ∃ K : Set G, IsCompact K ∧ (H : Set G) * K = Set.univ :=
  ⟨fun _ ↦ IsCocompact.exists_isCompact_coe_mul_eq_univ H,
    fun ⟨_, hK, hHK⟩ ↦ IsCocompact.of_isCompact_coe_mul_eq_univ hK hHK⟩
end CompactCover
end Subgroup

/-! ### Uniform lattices -/

/-- An additive subgroup `Γ` of a topological additive group `G` is a uniform lattice if `Γ` is
discrete in the subspace topology and cocompact in `G`. -/
class AddSubgroup.IsUniformLattice {G : Type*} [AddGroup G] [TopologicalSpace G]
    (Γ : AddSubgroup G) : Prop extends Γ.IsCocompact where
  /-- The additive subgroup `Γ` carries the discrete subspace topology. -/
  discreteTopology : DiscreteTopology Γ

/-- A subgroup `Γ` of a topological group `G` is a uniform lattice if `Γ` is discrete in the
subspace topology and cocompact in `G`. -/
@[to_additive _root_.AddSubgroup.IsUniformLattice]
class _root_.PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice {G : Type*} [Group G]
  [TopologicalSpace G]
    (Γ : Subgroup G) : Prop extends Γ.IsCocompact where
  /-- The subgroup `Γ` carries the discrete subspace topology. -/
  discreteTopology : DiscreteTopology Γ

attribute [instance] PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice.discreteTopology
  AddSubgroup.IsUniformLattice.discreteTopology

/-- Every additive uniform lattice is cocompact. -/
add_decl_doc AddSubgroup.IsUniformLattice.toIsCocompact

/-- Every uniform lattice is cocompact. -/
add_decl_doc PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice.toIsCocompact

namespace Subgroup

section UniformBasic
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Propositional equality unfolding `PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice`. -/
@[to_additive /-- Propositional equality unfolding `AddSubgroup.IsUniformLattice`. -/]
theorem isUniformLattice_def (Γ : Subgroup G) :
    (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice Γ) = (DiscreteTopology Γ ∧ CompactSpace
      (G ⧸ Γ)) :=
  propext ⟨fun h ↦ ⟨h.discreteTopology, h.compactSpace_quotient⟩,
    fun ⟨hd, hc⟩ ↦ { toIsCocompact := ⟨hc⟩, discreteTopology := hd }⟩

/-- A subgroup `Γ` is a uniform lattice in `G` iff `Γ` is discrete and `G ⧸ Γ` is compact. -/
@[to_additive (attr := simp, grind =) /-- An additive subgroup `Γ` is a uniform lattice in `G` iff
`Γ` is discrete and `G ⧸ Γ` is compact. -/]
theorem isUniformLattice_iff (Γ : Subgroup G) :
    (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice Γ) ↔ DiscreteTopology Γ ∧ CompactSpace
      (G ⧸ Γ) :=
  ⟨fun h ↦ ⟨h.discreteTopology, h.compactSpace_quotient⟩,
    fun ⟨hd, hc⟩ ↦ { toIsCocompact := ⟨hc⟩, discreteTopology := hd }⟩

/-- A subgroup `Γ` is a uniform lattice in `G` iff `Γ` is discrete and cocompact. -/
@[to_additive /-- An additive subgroup `Γ` is a uniform lattice in `G` iff `Γ` is discrete and
cocompact. -/]
theorem isUniformLattice_iff_isCocompact (Γ : Subgroup G) :
    (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice Γ) ↔ DiscreteTopology Γ ∧ Γ.IsCocompact
      :=
  ⟨fun h ↦ ⟨h.discreteTopology, h.toIsCocompact⟩,
    fun ⟨hd, hc⟩ ↦ { toIsCocompact := hc, discreteTopology := hd }⟩

/-- The whole group `⊤ : Subgroup G` is a uniform lattice iff `G` is discrete. -/
@[to_additive /-- The whole additive group `⊤ : AddSubgroup G` is a uniform lattice iff `G` is
discrete. -/]
theorem isUniformLattice_top_iff : (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice
  (⊤ : Subgroup G)) ↔ DiscreteTopology G := by
  rw [isUniformLattice_iff_isCocompact, and_iff_left instIsCocompactTop]
  exact (Homeomorph.Set.univ G).discreteTopology_iff

/-- The trivial subgroup `⊥ : Subgroup G` is a uniform lattice iff `G` is compact. -/
@[to_additive /-- The trivial additive subgroup `⊥ : AddSubgroup G` is a uniform lattice iff `G` is
compact. -/]
theorem isUniformLattice_bot_iff : (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice
  (⊥ : Subgroup G)) ↔ CompactSpace G := by
  rw [isUniformLattice_iff_isCocompact, isCocompact_bot_iff,
    and_iff_right (inferInstance : DiscreteTopology (⊥ : Subgroup G))]

/-- In a compact topological group, the trivial subgroup `⊥` is a uniform lattice. -/
@[to_additive /-- In a compact topological additive group, `⊥` is a uniform lattice. -/]
instance
  instIsUniformLatticeBot
  [CompactSpace G] : (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice (⊥ : Subgroup G)) :=
  isUniformLattice_bot_iff.mpr inferInstance

/-- In a locally compact group `G` with separately continuous multiplication, `Γ` is a uniform
lattice iff `Γ` is discrete and `K * Γ = Set.univ` for some compact `K ⊆ G`. -/
@[to_additive /-- In a locally compact additive group `G` with separately continuous addition, `Γ`
is a uniform lattice iff `Γ` is discrete and `K + Γ = Set.univ` for some compact `K ⊆ G`. -/]
theorem isUniformLattice_iff_exists_isCompact_mul_eq_univ [SeparatelyContinuousMul G]
    [LocallyCompactSpace G] (Γ : Subgroup G) :
    (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice Γ) ↔
      DiscreteTopology Γ ∧ ∃ K : Set G, IsCompact K ∧ K * (Γ : Set G) = Set.univ := by
  rw [isUniformLattice_iff_isCocompact, isCocompact_iff_exists_isCompact_mul_eq_univ]

/-- In a locally compact topological group `G`, `Γ` is a uniform lattice iff `Γ` is discrete and
`Γ * K = Set.univ` for some compact `K ⊆ G`. -/
@[to_additive /-- In a locally compact additive topological group `G`, `Γ` is a uniform lattice iff
`Γ` is discrete and `Γ + K = Set.univ` for some compact `K ⊆ G`. -/]
theorem isUniformLattice_iff_exists_isCompact_coe_mul_eq_univ [IsTopologicalGroup G]
    [LocallyCompactSpace G] (Γ : Subgroup G) :
    (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice Γ) ↔
      DiscreteTopology Γ ∧ ∃ K : Set G, IsCompact K ∧ (Γ : Set G) * K = Set.univ := by
  rw [isUniformLattice_iff_isCocompact, isCocompact_iff_exists_isCompact_coe_mul_eq_univ]
end UniformBasic

/-! ### Upward containment, finite-index descent, and commensurability invariance -/

section ContainmentAndCommensurability
/-- **Upward containment of cocompactness.** If `H ≤ K` and `H` is cocompact in `G`, then `K` is
cocompact in `G`. -/
@[to_additive /-- **Upward containment of cocompactness.** If `H ≤ K` are additive subgroups and `H`
is cocompact in `G`, then `K` is cocompact in `G`. -/]
theorem IsCocompact.mono {G : Type*} [Group G] [TopologicalSpace G] {H K : Subgroup G}
    (hHK : H ≤ K) [H.IsCocompact] : K.IsCocompact :=
  ⟨compactSpace_quotient_of_le hHK⟩

/-- **Finite-transversal compact-cover descent.** In a group `G` with separately continuous
multiplication, if `K ⊆ G` is compact with `K * H = Set.univ` and `F ⊆ G` is finite with
`H = F * L`, then `K * F` is compact and `(K * F) * L = Set.univ`. -/
@[to_additive /-- **Finite-transversal compact-cover descent.** In an additive group `G` with
separately continuous addition, if `K ⊆ G` is compact with `K + H = Set.univ` and `F ⊆ G` is
finite with `H = F + L`, then `K + F` is compact and `(K + F) + L = Set.univ`. -/]
theorem isCompact_mul_and_mul_eq_univ_of_finite_mul_eq {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {L H : Subgroup G} {K F : Set G}
    (hK : IsCompact K) (hKH : K * (H : Set G) = Set.univ) (hF : F.Finite)
    (hFL : (H : Set G) = F * (L : Set G)) :
    IsCompact (K * F) ∧ (K * F) * (L : Set G) = Set.univ :=
  ⟨Set.iUnion_mul_right_image (s := K) (t := F) ▸
    hF.isCompact_biUnion fun f _ ↦ hK.image (continuous_mul_const f),
    by rw [mul_assoc, ← hFL, hKH]⟩

/-- Without assuming local compactness, if `K ⊆ G` is compact with `K * H = Set.univ` and `F ⊆ G`
is finite with `H = F * L`, then `L` is cocompact in `G`. -/
@[to_additive /-- Without assuming local compactness, if `K ⊆ G` is compact with `K + H = Set.univ`
and `F ⊆ G` is finite with `H = F + L`, then `L` is cocompact in `G`. -/]
theorem IsCocompact.of_isCompact_mul_eq_univ_of_finite_mul_eq {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {L H : Subgroup G} {K F : Set G}
    (hK : IsCompact K) (hKH : K * (H : Set G) = Set.univ) (hF : F.Finite)
    (hFL : (H : Set G) = F * (L : Set G)) : L.IsCocompact :=
  let ⟨hKF, hKFL⟩ := isCompact_mul_and_mul_eq_univ_of_finite_mul_eq hK hKH hF hFL
  IsCocompact.of_isCompact_mul_eq_univ hKF hKFL

/-- **Finite-index compact-cover descent (without `LocallyCompactSpace G`).** In a group `G` with
separately continuous multiplication, if `L` has finite relative index in `H` and `K ⊆ G` is compact
with `K * H = Set.univ`, then there exists a compact set `K' ⊆ G` with `K' * L = Set.univ`. -/
@[to_additive /-- **Finite-index compact-cover descent (without `LocallyCompactSpace G`).** In an
additive group `G` with separately continuous addition, if `L` has finite relative index in `H` and
`K ⊆ G` is compact with `K + H = Set.univ`, then there exists a compact set `K' ⊆ G` with
`K' + L = Set.univ`. -/]
theorem exists_isCompact_mul_eq_univ_of_isFiniteRelIndex {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {L H : Subgroup G} [L.IsFiniteRelIndex H]
    {K : Set G} (hK : IsCompact K) (hKH : K * (H : Set G) = Set.univ) :
    ∃ K' : Set G, IsCompact K' ∧ K' * (L : Set G) = Set.univ := by
  have : (L.subgroupOf H).FiniteIndex := IsFiniteRelIndex.to_finiteIndex_subgroupOf
  let F : Set G := Set.range fun q : H ⧸ L.subgroupOf H ↦ ((Quotient.out q : H) : G)
  have hFL : (H : Set G) = F * ((L ⊓ H : Subgroup G) : Set G) := Set.ext fun x ↦
    ⟨fun hx ↦ let q : H ⧸ L.subgroupOf H := QuotientGroup.mk ⟨x, hx⟩
      ⟨_, ⟨q, rfl⟩, _, ⟨mem_subgroupOf.mp (QuotientGroup.eq.mp (QuotientGroup.out_eq' q)),
        H.mul_mem (H.inv_mem (Quotient.out q).property) hx⟩, mul_inv_cancel_left _ x⟩,
      fun ⟨_, ⟨q, rfl⟩, _, hy, hxy⟩ ↦ hxy ▸ H.mul_mem (Quotient.out q).property hy.2⟩
  obtain ⟨hKF, hKFL⟩ :=
    isCompact_mul_and_mul_eq_univ_of_finite_mul_eq hK hKH (Set.finite_range _) hFL
  exact ⟨K * F, hKF, Set.univ_subset_iff.mp
    (hKFL ▸ Set.mul_subset_mul_left (show ((L ⊓ H : Subgroup G) : Set G) ⊆ L from inf_le_left))⟩

/-- Without assuming local compactness, if `L` has finite relative index in `H` and
`K * H = Set.univ` for a compact `K ⊆ G`, then `L` is cocompact in `G`. -/
@[to_additive /-- Without assuming local compactness, if `L` has finite relative index in `H` and
`K + H = Set.univ` for a compact `K ⊆ G`, then `L` is cocompact in `G`. -/]
theorem IsCocompact.of_isCompact_mul_eq_univ_of_isFiniteRelIndex {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {L H : Subgroup G} [L.IsFiniteRelIndex H]
    {K : Set G} (hK : IsCompact K) (hKH : K * (H : Set G) = Set.univ) : L.IsCocompact := by
  obtain ⟨K', hK', hK'L⟩ := exists_isCompact_mul_eq_univ_of_isFiniteRelIndex (L := L) hK hKH
  exact IsCocompact.of_isCompact_mul_eq_univ hK' hK'L

/-- In a locally compact group `G` with separately continuous multiplication, if `L` has finite
relative index in a cocompact subgroup `H`, then `L` is cocompact. -/
@[to_additive /-- In a locally compact additive group `G` with separately continuous addition, if
`L` has finite relative index in a cocompact additive subgroup `H`, then `L` is cocompact. -/]
theorem IsCocompact.of_isFiniteRelIndex {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [LocallyCompactSpace G] {L H : Subgroup G} [L.IsFiniteRelIndex H]
    [H.IsCocompact] : L.IsCocompact := by
  obtain ⟨K, hK, hKH⟩ := IsCocompact.exists_isCompact_mul_eq_univ H
  exact IsCocompact.of_isCompact_mul_eq_univ_of_isFiniteRelIndex hK hKH

/-- **Finite-index invariance of cocompactness.** In a locally compact group `G` with separately
continuous multiplication, if `L ≤ H` has finite relative index in `H`, then `L` is cocompact iff
`H` is cocompact. -/
@[to_additive /-- **Finite-index invariance of cocompactness.** In a locally compact additive group
`G` with separately continuous addition, if `L ≤ H` has finite relative index in `H`, then `L` is
cocompact iff `H` is cocompact. -/]
theorem isCocompact_iff_of_isFiniteRelIndex {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [LocallyCompactSpace G] {L H : Subgroup G} (hLH : L ≤ H)
    [L.IsFiniteRelIndex H] : L.IsCocompact ↔ H.IsCocompact :=
  ⟨fun _ ↦ IsCocompact.mono hLH, fun _ ↦ IsCocompact.of_isFiniteRelIndex (L := L) (H := H)⟩

/-- **Finite-index invariance of uniform lattices.** In a locally compact Hausdorff topological
group `G`, if `L ≤ H` has finite relative index in `H`, then `L` is a uniform lattice iff `H` is a
uniform lattice. -/
@[to_additive /-- **Finite-index invariance of uniform lattices.** In a locally compact Hausdorff
additive topological group `G`, if `L ≤ H` has finite relative index in `H`, then `L` is a uniform
lattice iff `H` is a uniform lattice. -/]
theorem isUniformLattice_iff_of_isFiniteRelIndex {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] {L H : Subgroup G} (hLH : L ≤ H)
    [L.IsFiniteRelIndex H] : (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice L) ↔
      (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice H) := by
  rw [isUniformLattice_iff_isCocompact, isUniformLattice_iff_isCocompact,
    discreteTopology_iff_of_isFiniteRelIndex hLH, isCocompact_iff_of_isFiniteRelIndex hLH]

/-- **Commensurability invariance of cocompactness.** Commensurable subgroups of a locally compact
group `G` with separately continuous multiplication are simultaneously cocompact. -/
@[to_additive /-- **Commensurability invariance of cocompactness.** Commensurable additive
subgroups of a locally compact additive group `G` with separately continuous addition are
simultaneously cocompact. -/]
theorem Commensurable.isCocompact_iff {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [LocallyCompactSpace G] {H K : Subgroup G}
    (h : H.Commensurable K) : H.IsCocompact ↔ K.IsCocompact :=
  have := h.1; have := h.2
  ⟨fun _ ↦ IsCocompact.of_isFiniteRelIndex (L := K) (H := H),
    fun _ ↦ IsCocompact.of_isFiniteRelIndex (L := H) (H := K)⟩

/-- In a locally compact group with separately continuous multiplication, `H ⊓ K` is cocompact when
`H` is cocompact and commensurable with `K`. -/
@[to_additive /-- In a locally compact additive group with separately continuous addition, `H ⊓ K`
is cocompact when `H` is cocompact and commensurable with `K`. -/]
theorem Commensurable.isCocompact_inf {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [LocallyCompactSpace G] {H K : Subgroup G}
    (h : H.Commensurable K) [H.IsCocompact] : (H ⊓ K).IsCocompact := by
  have : (H ⊓ K).IsFiniteRelIndex H := ⟨inf_relIndex_left H K ▸ h.2.relIndex_ne_zero⟩
  exact IsCocompact.of_isFiniteRelIndex (L := H ⊓ K) (H := H)

/-- **Commensurability invariance of uniform lattices.** In a locally compact Hausdorff topological
group `G`, commensurable subgroups `H` and `K` are simultaneously uniform lattices. -/
@[to_additive /-- **Commensurability invariance of uniform lattices.** In a locally compact
Hausdorff additive topological group `G`, commensurable additive subgroups `H` and `K` are
simultaneously uniform lattices. -/]
theorem Commensurable.isUniformLattice_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] {H K : Subgroup G}
    (h : H.Commensurable K) : (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice H) ↔
      (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice K) := by
  rw [isUniformLattice_iff_isCocompact, isUniformLattice_iff_isCocompact,
    h.discreteTopology_iff, h.isCocompact_iff]

/-- In a locally compact Hausdorff group, the intersection of two commensurable subgroups is a
uniform lattice when the first is a uniform lattice. -/
@[to_additive /-- In a locally compact Hausdorff additive group, the intersection of two
commensurable additive subgroups is a uniform lattice when the first is a uniform lattice. -/]
theorem Commensurable.isUniformLattice_inf {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] {H K : Subgroup G}
    (h : H.Commensurable K) [(PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice H)] :
      (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice (H ⊓ K)) := by
  have : (H ⊓ K).IsFiniteRelIndex H := ⟨inf_relIndex_left H K ▸ h.2.relIndex_ne_zero⟩
  exact (isUniformLattice_iff_of_isFiniteRelIndex (inf_le_left : H ⊓ K ≤ H)).mpr inferInstance
end ContainmentAndCommensurability
end Subgroup

/-! ### Functoriality along topological group isomorphisms and inner conjugation -/

namespace ContinuousMulEquiv

section Transport
variable {G G' : Type*} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

/-- A topological group isomorphism `e : G ≃ₜ* G'` induces a homeomorphism between `G ⧸ H` and
`G' ⧸ H.map ((e : G ≃* G') : G →* G')` without requiring `H` to be normal. -/
@[to_additive /-- A topological additive group isomorphism `e : G ≃ₜ+ G'` induces a homeomorphism
between `G ⧸ H` and `G' ⧸ H.map ((e : G ≃+ G') : G →+ G')` without requiring `H` to be normal. -/]
def quotientHomeomorph (e : G ≃ₜ* G') (H : Subgroup G) :
    G ⧸ H ≃ₜ G' ⧸ H.map ((e : G ≃* G') : G →* G') :=
  Homeomorph.Quotient.congr e.toHomeomorph fun x₁ x₂ ↦ by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    change x₁⁻¹ * x₂ ∈ H ↔ (e x₁)⁻¹ * e x₂ ∈ H.map ((e : G ≃* G') : G →* G')
    rw [← map_inv, ← map_mul]
    exact ⟨fun h ↦ ⟨x₁⁻¹ * x₂, h, rfl⟩, fun ⟨y, hy, hyeq⟩ ↦ e.injective hyeq ▸ hy⟩

/-- `e.quotientHomeomorph H` sends the coset of `g` to the coset of `e g`. -/
@[to_additive (attr := simp) /-- `e.quotientHomeomorph H` sends the additive coset of `g` to the
additive coset of `e g`. -/]
theorem quotientHomeomorph_mk (e : G ≃ₜ* G') (H : Subgroup G) (g : G) :
    e.quotientHomeomorph H (g : G ⧸ H) = (e g : G' ⧸ H.map ((e : G ≃* G') : G →* G')) := by rfl

/-- The inverse of `e.quotientHomeomorph H` sends the coset of `g'` to the coset of `e.symm g'`. -/
@[to_additive (attr := simp) /-- The inverse of `e.quotientHomeomorph H` sends the additive coset
of `g'` to the additive coset of `e.symm g'`. -/]
theorem quotientHomeomorph_symm_mk (e : G ≃ₜ* G') (H : Subgroup G) (g' : G') :
    (e.quotientHomeomorph H).symm (g' : G' ⧸ H.map ((e : G ≃* G') : G →* G')) =
      (e.symm g' : G ⧸ H) := by rfl

/-- A topological group isomorphism `e : G ≃ₜ* G'` restricts to
`H ≃ₜ* H.map ((e : G ≃* G') : G →* G')`. -/
@[to_additive /-- A topological additive group isomorphism `e : G ≃ₜ+ G'` restricts to
`H ≃ₜ+ H.map ((e : G ≃+ G') : G →+ G')`. -/]
def subgroupMapEquiv (e : G ≃ₜ* G') (H : Subgroup G) :
    H ≃ₜ* H.map ((e : G ≃* G') : G →* G') where
  toMulEquiv := (e : G ≃* G').subgroupMap H
  continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- `e.subgroupMapEquiv H` acts on underlying elements as `e`. -/
@[to_additive (attr := simp) /-- `e.addSubgroupMapEquiv H` acts on underlying elements as `e`. -/]
theorem coe_subgroupMapEquiv_apply (e : G ≃ₜ* G') (H : Subgroup G) (x : H) :
    (e.subgroupMapEquiv H x : G') = e x := by rfl

/-- The inverse of `e.subgroupMapEquiv H` acts on underlying elements as `e.symm`. -/
@[to_additive (attr := simp) /-- The inverse of `e.addSubgroupMapEquiv H` acts on underlying
elements as `e.symm`. -/]
theorem coe_subgroupMapEquiv_symm_apply (e : G ≃ₜ* G') (H : Subgroup G)
    (y : H.map ((e : G ≃* G') : G →* G')) : ((e.subgroupMapEquiv H).symm y : G) = e.symm y := by
  rfl
end Transport
end ContinuousMulEquiv

namespace Subgroup

section EquivAndConjugation
variable {G G' : Type*} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

/-- Transporting a subgroup `H` along `e : G ≃ₜ* G'` preserves compactness of the quotient. -/
@[to_additive (attr := simp) /-- Transporting an additive subgroup `H` along `e : G ≃ₜ+ G'`
preserves compactness of the quotient. -/]
theorem compactSpace_quotient_map_continuousMulEquiv (e : G ≃ₜ* G') (H : Subgroup G) :
    CompactSpace (G' ⧸ H.map ((e : G ≃* G') : G →* G')) ↔ CompactSpace (G ⧸ H) :=
  homeomorph_compactSpace_iff (e.quotientHomeomorph H).symm

/-- Transporting a subgroup `H` along `e : G ≃ₜ* G'` preserves discreteness. -/
@[to_additive (attr := simp) /-- Transporting an additive subgroup `H` along `e : G ≃ₜ+ G'`
preserves discreteness. -/]
theorem discreteTopology_map_continuousMulEquiv (e : G ≃ₜ* G') (H : Subgroup G) :
    DiscreteTopology (H.map ((e : G ≃* G') : G →* G')) ↔ DiscreteTopology H :=
  (e.subgroupMapEquiv H).symm.toHomeomorph.discreteTopology_iff

/-- Transporting a subgroup `H` along `e : G ≃ₜ* G'` preserves cocompactness. -/
@[to_additive (attr := grind =) /-- Transporting an additive subgroup `H` along `e : G ≃ₜ+ G'`
preserves cocompactness. -/]
theorem isCocompact_map_continuousMulEquiv_iff (e : G ≃ₜ* G') (H : Subgroup G) :
    (H.map e.toMonoidHom).IsCocompact ↔ H.IsCocompact := by simp

/-- The image of a cocompact subgroup under `e : G ≃ₜ* G'` is cocompact. -/
@[to_additive /-- The image of a cocompact additive subgroup under `e : G ≃ₜ+ G'` is cocompact. -/]
instance instIsCocompactMapContinuousMulEquiv (e : G ≃ₜ* G') (H : Subgroup G) [H.IsCocompact] :
    (H.map e.toMonoidHom).IsCocompact :=
  (isCocompact_map_continuousMulEquiv_iff e H).mpr ‹_›

/-- Transporting a subgroup `H` along `e : G ≃ₜ* G'` preserves being a uniform lattice. -/
@[to_additive (attr := grind =) /-- Transporting an additive subgroup `H` along `e : G ≃ₜ+ G'`
preserves being a uniform lattice. -/]
theorem isUniformLattice_map_continuousMulEquiv_iff (e : G ≃ₜ* G') (H : Subgroup G) :
    (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice (H.map e.toMonoidHom)) ↔
      (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice H) := by simp

/-- The image of a uniform lattice under `e : G ≃ₜ* G'` is a uniform lattice. -/
@[to_additive /-- The image of an additive uniform lattice under `e : G ≃ₜ+ G'` is a uniform
lattice. -/]
instance instIsUniformLatticeMapContinuousMulEquiv (e : G ≃ₜ* G') (H : Subgroup G)
    [(PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice H)] :
      (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice (H.map e.toMonoidHom)) :=
  (isUniformLattice_map_continuousMulEquiv_iff e H).mpr ‹_›

section Conjugation
variable [SeparatelyContinuousMul G]

private theorem mulAut_conj_smul_eq_map_continuousAut (g : G) (H : Subgroup G) :
    MulAut.conj g • H = H.map ((TauCeti.ContinuousAut.conj g : G ≃* G) : G →* G) := by
  ext x
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, Subgroup.mem_map]
  refine ⟨fun hx ↦ ⟨g⁻¹ * x * g, hx, by simp [mul_assoc]⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  simpa [mul_assoc] using hy

/-- Under separately continuous multiplication, inner conjugation (`MulAut.conj g`) preserves
compactness of `G ⧸ H`. -/
@[simp]
theorem compactSpace_quotient_mulAut_conj_smul (g : G) (H : Subgroup G) :
    CompactSpace (G ⧸ (MulAut.conj g • H)) ↔ CompactSpace (G ⧸ H) := by
  rw [mulAut_conj_smul_eq_map_continuousAut]
  exact compactSpace_quotient_map_continuousMulEquiv (TauCeti.ContinuousAut.conj g) H

/-- Under separately continuous multiplication, inner conjugation (`ConjAct.toConjAct g`) preserves
compactness of `G ⧸ H`. -/
@[simp]
theorem compactSpace_quotient_conjAct_smul (g : G) (H : Subgroup G) :
    CompactSpace (G ⧸ (ConjAct.toConjAct g • H)) ↔ CompactSpace (G ⧸ H) :=
  compactSpace_quotient_mulAut_conj_smul g H

/-- Under separately continuous multiplication, inner conjugation (`MulAut.conj g`) preserves
discreteness of `H`. -/
@[simp]
theorem discreteTopology_mulAut_conj_smul (g : G) (H : Subgroup G) :
    DiscreteTopology (MulAut.conj g • H : Subgroup G) ↔ DiscreteTopology H := by
  rw [mulAut_conj_smul_eq_map_continuousAut]
  exact discreteTopology_map_continuousMulEquiv (TauCeti.ContinuousAut.conj g) H

/-- Under separately continuous multiplication, inner conjugation (`ConjAct.toConjAct g`) preserves
discreteness of `H`. -/
@[simp]
theorem discreteTopology_conjAct_smul (g : G) (H : Subgroup G) :
    DiscreteTopology (ConjAct.toConjAct g • H : Subgroup G) ↔ DiscreteTopology H :=
  discreteTopology_mulAut_conj_smul g H

/-- Under separately continuous multiplication, inner conjugation (`MulAut.conj g`) preserves
`Subgroup.IsCocompact`. -/
@[grind =]
theorem isCocompact_mulAut_conj_smul_iff (g : G) (H : Subgroup G) :
    (MulAut.conj g • H).IsCocompact ↔ H.IsCocompact := by simp

/-- Under separately continuous multiplication, inner conjugation (`ConjAct.toConjAct g`) preserves
`Subgroup.IsCocompact`. -/
@[grind =]
theorem isCocompact_conjAct_smul_iff (g : G) (H : Subgroup G) :
    (ConjAct.toConjAct g • H).IsCocompact ↔ H.IsCocompact := by simp

/-- Under separately continuous multiplication, inner conjugation (`MulAut.conj g`) preserves
`PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice`. -/
@[grind =]
theorem isUniformLattice_mulAut_conj_smul_iff (g : G) (H : Subgroup G) :
    (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice (MulAut.conj g • H)) ↔
      (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice H) := by simp

/-- Under separately continuous multiplication, inner conjugation (`ConjAct.toConjAct g`) preserves
`PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice`. -/
@[grind =]
theorem isUniformLattice_conjAct_smul_iff (g : G) (H : Subgroup G) :
    (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice (ConjAct.toConjAct g • H)) ↔
      (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice H) := by simp

/-- A conjugate `MulAut.conj g • H` of a cocompact subgroup `H` is cocompact. -/
instance instIsCocompactMulAutConjSMul (g : G) (H : Subgroup G) [H.IsCocompact] :
    (MulAut.conj g • H).IsCocompact :=
  (isCocompact_mulAut_conj_smul_iff g H).mpr ‹_›

/-- A conjugate `ConjAct.toConjAct g • H` of a cocompact subgroup `H` is cocompact. -/
instance instIsCocompactConjActSMul (g : G) (H : Subgroup G) [H.IsCocompact] :
    (ConjAct.toConjAct g • H).IsCocompact :=
  (isCocompact_conjAct_smul_iff g H).mpr ‹_›

/-- A conjugate `MulAut.conj g • H` of a uniform lattice `H` is a uniform lattice. -/
instance instIsUniformLatticeMulAutConjSMul (g : G) (H : Subgroup G)
  [(PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice H)] :
    (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice (MulAut.conj g • H)) :=
  (isUniformLattice_mulAut_conj_smul_iff g H).mpr ‹_›

/-- A conjugate `ConjAct.toConjAct g • H` of a uniform lattice `H` is a uniform lattice. -/
instance instIsUniformLatticeConjActSMul (g : G) (H : Subgroup G)
  [(PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice H)] :
    (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice (ConjAct.toConjAct g • H)) :=
  (isUniformLattice_conjAct_smul_iff g H).mpr ‹_›
end Conjugation
end EquivAndConjugation
end Subgroup

/-! ### Direct products and compact groups -/

namespace QuotientGroup

section Prod
variable {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁] [SeparatelyContinuousMul G₁]
  [Group G₂] [TopologicalSpace G₂] [SeparatelyContinuousMul G₂]

/-- In groups with separately continuous multiplication, `(G₁ × G₂) ⧸ (H₁.prod H₂)` is canonically
homeomorphic to `(G₁ ⧸ H₁) × (G₂ ⧸ H₂)`. -/
@[to_additive /-- In additive groups with separately continuous addition,
`(G₁ × G₂) ⧸ (H₁.prod H₂)` is canonically homeomorphic to `(G₁ ⧸ H₁) × (G₂ ⧸ H₂)`. -/]
def prodHomeomorph (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    (G₁ × G₂) ⧸ (H₁.prod H₂) ≃ₜ (G₁ ⧸ H₁) × (G₂ ⧸ H₂) where
  toEquiv := QuotientGroup.prodEquiv H₁ H₂
  continuous_toFun := (QuotientGroup.isQuotientMap_mk (H₁.prod H₂)).continuous_iff.mpr <|
    (QuotientGroup.continuous_mk.comp continuous_fst).prodMk
      (QuotientGroup.continuous_mk.comp continuous_snd)
  continuous_invFun :=
    ((QuotientGroup.isOpenQuotientMap_mk (N := H₁)).prodMap
      (QuotientGroup.isOpenQuotientMap_mk (N := H₂))).isQuotientMap.continuous_iff.mpr <|
      QuotientGroup.continuous_mk.congr fun p ↦
        ((QuotientGroup.prodEquiv H₁ H₂).symm_apply_apply (QuotientGroup.mk p)).symm

/-- `prodHomeomorph H₁ H₂` sends the coset of `(g₁, g₂)` to the pair of cosets `(g₁, g₂)`. -/
@[to_additive (attr := simp) /-- `sumHomeomorph H₁ H₂` sends the additive coset of `(g₁, g₂)` to
the pair of additive cosets `(g₁, g₂)`. -/]
theorem prodHomeomorph_mk (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) (g₁ : G₁) (g₂ : G₂) :
    prodHomeomorph H₁ H₂ ((g₁, g₂) : (G₁ × G₂) ⧸ H₁.prod H₂) =
      ((g₁ : G₁ ⧸ H₁), (g₂ : G₂ ⧸ H₂)) := by rfl

/-- The inverse of `prodHomeomorph H₁ H₂` sends a pair of cosets to the coset of `(g₁, g₂)`. -/
@[to_additive (attr := simp) /-- The inverse of `sumHomeomorph H₁ H₂` sends a pair of additive
cosets to the additive coset of `(g₁, g₂)`. -/]
theorem prodHomeomorph_symm_mk (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) (g₁ : G₁) (g₂ : G₂) :
    (prodHomeomorph H₁ H₂).symm ((g₁ : G₁ ⧸ H₁), (g₂ : G₂ ⧸ H₂)) =
      ((g₁, g₂) : (G₁ × G₂) ⧸ H₁.prod H₂) :=
  (prodHomeomorph H₁ H₂).symm_apply_apply ((g₁, g₂) : (G₁ × G₂) ⧸ H₁.prod H₂)
end Prod
end QuotientGroup

namespace Subgroup

section Prod
variable {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]

/-- The product subgroup `H₁.prod H₂` is discrete iff both `H₁` and `H₂` are discrete. -/
@[to_additive (attr := simp) /-- The product additive subgroup `H₁.prod H₂` is discrete iff both
`H₁` and `H₂` are discrete. -/]
theorem discreteTopology_prod (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    DiscreteTopology ↥(H₁.prod H₂) ↔ DiscreteTopology H₁ ∧ DiscreteTopology H₂ := by
  rw [(prodContinuousMulEquiv H₁ H₂).toHomeomorph.discreteTopology_iff]
  refine ⟨fun _ ↦ ⟨discreteTopology_iff_forall_isOpen.mpr fun U ↦ ?_,
    discreteTopology_iff_forall_isOpen.mpr fun V ↦ ?_⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · have hU : U = (fun x : H₁ ↦ (x, (1 : H₂))) ⁻¹' (U ×ˢ Set.univ) := by ext; simp
    rw [hU]
    exact (isOpen_discrete _).preimage (continuous_id.prodMk continuous_const)
  · have hV : V = (fun y : H₂ ↦ ((1 : H₁), y)) ⁻¹' (Set.univ ×ˢ V) := by ext; simp
    rw [hV]
    exact (isOpen_discrete _).preimage (continuous_const.prodMk continuous_id)

section SeparatelyContinuous
variable [SeparatelyContinuousMul G₁] [SeparatelyContinuousMul G₂]

/-- The quotient `(G₁ × G₂) ⧸ H₁.prod H₂` is compact iff both `G₁ ⧸ H₁` and `G₂ ⧸ H₂` are
compact. -/
@[to_additive (attr := simp) /-- The additive quotient `(G₁ × G₂) ⧸ H₁.prod H₂` is compact iff both
`G₁ ⧸ H₁` and `G₂ ⧸ H₂` are compact. -/]
theorem compactSpace_quotient_prod (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    CompactSpace ((G₁ × G₂) ⧸ H₁.prod H₂) ↔ CompactSpace (G₁ ⧸ H₁) ∧ CompactSpace (G₂ ⧸ H₂) := by
  rw [homeomorph_compactSpace_iff (QuotientGroup.prodHomeomorph H₁ H₂)]
  refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · have h₁ : Function.Surjective (Prod.fst : (G₁ ⧸ H₁) × (G₂ ⧸ H₂) → G₁ ⧸ H₁) :=
      fun q₁ ↦ ⟨(q₁, QuotientGroup.mk 1), rfl⟩
    exact h₁.compactSpace continuous_fst
  · have h₂ : Function.Surjective (Prod.snd : (G₁ ⧸ H₁) × (G₂ ⧸ H₂) → G₂ ⧸ H₂) :=
      fun q₂ ↦ ⟨(QuotientGroup.mk 1, q₂), rfl⟩
    exact h₂.compactSpace continuous_snd

/-- In groups with separately continuous multiplication, `H₁.prod H₂` is cocompact iff both `H₁`
and `H₂` are cocompact. -/
@[to_additive (attr := grind =) /-- In additive groups with separately continuous addition,
`H₁.prod H₂` is cocompact iff both `H₁` and `H₂` are cocompact. -/]
theorem isCocompact_prod_iff (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    (H₁.prod H₂).IsCocompact ↔ H₁.IsCocompact ∧ H₂.IsCocompact := by simp

/-- The direct product of two cocompact subgroups is cocompact. -/
@[to_additive /-- The direct product of two cocompact additive subgroups is cocompact. -/]
instance instIsCocompactProd (H₁ : Subgroup G₁) (H₂ : Subgroup G₂)
    [H₁.IsCocompact] [H₂.IsCocompact] : (H₁.prod H₂).IsCocompact :=
  (isCocompact_prod_iff H₁ H₂).mpr ⟨‹_›, ‹_›⟩

/-- In groups with separately continuous multiplication, `H₁.prod H₂` is a uniform lattice iff both
`H₁` and `H₂` are uniform lattices. -/
@[to_additive (attr := grind =) /-- In additive groups with separately continuous addition,
`H₁.prod H₂` is a uniform lattice iff both `H₁` and `H₂` are uniform lattices. -/]
theorem isUniformLattice_prod_iff (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice (H₁.prod H₂)) ↔
      (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice H₁) ∧
      (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice H₂) := by
  rw [isUniformLattice_iff, isUniformLattice_iff, isUniformLattice_iff, discreteTopology_prod,
    compactSpace_quotient_prod, and_and_and_comm]

/-- The direct product of two uniform lattices is a uniform lattice. -/
@[to_additive /-- The direct product of two additive uniform lattices is a uniform lattice. -/]
instance instIsUniformLatticeProd (H₁ : Subgroup G₁) (H₂ : Subgroup G₂)
    [(PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice H₁)]
      [(PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice H₂)] :
      (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice (H₁.prod H₂)) :=
  (isUniformLattice_prod_iff H₁ H₂).mpr ⟨‹_›, ‹_›⟩
end SeparatelyContinuous
end Prod

section CompactAmbient
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
  [CompactSpace G]

/-- In a compact `T₁` (hence compact Hausdorff) topological group `G`, a subgroup `Γ` is discrete
if and only if `Γ` is finite. -/
@[to_additive /-- In a compact `T₁` (hence compact Hausdorff) additive topological group `G`, an
additive subgroup `Γ` is discrete if and only if `Γ` is finite. -/]
theorem discreteTopology_iff_finite_of_compactSpace (Γ : Subgroup G) :
    DiscreteTopology Γ ↔ Finite Γ :=
  ⟨fun _ ↦ have : CompactSpace Γ :=
      isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_discreteTopology (U := Γ)).isCompact
    finite_of_compact_of_discrete, fun _ ↦ inferInstance⟩

/-- In a compact `T₁` (hence compact Hausdorff) topological group `G`, a subgroup `Γ` is a uniform
lattice if and only if `Γ` is finite. -/
@[to_additive /-- In a compact `T₁` (hence compact Hausdorff) additive topological group `G`, an
additive subgroup `Γ` is a uniform lattice if and only if `Γ` is finite. -/]
theorem isUniformLattice_iff_finite_of_compactSpace (Γ : Subgroup G) :
    (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice Γ) ↔ Finite Γ := by
  rw [isUniformLattice_iff_isCocompact, and_iff_left (instIsCocompactOfCompactSpace Γ),
    discreteTopology_iff_finite_of_compactSpace]
end CompactAmbient
end Subgroup

/-! ### Domain-authentic separation witnesses on `ℝ` and `Multiplicative ℝ` -/

/-- In a group `G` with separately continuous multiplication, the coset space `G ⧸ H` of any dense
subgroup `H ≤ G` carries the indiscrete topology (`⊤`). -/
@[to_additive /-- In an additive group `G` with separately continuous addition, the coset space
`G ⧸ H` of any dense additive subgroup `H ≤ G` carries the indiscrete topology (`⊤`). -/]
theorem Subgroup.indiscreteTopology_quotient_of_dense {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {H : Subgroup G} (hH : Dense (H : Set G)) :
    IndiscreteTopology (G ⧸ H) := by
  have hmem : ∀ {x y : G} {U : Set (G ⧸ H)}, IsOpen U → (x : G ⧸ H) ∈ U → (y : G ⧸ H) ∈ U := by
    intro x y U hU hx
    have hopen : IsOpen ((fun z : G ↦ y * z) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' U)) :=
      (hU.preimage QuotientGroup.continuous_mk).preimage (continuous_const_mul y)
    have hne : ((fun z : G ↦ y * z) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' U)).Nonempty :=
      ⟨y⁻¹ * x, by simpa using hx⟩
    obtain ⟨z, hzU, hzH⟩ := hH.inter_open_nonempty _ hopen hne
    have hmk : (QuotientGroup.mk (y * z) : G ⧸ H) = QuotientGroup.mk y :=
      QuotientGroup.eq.mpr (by simpa using H.inv_mem hzH)
    exact hmk ▸ hzU
  refine IndiscreteTopology.of_forall_inseparable fun q₁ q₂ ↦ ?_
  obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  exact inseparable_iff_forall_isOpen.mpr fun U hU ↦ ⟨hmem hU, hmem hU⟩

namespace AddSubgroup

/-- For every nonzero period `p : ℝ`, the cyclic subgroup `ℤ ∙ p` is cocompact in `ℝ`. -/
theorem isCocompact_zmultiples_real {p : ℝ} (hp : p ≠ 0) :
    (AddSubgroup.zmultiples p).IsCocompact := by
  rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
  · rw [← zmultiples_neg]
    have : Fact (0 < -p) := ⟨neg_pos.mpr hp_neg⟩
    exact ⟨(inferInstance : CompactSpace (AddCircle (-p)))⟩
  · have : Fact (0 < p) := ⟨hp_pos⟩
    exact ⟨(inferInstance : CompactSpace (AddCircle p))⟩

/-- For every nonzero period `p : ℝ`, the cyclic subgroup `ℤ ∙ p` is a uniform lattice in `ℝ`. -/
theorem isUniformLattice_zmultiples_real {p : ℝ} (hp : p ≠ 0) :
    (AddSubgroup.zmultiples p).IsUniformLattice where
  toIsCocompact := isCocompact_zmultiples_real hp
  discreteTopology := inferInstance

/-- The standard integer lattice `ℤ = AddSubgroup.zmultiples (1 : ℝ)` is cocompact in `ℝ`. -/
instance instIsCocompactZMultiplesOneReal : (AddSubgroup.zmultiples (1 : ℝ)).IsCocompact :=
  isCocompact_zmultiples_real one_ne_zero

/-- The integer subgroup `ℤ = AddSubgroup.zmultiples (1 : ℝ)` is a uniform lattice in `ℝ`. -/
instance instIsUniformLatticeZMultiplesOneReal :
    (AddSubgroup.zmultiples (1 : ℝ)).IsUniformLattice :=
  isUniformLattice_zmultiples_real one_ne_zero

/-- The trivial additive subgroup `⊥ : AddSubgroup ℝ` is not cocompact in `ℝ`. -/
theorem not_isCocompact_bot_real : ¬ (⊥ : AddSubgroup ℝ).IsCocompact :=
  not_isCocompact_bot_of_not_compactSpace (not_compactSpace_iff.mpr inferInstance)

/-- The trivial additive subgroup `⊥ : AddSubgroup ℝ` is not a uniform lattice in `ℝ`. -/
theorem not_isUniformLattice_bot_real : ¬ (⊥ : AddSubgroup ℝ).IsUniformLattice := fun h ↦
  not_isCocompact_bot_real h.toIsCocompact

/-- The rational subgroup `ℚ = (Rat.castHom ℝ).toAddMonoidHom.range` is dense in `ℝ`. -/
theorem dense_range_ratCast_real :
    Dense (((Rat.castHom ℝ).toAddMonoidHom.range : AddSubgroup ℝ) : Set ℝ) :=
  Rat.denseRange_cast

/-- The quotient `ℝ ⧸ ℚ` carries the indiscrete topology (`⊤`). -/
instance instIndiscreteTopologyQuotientRangeRatCastReal :
    IndiscreteTopology (ℝ ⧸ ((Rat.castHom ℝ).toAddMonoidHom.range : AddSubgroup ℝ)) :=
  AddSubgroup.indiscreteTopology_quotient_of_dense dense_range_ratCast_real

/-- The rational subgroup `ℚ ≤ ℝ` (`(Rat.castHom ℝ).toAddMonoidHom.range`) is cocompact in `ℝ`, as
it contains `ℤ = AddSubgroup.zmultiples (1 : ℝ)`. -/
instance instIsCocompactRangeRatCastReal :
    ((Rat.castHom ℝ).toAddMonoidHom.range : AddSubgroup ℝ).IsCocompact := by
  refine IsCocompact.mono (H := AddSubgroup.zmultiples (1 : ℝ)) ?_
  exact zmultiples_le.mpr ⟨1, map_one (Rat.castHom ℝ)⟩

/-- The rational subgroup `ℚ ≤ ℝ` is not discrete in `ℝ`: any discrete additive subgroup of `ℝ` is
closed, whereas `ℚ` is dense in `ℝ` and misses `√2`. -/
theorem not_discreteTopology_range_ratCast_real :
    ¬ DiscreteTopology ((Rat.castHom ℝ).toAddMonoidHom.range : AddSubgroup ℝ) := fun _ ↦ by
  let Q : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range
  have huniv : (Q : Set ℝ) = Set.univ :=
    (AddSubgroup.isClosed_of_discreteTopology (U := Q)).closure_eq ▸
      dense_range_ratCast_real.closure_eq
  exact irrational_sqrt_two (show Real.sqrt 2 ∈ (Q : Set ℝ) from huniv ▸ Set.mem_univ _)

/-- The rational subgroup `ℚ ≤ ℝ` is not a uniform lattice in `ℝ`. -/
theorem not_isUniformLattice_range_ratCast_real :
    ¬ ((Rat.castHom ℝ).toAddMonoidHom.range : AddSubgroup ℝ).IsUniformLattice := fun h ↦
  not_discreteTopology_range_ratCast_real h.discreteTopology

/-- Non-vacuity witness: `ℝ` admits an additive uniform lattice (`ℤ`). -/
theorem exists_isUniformLattice_real : ∃ Γ : AddSubgroup ℝ, Γ.IsUniformLattice :=
  ⟨AddSubgroup.zmultiples (1 : ℝ), inferInstance⟩

/-- Separation witness: `ℝ` admits a discrete additive subgroup (`{0}`) that is not cocompact. -/
theorem exists_discrete_not_isCocompact_real :
    ∃ Γ : AddSubgroup ℝ, DiscreteTopology Γ ∧ ¬ Γ.IsCocompact :=
  ⟨⊥, inferInstance, not_isCocompact_bot_real⟩

/-- Separation witness: `ℝ` admits a cocompact additive subgroup (`ℚ`) that is not discrete. -/
theorem exists_isCocompact_not_discrete_real :
    ∃ Γ : AddSubgroup ℝ, Γ.IsCocompact ∧ ¬ DiscreteTopology Γ :=
  ⟨(Rat.castHom ℝ).toAddMonoidHom.range, inferInstance, not_discreteTopology_range_ratCast_real⟩
end AddSubgroup

namespace Subgroup

private def toSubgroupHomeomorph {A : Type*} [AddGroup A] [TopologicalSpace A]
    (H : AddSubgroup A) : ↥(AddSubgroup.toSubgroup H) ≃ₜ H where
  toFun x := ⟨Multiplicative.toAdd x.val, x.property⟩
  invFun y := ⟨Multiplicative.ofAdd y.val, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_toAdd.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_ofAdd.comp continuous_subtypeVal).subtype_mk _

private def quotientToSubgroupHomeomorph {A : Type*} [AddGroup A] [TopologicalSpace A]
    (H : AddSubgroup A) : Multiplicative A ⧸ AddSubgroup.toSubgroup H ≃ₜ A ⧸ H :=
  Homeomorph.Quotient.congr ⟨Multiplicative.toAdd, continuous_toAdd, continuous_ofAdd⟩ fun x y ↦ by
    rw [QuotientGroup.leftRel_apply, QuotientAddGroup.leftRel_apply]
    rfl

/-- Non-vacuity witness: `Multiplicative ℝ` admits a uniform lattice (the image of `ℤ ≤ ℝ`). -/
theorem exists_isUniformLattice_multiplicative_real :
    ∃ Γ : Subgroup (Multiplicative ℝ), (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice Γ)
      := by
  let H : AddSubgroup ℝ := AddSubgroup.zmultiples (1 : ℝ)
  refine ⟨AddSubgroup.toSubgroup H, ?_⟩
  rw [isUniformLattice_iff, (toSubgroupHomeomorph H).discreteTopology_iff,
    homeomorph_compactSpace_iff (quotientToSubgroupHomeomorph H)]
  exact ⟨inferInstance, inferInstance⟩

/-- Separation witness on `Multiplicative ℝ`: `{1}` is discrete and not cocompact. -/
theorem exists_discrete_not_isCocompact_multiplicative_real :
    ∃ Γ : Subgroup (Multiplicative ℝ), DiscreteTopology Γ ∧ ¬ Γ.IsCocompact := by
  refine ⟨⊥, inferInstance, not_isCocompact_bot_of_not_compactSpace ?_⟩
  have hhomeo : Multiplicative ℝ ≃ₜ ℝ := ⟨Multiplicative.toAdd, continuous_toAdd, continuous_ofAdd⟩
  exact fun hc ↦ (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ))
    ((homeomorph_compactSpace_iff hhomeo).mp hc)

/-- Separation witness on `Multiplicative ℝ`: the multiplicative copy of `ℚ ≤ ℝ` is cocompact and
not discrete. -/
theorem exists_isCocompact_not_discrete_multiplicative_real :
    ∃ Γ : Subgroup (Multiplicative ℝ), Γ.IsCocompact ∧ ¬ DiscreteTopology Γ := by
  let Q : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range
  refine ⟨AddSubgroup.toSubgroup Q, ?_, (toSubgroupHomeomorph Q).discreteTopology_iff.not.mpr
    AddSubgroup.not_discreteTopology_range_ratCast_real⟩
  exact ⟨(homeomorph_compactSpace_iff (quotientToSubgroupHomeomorph Q)).mpr inferInstance⟩
end Subgroup
