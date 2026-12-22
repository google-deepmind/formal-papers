module

public import PaperLib.GroupTheory.Automorphism.SubgroupExtension
public import PaperLib.NumberTheory.TwoPowerCyclotomic.GroupRingUnit
public import Mathlib.GroupTheory.Sylow

import PaperLib.Algebra.MonoidAlgebra.ClassTrace
import Mathlib.GroupTheory.SpecificGroups.Alternating
import TauCeti.Algebra.MonoidAlgebra.CyclicTwo

/-!
# Class-Preserving Automorphisms, Normalized Group Bases, and Zassenhaus Factorizations

This module develops the group-theoretic and integral group-ring foundations for class-preserving
automorphisms, cyclic-by-abelian groups, normalized group bases, the Zassenhaus conjectures
`(ZC1)`–`(ZC3)`, central ring automorphisms, and Zassenhaus factorizations of automorphisms of
`MonoidAlgebra ℤ G`:

1. **Class-preserving automorphisms and Sylow normalization**: specializes
   `MulAut.typePreservingSubgroup` and `MulAut.OutAut.typePreservingSubgroup` to
   `ConjClasses.mk: G → ConjClasses G` (`MulAut.classPreservingSubgroup`,
   `MulAut.OutAut.classPreservingSubgroup`), characterizes collapse `Out_c(G) = 1` to inner
   automorphisms, proves triviality on `G ⧸ _root_.commutator G` and `Abelianization G`, and proves
   Sylow normalization up to inner conjugation for finite groups.
2. **Cyclic-by-abelian groups**: defines `Group.IsCyclicByAbelian G` for any group `G` and proves
   `Group.IsCyclicByAbelian G ↔ IsCyclic (_root_.commutator G)`, isomorphism invariance, subgroup
   and quotient closure, and concrete examples on `Equiv.Perm (Fin 3)` and
   `Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)`.
3. **Augmentation-preserving automorphisms, normalized group bases, and `(ZC1)`–`(ZC3)`**: defines
   `MonoidAlgebra.IsAugmentationPreserving`, `MonoidAlgebra.canonicalGroupBasis G`,
   `MonoidAlgebra.IsGroupBasis G Y`, `MonoidAlgebra.imageGroupBasis α`, the injective embeddings
   `MonoidAlgebra.intToRatRingHom G` / `MonoidAlgebra.intToRatUnitsHom G`, equal-order rational
   conjugacy, and `MonoidAlgebra.SatisfiesZC1`–`SatisfiesZC3`, proving `(ZC3) → (ZC2)`,
   `(ZC3) → (ZC1)`, and group-basis refutation criteria.
4. **Central ring automorphisms, quotient descent, and Zassenhaus factorizations**: defines
   `RingEquiv.IsCentral`, `RingEquiv.conj`, and `MonoidAlgebra.HasZassenhausFactorization`, proves
   `(mapDomainRingEquiv ℤ τ).IsCentral ↔ τ ∈ MulAut.classPreservingSubgroup G` on finite groups,
   proves quotient descent `MonoidAlgebra.isCentral_quotientAut`, proves rational conjugacy of
   `imageGroupBasis α` into `G` yields `HasZassenhausFactorization α`, and proves `SatisfiesZC3`
   on `Multiplicative (ZMod 2)` and `Multiplicative (ZMod 4)`.

## Main declarations

- `MulAut.classPreservingSubgroup`, `MulAut.OutAut.classPreservingSubgroup`,
  `MulAut.innerAut_le_classPreservingSubgroup`, `MulAut.classPreservingSubgroup_eq_innerAut_iff`,
  `MulAut.mapQuotient_commutator_eq_one_of_mem_classPreservingSubgroup`,
  `MulAut.abelianizationCongr_eq_one_of_mem_classPreservingSubgroup`,
  `MulAut.exists_conj_mul_map_sylow_eq`,
  `MulAut.exists_conj_mul_mem_classPreservingSubgroup_and_map_sylow_eq`.
- `Group.IsCyclicByAbelian`, `Group.isCyclicByAbelian_iff_isCyclic_commutator`,
  `MulEquiv.isCyclicByAbelian_iff`, `Group.isCyclicByAbelian_perm_fin_three`,
  `Group.not_isCyclicByAbelian_prod_perm_fin_three`.
- `MonoidAlgebra.IsAugmentationPreserving`, `MonoidAlgebra.canonicalGroupBasis`,
  `MonoidAlgebra.canonicalGroupBasisMulEquiv`, `MonoidAlgebra.IsGroupBasis`,
  `MonoidAlgebra.isGroupBasis_canonicalGroupBasis`, `MonoidAlgebra.imageGroupBasis`,
  `MonoidAlgebra.imageGroupBasisMulEquiv`, `MonoidAlgebra.isGroupBasis_imageGroupBasis`,
  `MonoidAlgebra.intToRatRingHom`, `MonoidAlgebra.intToRatUnitsHom`,
  `MonoidAlgebra.ratGroupSubgroup`, `MonoidAlgebra.forall_exists_conj_eq_toHomUnits_iff_map_eq`,
  `MonoidAlgebra.SatisfiesZC1`, `MonoidAlgebra.SatisfiesZC2`, `MonoidAlgebra.SatisfiesZC3`,
  `MonoidAlgebra.SatisfiesZC3.satisfiesZC2`, `MonoidAlgebra.SatisfiesZC3.satisfiesZC1`,
  `MonoidAlgebra.not_satisfiesZC2_of_isGroupBasis`,
  `MonoidAlgebra.not_satisfiesZC3_of_isGroupBasis`.
- `RingEquiv.IsCentral`, `RingEquiv.conj`, `RingEquiv.isCentral_conj`,
  `MonoidAlgebra.HasZassenhausFactorization`,
  `MonoidAlgebra.hasZassenhausFactorization_iff_exists_trans`,
  `MonoidAlgebra.isCentral_mapDomainRingEquiv_iff`, `MonoidAlgebra.isCentral_quotientAut`,
  `MonoidAlgebra.hasZassenhausFactorization_of_imageGroupBasis_conj_le`,
  `MonoidAlgebra.satisfiesZC3_multiplicative_zmod_two`,
  `MonoidAlgebra.satisfiesZC3_multiplicative_zmod_four`.

## Source correspondence

- module overview.
-
  `MulAut.isConjInvariant_conjClassesMk`, `MulAut.classPreservingSubgroup`,
  `MulAut.classPreservingSubgroup_def`, `MulAut.mem_classPreservingSubgroup_iff`,
  `MulAut.innerAut_le_classPreservingSubgroup`, `MulAut.OutAut.classPreservingSubgroup`,
  `MulAut.OutAut.classPreservingSubgroup_def`,
  `MulAut.OutAut.mk_mem_classPreservingSubgroup_iff`,
  `MulAut.OutAut.outAutMk_mem_classPreservingSubgroup_iff`,
  `MulAut.classPreservingSubgroup_eq_innerAut_iff`,
  `MulAut.classPreservingSubgroup_eq_innerAut_iff_forall`,
  `MulAut.mapQuotient_commutator_eq_one_of_mem_classPreservingSubgroup`,
  `MulAut.abelianizationCongr_eq_one_of_mem_classPreservingSubgroup`,
  `MulAut.exists_conj_mul_map_sylow_eq`,
  `MulAut.exists_conj_mul_mem_classPreservingSubgroup_and_map_sylow_eq`,
  `Group.IsCyclicByAbelian`, `Group.isCyclicByAbelian_def`.
-
  `Group.isCyclicByAbelian_iff_isCyclic_commutator`, `MulEquiv.isCyclicByAbelian_iff`,
  `Group.isCyclicByAbelian_subgroup`, `Group.isCyclicByAbelian_quotient`.
-
  `MonoidAlgebra.IsAugmentationPreserving`, `MonoidAlgebra.canonicalGroupBasis`,
  `MonoidAlgebra.canonicalGroupBasisMulEquiv`,
  `MonoidAlgebra.canonicalGroupBasis_le_normalizedUnits`, `MonoidAlgebra.IsGroupBasis`,
  `MonoidAlgebra.imageGroupBasis`, `MonoidAlgebra.imageGroupBasisMulEquiv`,
  `MonoidAlgebra.intToRatRingHom`, `MonoidAlgebra.intToRatUnitsHom`,
  `MonoidAlgebra.ratGroupSubgroup`, `MonoidAlgebra.SatisfiesZC1`, `MonoidAlgebra.SatisfiesZC2`,
  `MonoidAlgebra.SatisfiesZC3`.
-
  `MonoidAlgebra.of_toHomUnits_injective`, `MonoidAlgebra.of_int_toHomUnits_injective`,
  `MonoidAlgebra.of_rat_toHomUnits_injective`, `MonoidAlgebra.isGroupBasis_canonicalGroupBasis`,
  `MonoidAlgebra.isGroupBasis_imageGroupBasis`, `MonoidAlgebra.intToRatRingHom_injective`,
  `MonoidAlgebra.intToRatUnitsHom_injective`,
  `MonoidAlgebra.forall_exists_conj_eq_toHomUnits_iff_map_le`,
  `MonoidAlgebra.forall_exists_conj_eq_toHomUnits_iff_map_eq`,
  `MonoidAlgebra.SatisfiesZC3.satisfiesZC2`, `MonoidAlgebra.SatisfiesZC3.satisfiesZC1`,
  `MonoidAlgebra.not_satisfiesZC2_of_isGroupBasis`,
  `MonoidAlgebra.not_satisfiesZC3_of_isGroupBasis`.
-
  `RingEquiv.IsCentral`, `RingEquiv.conj`, `RingEquiv.isCentral_conj`,
  `MonoidAlgebra.HasZassenhausFactorization`,
  `MonoidAlgebra.hasZassenhausFactorization_iff_exists_trans`,
  `MonoidAlgebra.isCentral_mapDomainRingEquiv_iff`,
  `MonoidAlgebra.isAugmentationPreserving_of_isCentral`,
  `MonoidAlgebra.HasZassenhausFactorization.isAugmentationPreserving`.
- `MonoidAlgebra.isCentral_quotientAut`.
-
  `MonoidAlgebra.hasZassenhausFactorization_of_imageGroupBasis_conj_le`,
  `MonoidAlgebra.not_satisfiesZC2_of_not_hasZassenhausFactorization`,
  `MonoidAlgebra.not_satisfiesZC3_of_not_hasZassenhausFactorization`.
-
  `Group.isCyclicByAbelian_perm_fin_three`, `Group.not_isCyclicByAbelian_prod_perm_fin_three`,
  `MonoidAlgebra.satisfiesZC3_of_normalizedUnits_eq_canonicalGroupBasis`,
  `MonoidAlgebra.satisfiesZC3_multiplicative_zmod_two`,
  `MonoidAlgebra.satisfiesZC2_multiplicative_zmod_two`,
  `MonoidAlgebra.satisfiesZC1_multiplicative_zmod_two`,
  `MonoidAlgebra.satisfiesZC3_multiplicative_zmod_four`,
  `MonoidAlgebra.satisfiesZC2_multiplicative_zmod_four`,
  `MonoidAlgebra.satisfiesZC1_multiplicative_zmod_four`,
  `MulAut.exists_nontrivial_mem_classPreservingSubgroup`,
  `MulAut.inv_notMem_classPreservingSubgroup_zmod_four`,
  `MonoidAlgebra.not_isAugmentationPreserving_cyclicTwoSignEquiv`.

## References

* Brecht F. Verbeken, *Cyclic-by-abelian counterexamples to the second and third Zassenhaus
  conjectures*, arXiv:2608.03254 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement Pointwise

/-! ### 1. Class-Preserving Automorphisms and Sylow Normalization -/

namespace MulAut

section ClassPreserving

/-- The conjugacy-class projection `ConjClasses.mk : G → ConjClasses G` is conjugation-invariant. -/
theorem isConjInvariant_conjClassesMk (G : Type*) [Group G] :
    IsConjInvariant (ConjClasses.mk : G → ConjClasses G) := by
  rw [isConjInvariant_iff]
  exact fun g x ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, rfl⟩).symm

/-- Subgroup `Aut_c(G)` of class-preserving automorphisms sending every `x : G` to a conjugate. -/
def classPreservingSubgroup (G : Type*) [Group G] : Subgroup (MulAut G) :=
  typePreservingSubgroup (ConjClasses.mk : G → ConjClasses G)

theorem classPreservingSubgroup_def (G : Type*) [Group G] :
    classPreservingSubgroup G = typePreservingSubgroup (ConjClasses.mk : G → ConjClasses G) := by
  rfl

@[grind =] theorem mem_classPreservingSubgroup_iff {G : Type*} [Group G] {φ : MulAut G} :
    φ ∈ classPreservingSubgroup G ↔ ∀ x : G, IsConj (φ x) x := by
  rw [classPreservingSubgroup_def, mem_typePreservingSubgroup_iff]
  exact forall_congr' fun _ ↦ ConjClasses.mk_eq_mk_iff_isConj

/-- Every inner automorphism of `G` belongs to `MulAut.classPreservingSubgroup G`. -/
theorem innerAut_le_classPreservingSubgroup (G : Type*) [Group G] :
    MulAut.innerAut G ≤ classPreservingSubgroup G := by
  rw [classPreservingSubgroup_def]
  exact innerAut_le_typePreservingSubgroup (isConjInvariant_conjClassesMk G)

/-- Conjugation `MulAut.conj g` belongs to `MulAut.classPreservingSubgroup G` for every `g : G`. -/
theorem conj_mem_classPreservingSubgroup {G : Type*} [Group G] (g : G) :
    MulAut.conj g ∈ classPreservingSubgroup G :=
  innerAut_le_classPreservingSubgroup G ⟨g, rfl⟩

/-- Left-multiplying by `MulAut.conj g` preserves membership in `MulAut.classPreservingSubgroup G`.
-/
theorem conj_mul_mem_classPreservingSubgroup_iff {G : Type*} [Group G] (g : G)
    {φ : MulAut G} :
    MulAut.conj g * φ ∈ classPreservingSubgroup G ↔ φ ∈ classPreservingSubgroup G :=
  (classPreservingSubgroup G).mul_mem_cancel_left (conj_mem_classPreservingSubgroup g)

/-- `MulAut.classPreservingSubgroup G` is a normal subgroup of `MulAut G`. -/
instance instNormalClassPreservingSubgroup (G : Type*) [Group G] :
    (classPreservingSubgroup G).Normal where
  conj_mem φ hφ ψ := by
    rw [mem_classPreservingSubgroup_iff] at hφ ⊢; intro x
    obtain ⟨c, hc⟩ := isConj_iff.mp (hφ (ψ⁻¹ x))
    refine isConj_iff.mpr ⟨ψ c, ?_⟩
    change ψ c * ψ (φ (ψ⁻¹ x)) * (ψ c)⁻¹ = x
    rw [← map_inv, ← map_mul, ← map_mul, hc, MulAut.apply_inv_self]

/-- For a commutative group `A`, `MulAut.classPreservingSubgroup A` is trivial (`⊥`). -/
@[simp] theorem classPreservingSubgroup_eq_bot_of_commGroup (A : Type*) [CommGroup A] :
    classPreservingSubgroup A = ⊥ := by
  rw [eq_bot_iff]; intro φ hφ; rw [Subgroup.mem_bot]; ext x
  obtain ⟨c, hc⟩ := isConj_iff.mp (mem_classPreservingSubgroup_iff.mp hφ x)
  rwa [mul_comm c (φ x), mul_inv_cancel_right] at hc

namespace OutAut

/-- Subgroup `Out_c(G)` of class-preserving outer automorphisms of `G`. -/
def classPreservingSubgroup (G : Type*) [Group G] : Subgroup (MulAut.OutAut G) :=
  typePreservingSubgroup (ConjClasses.mk : G → ConjClasses G)

theorem classPreservingSubgroup_def (G : Type*) [Group G] :
    classPreservingSubgroup G = typePreservingSubgroup (ConjClasses.mk : G → ConjClasses G) := by
  rfl

/-- `OutAut.classPreservingSubgroup G` is the image of `MulAut.classPreservingSubgroup G` under
`MulAut.outAutMk G`. -/
theorem classPreservingSubgroup_eq_map (G : Type*) [Group G] :
    classPreservingSubgroup G = (MulAut.classPreservingSubgroup G).map (MulAut.outAutMk G) := by
  rw [classPreservingSubgroup_def, typePreservingSubgroup_def, MulAut.classPreservingSubgroup_def]

@[grind =] theorem mk_mem_classPreservingSubgroup_iff {G : Type*} [Group G] {φ : MulAut G} :
    (QuotientGroup.mk φ : MulAut.OutAut G) ∈ classPreservingSubgroup G ↔
      ∀ x : G, IsConj (φ x) x := by
  rw [classPreservingSubgroup_def,
    mk_mem_typePreservingSubgroup_iff (isConjInvariant_conjClassesMk G)]
  exact forall_congr' fun _ ↦ ConjClasses.mk_eq_mk_iff_isConj

@[grind =] theorem outAutMk_mem_classPreservingSubgroup_iff {G : Type*} [Group G] {φ : MulAut G} :
    MulAut.outAutMk G φ ∈ classPreservingSubgroup G ↔ ∀ x : G, IsConj (φ x) x := by
  rw [MulAut.outAutMk_apply, mk_mem_classPreservingSubgroup_iff]

/-- `Out_c(G) = ⊥` if and only if every class-preserving automorphism of `G` is inner. -/
theorem classPreservingSubgroup_eq_bot_iff {G : Type*} [Group G] :
    classPreservingSubgroup G = ⊥ ↔
      ∀ φ ∈ MulAut.classPreservingSubgroup G, φ ∈ MulAut.innerAut G := by
  rw [classPreservingSubgroup_eq_map, Subgroup.map_eq_bot_iff, MulAut.ker_outAutMk]
  exact ⟨fun h φ hφ ↦ h hφ, fun h φ hφ ↦ h φ hφ⟩

end OutAut

/-- `Aut_c(G)` coincides with `MulAut.innerAut G` if and only if `Out_c(G) = ⊥`. -/
theorem classPreservingSubgroup_eq_innerAut_iff {G : Type*} [Group G] :
    classPreservingSubgroup G = MulAut.innerAut G ↔ OutAut.classPreservingSubgroup G = ⊥ := by
  rw [OutAut.classPreservingSubgroup_eq_bot_iff]
  exact ⟨fun h φ hφ ↦ h ▸ hφ,
    fun h ↦ le_antisymm (fun φ hφ ↦ h φ hφ) (innerAut_le_classPreservingSubgroup G)⟩

/-- `Aut_c(G)` coincides with `MulAut.innerAut G` iff every class-preserving automorphism is inner.
-/
theorem classPreservingSubgroup_eq_innerAut_iff_forall {G : Type*} [Group G] :
    classPreservingSubgroup G = MulAut.innerAut G ↔
      ∀ φ ∈ classPreservingSubgroup G, φ ∈ MulAut.innerAut G :=
  classPreservingSubgroup_eq_innerAut_iff.trans OutAut.classPreservingSubgroup_eq_bot_iff

section AbelianizationAndSylow

variable {G : Type*} [Group G]

/-- For `φ ∈ MulAut.classPreservingSubgroup G` and `x : G`, `x⁻¹ * φ x ∈ _root_.commutator G`. -/
theorem inv_mul_mem_commutator_of_mem_classPreservingSubgroup
    {φ : MulAut G} (hφ : φ ∈ classPreservingSubgroup G) (x : G) :
    x⁻¹ * φ x ∈ _root_.commutator G := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (mem_classPreservingSubgroup_iff.mp hφ x).symm
  have hcomm : x⁻¹ * φ x = ⁅x⁻¹, c⁆ := by rw [← hc, commutatorElement_def]; group
  rw [hcomm, _root_.commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Every class-preserving automorphism fixes every coset in `G ⧸ _root_.commutator G`. -/
theorem quotient_commutator_mk_eq_of_mem_classPreservingSubgroup
    {φ : MulAut G} (hφ : φ ∈ classPreservingSubgroup G) (x : G) :
    (φ x : G ⧸ _root_.commutator G) = (x : G ⧸ _root_.commutator G) :=
  eq_comm.mp <| QuotientGroup.eq.mpr
    (inv_mul_mem_commutator_of_mem_classPreservingSubgroup hφ x)

/-- Every class-preserving automorphism induces `1` on `G ⧸ _root_.commutator G`. -/
theorem mapQuotient_commutator_eq_one_of_mem_classPreservingSubgroup
    {φ : MulAut G} (hφ : φ ∈ classPreservingSubgroup G) :
    MulAut.mapQuotient (_root_.commutator G) φ = 1 :=
  MonoidHom.mem_ker.mp <| (MulAut.mem_ker_mapQuotient_iff_inv_mul_mem (_root_.commutator G) φ).mpr
    (inv_mul_mem_commutator_of_mem_classPreservingSubgroup hφ)

variable (G) in
/-- `MulAut.classPreservingSubgroup G` lies in `(MulAut.mapQuotient (_root_.commutator G)).ker`. -/
theorem classPreservingSubgroup_le_ker_mapQuotient_commutator :
    classPreservingSubgroup G ≤ (MulAut.mapQuotient (_root_.commutator G)).ker :=
  fun _ hφ ↦ mapQuotient_commutator_eq_one_of_mem_classPreservingSubgroup hφ

/-- Every class-preserving automorphism induces `1` on `Abelianization G`. -/
theorem abelianizationCongr_eq_one_of_mem_classPreservingSubgroup
    {φ : MulAut G} (hφ : φ ∈ classPreservingSubgroup G) :
    φ.abelianizationCongr = 1 := by
  apply MulEquiv.toMonoidHom_injective; apply Group.Abelianization.hom_ext; ext x
  obtain ⟨c, hc⟩ := isConj_iff.mp (mem_classPreservingSubgroup_iff.mp hφ x).symm
  simp [← hc, mul_comm (Group.Abelianization.of c) (Group.Abelianization.of x)]

variable (G) in
/-- `MulAut.classPreservingSubgroup G` lies in `(MulAut.abelianizationHom G).ker`. -/
theorem classPreservingSubgroup_le_ker_abelianizationHom :
    classPreservingSubgroup G ≤ (MulAut.abelianizationHom G).ker := fun φ hφ ↦ by
  rw [MonoidHom.mem_ker, MulAut.abelianizationHom_apply]
  exact abelianizationCongr_eq_one_of_mem_classPreservingSubgroup hφ

variable (G) in
/-- `OutAut.classPreservingSubgroup G` acts trivially on `Abelianization G`. -/
theorem OutAut.classPreservingSubgroup_le_ker_toAbelianizationAut :
    OutAut.classPreservingSubgroup G ≤ (OutAut.toAbelianizationAut G).ker := by
  rintro q hq; rcases QuotientGroup.mk_surjective q with ⟨φ, rfl⟩
  rw [OutAut.mk_mem_classPreservingSubgroup_iff] at hq
  rw [MonoidHom.mem_ker, OutAut.toAbelianizationAut_mk]
  exact abelianizationCongr_eq_one_of_mem_classPreservingSubgroup
    (mem_classPreservingSubgroup_iff.mpr hq)

/-- **Sylow normalization up to inner conjugation**: for any finite group `G`, prime `p`,
`P : Sylow p G`, and `φ : MulAut G`, some `MulAut.conj g * φ` maps `P` onto `P`. -/
theorem exists_conj_mul_map_sylow_eq [Finite G] (p : ℕ) [Fact p.Prime]
    (P : Sylow p G) (φ : MulAut G) :
    ∃ g : G, (P : Subgroup G).map ((MulAut.conj g * φ : MulAut G) : G →* G) = P := by
  have : Finite (Sylow p G) :=
    Finite.of_injective (fun Q : Sylow p G ↦ (Q : Set G)) SetLike.coe_injective
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (φ • P) P
  have hsub : ↑(g • (φ • P)) = (P : Subgroup G) := congrArg Sylow.toSubgroup hg
  rw [Sylow.smul_def, ← mul_smul, Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def] at hsub
  exact ⟨g, hsub⟩

/-- **Class-preserving Sylow normalization**: if `φ ∈ MulAut.classPreservingSubgroup G` on a finite
group `G`, some `MulAut.conj g * φ ∈ classPreservingSubgroup G` maps `P : Sylow p G` onto `P`. -/
theorem exists_conj_mul_mem_classPreservingSubgroup_and_map_sylow_eq [Finite G] (p : ℕ)
    [Fact p.Prime] (P : Sylow p G) {φ : MulAut G} (hφ : φ ∈ classPreservingSubgroup G) :
    ∃ g : G, MulAut.conj g * φ ∈ classPreservingSubgroup G ∧
      (P : Subgroup G).map ((MulAut.conj g * φ : MulAut G) : G →* G) = P := by
  obtain ⟨g, hg⟩ := exists_conj_mul_map_sylow_eq p P φ
  exact ⟨g, (conj_mul_mem_classPreservingSubgroup_iff g).mpr hφ, hg⟩

end AbelianizationAndSylow

end ClassPreserving

end MulAut

/-! ### 2. Cyclic-by-Abelian Groups -/

namespace Group

/-- A group `G` is **cyclic-by-abelian** if it has a normal cyclic subgroup `C ◁ G` with
commutative quotient `G ⧸ C`. -/
def IsCyclicByAbelian (G : Type*) [Group G] : Prop :=
  ∃ C : Subgroup G, ∃ (_ : C.Normal), IsCyclic C ∧ ∀ x y : G ⧸ C, x * y = y * x

theorem isCyclicByAbelian_def (G : Type*) [Group G] :
    IsCyclicByAbelian G =
      (∃ C : Subgroup G, ∃ (_ : C.Normal), IsCyclic C ∧ ∀ x y : G ⧸ C, x * y = y * x) := by
  rfl

@[grind =] theorem isCyclicByAbelian_iff (G : Type*) [Group G] :
    IsCyclicByAbelian G ↔
      ∃ C : Subgroup G, ∃ (_ : C.Normal), IsCyclic C ∧ ∀ x y : G ⧸ C, x * y = y * x := by
  exact Iff.rfl

/-- **Commutator characterization of cyclic-by-abelian groups**: for any group `G` (without
finiteness assumptions), `IsCyclicByAbelian G ↔ IsCyclic (_root_.commutator G)`. -/
theorem isCyclicByAbelian_iff_isCyclic_commutator {G : Type*} [Group G] :
    IsCyclicByAbelian G ↔ IsCyclic (_root_.commutator G) := by
  rw [isCyclicByAbelian_iff]
  refine ⟨?_, fun hcyc ↦ ⟨_root_.commutator G, inferInstance, hcyc,
    isMulCommutative_iff.mp inferInstance⟩⟩
  rintro ⟨C, hN, hC, hab⟩
  have hle : _root_.commutator G ≤ C :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp (isMulCommutative_iff.mpr hab)
  exact isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hle).surjective

/-- Every commutative group is cyclic-by-abelian. -/
theorem isCyclicByAbelian_of_commGroup (G : Type*) [CommGroup G] : IsCyclicByAbelian G := by
  rw [isCyclicByAbelian_iff_isCyclic_commutator, _root_.commutator_eq_bot]; infer_instance

/-- Every cyclic group is cyclic-by-abelian. -/
theorem isCyclicByAbelian_of_isCyclic (G : Type*) [Group G] [IsCyclic G] :
    IsCyclicByAbelian G :=
  isCyclicByAbelian_iff_isCyclic_commutator.mpr inferInstance

/-- Every subgroup `H ≤ G` of a cyclic-by-abelian group `G` is cyclic-by-abelian. -/
theorem isCyclicByAbelian_subgroup {G : Type*} [Group G] (hG : IsCyclicByAbelian G)
    (H : Subgroup G) : IsCyclicByAbelian H := by
  have : IsCyclic (_root_.commutator G) := isCyclicByAbelian_iff_isCyclic_commutator.mp hG
  rw [isCyclicByAbelian_iff_isCyclic_commutator]
  have hle : (_root_.commutator H).map H.subtype ≤ _root_.commutator G := by
    rw [H.map_subtype_commutator, _root_.commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  have : IsCyclic ((_root_.commutator H).map H.subtype) :=
    isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hle).surjective
  exact isCyclic_of_surjective _
    (Subgroup.equivMapOfInjective (_root_.commutator H) H.subtype
      Subtype.val_injective).symm.surjective

/-- Every quotient `G ⧸ N` of a cyclic-by-abelian group `G` is cyclic-by-abelian. -/
theorem isCyclicByAbelian_quotient {G : Type*} [Group G] (hG : Group.IsCyclicByAbelian G)
    (N : Subgroup G) [N.Normal] : Group.IsCyclicByAbelian (G ⧸ N) := by
  have : IsCyclic (_root_.commutator G) := isCyclicByAbelian_iff_isCyclic_commutator.mp hG
  rw [isCyclicByAbelian_iff_isCyclic_commutator,
    ← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)]
  exact isCyclic_of_surjective _
    (MonoidHom.subgroupMap_surjective (QuotientGroup.mk' N) (_root_.commutator G))

end Group

/-- Group isomorphisms preserve `Group.IsCyclicByAbelian`. -/
theorem MulEquiv.isCyclicByAbelian_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsCyclicByAbelian G ↔ Group.IsCyclicByAbelian H := by
  rw [Group.isCyclicByAbelian_iff_isCyclic_commutator,
    Group.isCyclicByAbelian_iff_isCyclic_commutator]
  have hmap : (_root_.commutator G).map e.toMonoidHom = _root_.commutator H :=
    map_commutator_of_surjective e.surjective
  let eComm : _root_.commutator G ≃* _root_.commutator H :=
    (Subgroup.equivMapOfInjective (_root_.commutator G) e.toMonoidHom e.injective).trans
      (MulEquiv.subgroupCongr hmap)
  exact ⟨fun _ ↦ isCyclic_of_surjective eComm eComm.surjective,
    fun _ ↦ isCyclic_of_surjective eComm.symm eComm.symm.surjective⟩

namespace Group

/-- The symmetric group `Equiv.Perm (Fin 3)` (`S₃`) is a nonabelian cyclic-by-abelian group. -/
theorem isCyclicByAbelian_perm_fin_three : IsCyclicByAbelian (Equiv.Perm (Fin 3)) := by
  rw [isCyclicByAbelian_iff_isCyclic_commutator]
  have hcard : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have : Fact (Nat.card (alternatingGroup (Fin 3))).Prime := ⟨by rw [hcard]; decide⟩
  have : IsCyclic (alternatingGroup (Fin 3)) := isCyclic_of_prime_card rfl
  have hle : _root_.commutator (Equiv.Perm (Fin 3)) ≤ alternatingGroup (Fin 3) := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    rintro σ - τ -; rw [Equiv.Perm.mem_alternatingGroup, map_commutatorElement]
    exact Commute.commutator_eq (Commute.all _ _)
  exact isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hle).surjective

private lemma sign_eq_one_pow_three_perm_fin_three (σ : Equiv.Perm (Fin 3))
    (hσ : Equiv.Perm.sign σ = 1) : σ ^ 3 = 1 := by revert σ hσ; decide

/-- The direct product `Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)` is not cyclic-by-abelian. -/
theorem not_isCyclicByAbelian_prod_perm_fin_three :
    ¬ IsCyclicByAbelian (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) := by
  rw [isCyclicByAbelian_iff_isCyclic_commutator]
  rintro ⟨γ, hγ⟩
  have hfst_le :
      _root_.commutator (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) ≤
        (Equiv.Perm.sign.comp (MonoidHom.fst (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)))).ker := by
    rw [_root_.commutator_def, Subgroup.commutator_le]; rintro p - q -
    rw [MonoidHom.mem_ker, map_commutatorElement]; exact Commute.commutator_eq (Commute.all _ _)
  have hsnd_le :
      _root_.commutator (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) ≤
        (Equiv.Perm.sign.comp (MonoidHom.snd (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)))).ker := by
    rw [_root_.commutator_def, Subgroup.commutator_le]; rintro p - q -
    rw [MonoidHom.mem_ker, map_commutatorElement]; exact Commute.commutator_eq (Commute.all _ _)
  have hγ3 : γ ^ 3 = 1 := Subtype.ext <| Prod.ext
    (sign_eq_one_pow_three_perm_fin_three γ.val.1 (hfst_le γ.property))
    (sign_eq_one_pow_three_perm_fin_three γ.val.2 (hsnd_le γ.property))
  have hthree (z : _root_.commutator (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3))) :
      z = 1 ∨ z = γ ∨ z = γ ^ 2 := by
    obtain ⟨n, hn⟩ := hγ z; dsimp only at hn; subst hn
    have hdiv : γ ^ n = γ ^ (n % 3) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod n 3]
      rw [zpow_add, zpow_mul, zpow_ofNat, hγ3, one_zpow, one_mul]
    rw [hdiv]
    have h0 : 0 ≤ n % 3 := Int.emod_nonneg n (by decide)
    have hlt : n % 3 < 3 := Int.emod_lt_of_pos n (by decide)
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> rw [h]
    · left; simp
    · right; left; simp
    · right; right; rfl
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let c : Equiv.Perm (Fin 3) := ⁅s01, s12⁆
  have hc_ne1 : c ≠ 1 := by decide
  have hc2_ne1 : c ^ 2 ≠ 1 := by decide
  have hc2_nec : c ^ 2 ≠ c := by decide
  have hmemL : (c, (1 : Equiv.Perm (Fin 3))) ∈
      _root_.commutator (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) := by
    have hcomm : (c, (1 : Equiv.Perm (Fin 3))) =
        ⁅(s01, (1 : Equiv.Perm (Fin 3))), (s12, (1 : Equiv.Perm (Fin 3)))⁆ :=
      Prod.ext rfl (by simp [commutatorElement_def])
    rw [hcomm, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hmemR : ((1 : Equiv.Perm (Fin 3)), c) ∈
      _root_.commutator (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) := by
    have hcomm : ((1 : Equiv.Perm (Fin 3)), c) =
        ⁅((1 : Equiv.Perm (Fin 3)), s01), ((1 : Equiv.Perm (Fin 3)), s12)⁆ :=
      Prod.ext (by simp [commutatorElement_def]) rfl
    rw [hcomm, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  let u₁ : _root_.commutator (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) := ⟨(c, 1), hmemL⟩
  let u₂ : _root_.commutator (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) := u₁ ^ 2
  let u₃ : _root_.commutator (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) := ⟨(1, c), hmemR⟩
  have hu₁_ne1 : u₁ ≠ 1 := fun h ↦ hc_ne1 (congrArg (Prod.fst ∘ Subtype.val) h)
  have hu₂_ne1 : u₂ ≠ 1 := fun h ↦ hc2_ne1 (congrArg (Prod.fst ∘ Subtype.val) h)
  have hu₃_ne1 : u₃ ≠ 1 := fun h ↦ hc_ne1 (congrArg (Prod.snd ∘ Subtype.val) h)
  have hu₂_ne_u₁ : u₂ ≠ u₁ := fun h ↦ hc2_nec (congrArg (Prod.fst ∘ Subtype.val) h)
  have hu₃_ne_u₁ : u₃ ≠ u₁ := fun h ↦ hc_ne1 (congrArg (Prod.fst ∘ Subtype.val) h).symm
  have hu₃_ne_u₂ : u₃ ≠ u₂ := fun h ↦ hc2_ne1 (congrArg (Prod.fst ∘ Subtype.val) h).symm
  rcases hthree u₁ with h1 | h1 | h1
  · exact hu₁_ne1 h1
  · subst h1; rcases hthree u₃ with h3 | h3 | h3
    · exact hu₃_ne1 h3
    · exact hu₃_ne_u₁ h3
    · exact hu₃_ne_u₂ h3
  · rcases hthree u₂ with h2 | h2 | h2
    · exact hu₂_ne1 h2
    · rcases hthree u₃ with h3 | h3 | h3
      · exact hu₃_ne1 h3
      · exact hu₃_ne_u₂ (h3.trans h2.symm)
      · exact hu₃_ne_u₁ (h3.trans h1.symm)
    · exact hu₂_ne_u₁ (h2.trans h1.symm)

end Group

/-! ### 3. Augmentation-Preserving Automorphisms, Normalized Group Bases, and `(ZC1)`–`(ZC3)` -/

namespace MonoidAlgebra

section AugmentationPreserving

variable {R G : Type*} [Semiring R] [Monoid G]

/-- A ring automorphism `η` of `MonoidAlgebra R G` is **augmentation-preserving** if
`augmentation R G (η x) = augmentation R G x` for every `x : MonoidAlgebra R G`. -/
def IsAugmentationPreserving (η : MonoidAlgebra R G ≃+* MonoidAlgebra R G) : Prop :=
  ∀ x : MonoidAlgebra R G,
    MonoidAlgebra.augmentation R G (η x) = MonoidAlgebra.augmentation R G x

theorem isAugmentationPreserving_def (η : MonoidAlgebra R G ≃+* MonoidAlgebra R G) :
    IsAugmentationPreserving η =
      ∀ x : MonoidAlgebra R G,
        MonoidAlgebra.augmentation R G (η x) =
          MonoidAlgebra.augmentation R G x := by
  rfl

@[grind =] theorem isAugmentationPreserving_iff {η : MonoidAlgebra R G ≃+* MonoidAlgebra R G} :
    IsAugmentationPreserving η ↔
      ∀ x : MonoidAlgebra R G,
        MonoidAlgebra.augmentation R G (η x) =
          MonoidAlgebra.augmentation R G x := by
  exact Iff.rfl

variable (R G) in
@[simp] theorem isAugmentationPreserving_refl :
    IsAugmentationPreserving (RingEquiv.refl (MonoidAlgebra R G)) := fun _ ↦ rfl

/-- Composition of augmentation-preserving ring automorphisms is augmentation-preserving. -/
theorem IsAugmentationPreserving.trans {η₁ η₂ : MonoidAlgebra R G ≃+* MonoidAlgebra R G}
    (h₁ : IsAugmentationPreserving η₁) (h₂ : IsAugmentationPreserving η₂) :
    IsAugmentationPreserving (η₁.trans η₂) := fun x ↦ (h₂ (η₁ x)).trans (h₁ x)

/-- The inverse of an augmentation-preserving ring automorphism is augmentation-preserving. -/
theorem IsAugmentationPreserving.symm {η : MonoidAlgebra R G ≃+* MonoidAlgebra R G}
    (h : IsAugmentationPreserving η) : IsAugmentationPreserving η.symm :=
  fun x ↦ (h (η.symm x)).symm.trans (congrArg _ (η.apply_symm_apply x))

@[simp] theorem isAugmentationPreserving_symm_iff {η : MonoidAlgebra R G ≃+* MonoidAlgebra R G} :
    IsAugmentationPreserving η.symm ↔ IsAugmentationPreserving η := ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Every linear extension `mapDomainRingEquiv R e` of `e : G ≃* G` is augmentation-preserving. -/
@[simp] theorem isAugmentationPreserving_mapDomainRingEquiv (e : G ≃* G) :
    IsAugmentationPreserving (mapDomainRingEquiv R e) :=
  fun x ↦ augmentation_mapDomainRingEquiv R e x

end AugmentationPreserving

section GroupBasisGeneral

/-- Over any nontrivial semiring `R`, `(of R G).toHomUnits : G →* (MonoidAlgebra R G)ˣ` is
injective. -/
theorem of_toHomUnits_injective (R G : Type*) [Semiring R] [Nontrivial R] [Group G] :
    Function.Injective ((of R G).toHomUnits) := fun _ _ h ↦
  single_left_injective one_ne_zero
    (by simpa [of_apply] using congrArg (Units.val : (MonoidAlgebra R G)ˣ → MonoidAlgebra R G) h)

/-- Injectivity of `(MonoidAlgebra.of ℤ G).toHomUnits`. -/
theorem of_int_toHomUnits_injective (G : Type*) [Group G] :
    Function.Injective ((of ℤ G).toHomUnits) := of_toHomUnits_injective ℤ G

/-- Injectivity of `(MonoidAlgebra.of ℚ G).toHomUnits`. -/
theorem of_rat_toHomUnits_injective (G : Type*) [Group G] :
    Function.Injective ((of ℚ G).toHomUnits) := of_toHomUnits_injective ℚ G

/-- Canonical group basis `G ≤ (MonoidAlgebra ℤ G)ˣ`, the range of `(of ℤ G).toHomUnits`. -/
noncomputable def canonicalGroupBasis (G : Type*) [Group G] : Subgroup (MonoidAlgebra ℤ G)ˣ :=
  ((of ℤ G).toHomUnits).range

theorem canonicalGroupBasis_def (G : Type*) [Group G] :
    canonicalGroupBasis G = ((of ℤ G).toHomUnits).range := by rfl

@[simp, grind =] theorem mem_canonicalGroupBasis_iff {G : Type*} [Group G]
    {u : (MonoidAlgebra ℤ G)ˣ} :
    u ∈ canonicalGroupBasis G ↔ ∃ g : G, (of ℤ G).toHomUnits g = u := by exact Iff.rfl

/-- Canonical multiplicative isomorphism `G ≃* canonicalGroupBasis G`. -/
noncomputable def canonicalGroupBasisMulEquiv (G : Type*) [Group G] :
    G ≃* canonicalGroupBasis G :=
  MulEquiv.ofBijective ((of ℤ G).toHomUnits).rangeRestrict
    ⟨fun _ _ h ↦ of_int_toHomUnits_injective G (congrArg Subtype.val h),
      ((of ℤ G).toHomUnits).rangeRestrict_surjective⟩

@[simp, grind =] theorem coe_canonicalGroupBasisMulEquiv_apply {G : Type*} [Group G] (g : G) :
    (canonicalGroupBasisMulEquiv G g : (MonoidAlgebra ℤ G)ˣ) = (of ℤ G).toHomUnits g := by rfl

@[simp] theorem canonicalGroupBasisMulEquiv_symm_toHomUnits {G : Type*} [Group G] (g : G) :
    (canonicalGroupBasisMulEquiv G).symm
        ⟨(of ℤ G).toHomUnits g, mem_canonicalGroupBasis_iff.mpr ⟨g, rfl⟩⟩ = g :=
  (canonicalGroupBasisMulEquiv G).symm_apply_apply g

/-- `canonicalGroupBasis G` is contained in `normalizedUnits ℤ G`. -/
theorem canonicalGroupBasis_le_normalizedUnits (G : Type*) [Group G] :
    canonicalGroupBasis G ≤ normalizedUnits ℤ G := by
  rintro _ ⟨g, rfl⟩; exact of_mem_normalizedUnits g

/-- Subgroup `α(G) ≤ (MonoidAlgebra ℤ G)ˣ` obtained by pushing `canonicalGroupBasis G` along `α`. -/
noncomputable def imageGroupBasis {G : Type*} [Group G]
    (α : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G) : Subgroup (MonoidAlgebra ℤ G)ˣ :=
  (canonicalGroupBasis G).map (Units.mapEquiv α.toMulEquiv).toMonoidHom

theorem imageGroupBasis_def {G : Type*} [Group G] (α : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G) :
    imageGroupBasis α = (canonicalGroupBasis G).map (Units.mapEquiv α.toMulEquiv).toMonoidHom := by
  rfl

@[simp, grind =] theorem mem_imageGroupBasis_iff {G : Type*} [Group G]
    {α : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G} {u : (MonoidAlgebra ℤ G)ˣ} :
    u ∈ imageGroupBasis α ↔
      ∃ g : G, Units.mapEquiv α.toMulEquiv ((of ℤ G).toHomUnits g) = u := by
  rw [imageGroupBasis_def, Subgroup.mem_map]
  refine ⟨?_, fun ⟨g, hg⟩ ↦ ⟨(of ℤ G).toHomUnits g, mem_canonicalGroupBasis_iff.mpr ⟨g, rfl⟩, hg⟩⟩
  rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, rfl⟩

/-- Canonical multiplicative isomorphism `G ≃* imageGroupBasis α` induced by `α`. -/
noncomputable def imageGroupBasisMulEquiv {G : Type*} [Group G]
    (α : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G) : G ≃* imageGroupBasis α :=
  (canonicalGroupBasisMulEquiv G).trans
    (Subgroup.equivMapOfInjective (canonicalGroupBasis G)
      (Units.mapEquiv α.toMulEquiv).toMonoidHom (Units.mapEquiv α.toMulEquiv).injective)

@[simp, grind =] theorem coe_imageGroupBasisMulEquiv_apply {G : Type*} [Group G]
    (α : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G) (g : G) :
    (imageGroupBasisMulEquiv α g : (MonoidAlgebra ℤ G)ˣ) =
      Units.mapEquiv α.toMulEquiv ((of ℤ G).toHomUnits g) := by rfl

@[grind =] theorem val_coe_imageGroupBasisMulEquiv_apply {G : Type*} [Group G]
    (α : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G) (g : G) :
    ((imageGroupBasisMulEquiv α g : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) =
      α (single g 1) := by rfl

/-- A subgroup `Y ≤ (MonoidAlgebra ℤ G)ˣ` is a **normalized group basis** of `ℤ[G]` for a group `G`
if `Y ≤ normalizedUnits ℤ G`, `Y` is finite of cardinality `Nat.card G`, and `Y` spans
`MonoidAlgebra ℤ G` over `ℤ`. -/
def IsGroupBasis (G : Type*) [Group G] (Y : Subgroup (MonoidAlgebra ℤ G)ˣ) : Prop :=
  Y ≤ normalizedUnits ℤ G ∧ Finite Y ∧ Nat.card Y = Nat.card G ∧
    Submodule.span ℤ
      ((Units.val : (MonoidAlgebra ℤ G)ˣ → MonoidAlgebra ℤ G) ''
        (Y : Set (MonoidAlgebra ℤ G)ˣ)) = ⊤

theorem isGroupBasis_def (G : Type*) [Group G]
    (Y : Subgroup (MonoidAlgebra ℤ G)ˣ) :
    IsGroupBasis G Y =
      (Y ≤ normalizedUnits ℤ G ∧ Finite Y ∧ Nat.card Y = Nat.card G ∧
        Submodule.span ℤ
          ((Units.val : (MonoidAlgebra ℤ G)ˣ → MonoidAlgebra ℤ G) ''
            (Y : Set (MonoidAlgebra ℤ G)ˣ)) = ⊤) := by rfl

@[grind =] theorem isGroupBasis_iff {G : Type*} [Group G]
    {Y : Subgroup (MonoidAlgebra ℤ G)ˣ} :
    IsGroupBasis G Y ↔
      Y ≤ normalizedUnits ℤ G ∧ Finite Y ∧ Nat.card Y = Nat.card G ∧
        Submodule.span ℤ
          ((Units.val : (MonoidAlgebra ℤ G)ˣ → MonoidAlgebra ℤ G) ''
            (Y : Set (MonoidAlgebra ℤ G)ˣ)) = ⊤ := by exact Iff.rfl

end GroupBasisGeneral

section GroupBasisFinite

variable {G : Type*} [Group G] [Finite G]

variable (G) in
/-- For every finite group `G`, `canonicalGroupBasis G` is a normalized group basis of `ℤ[G]`. -/
theorem isGroupBasis_canonicalGroupBasis : IsGroupBasis G (canonicalGroupBasis G) := by
  rw [isGroupBasis_iff]
  refine ⟨canonicalGroupBasis_le_normalizedUnits G,
    Finite.of_equiv G (canonicalGroupBasisMulEquiv G).toEquiv,
    (Nat.card_congr (canonicalGroupBasisMulEquiv G).toEquiv).symm, ?_⟩
  rw [eq_top_iff]; rintro x -
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add x₁ x₂ hx₁ hx₂ => exact Submodule.add_mem _ hx₁ hx₂
  | single g r =>
    have hsmul : single g r = r • single g (1 : ℤ) := by simp
    rw [hsmul]
    exact Submodule.smul_mem _ r (Submodule.subset_span
      ⟨(of ℤ G).toHomUnits g, mem_canonicalGroupBasis_iff.mpr ⟨g, rfl⟩, rfl⟩)

/-- Every augmentation-preserving ring automorphism `α` of `MonoidAlgebra ℤ G` on a finite group `G`
maps `canonicalGroupBasis G` onto a normalized group basis `imageGroupBasis α`. -/
theorem isGroupBasis_imageGroupBasis {α : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G}
    (hα : IsAugmentationPreserving α) : IsGroupBasis G (imageGroupBasis α) := by
  rw [isGroupBasis_iff]
  refine ⟨?_, Finite.of_equiv G (imageGroupBasisMulEquiv α).toEquiv,
    (Nat.card_congr (imageGroupBasisMulEquiv α).toEquiv).symm, ?_⟩
  · intro u hu; obtain ⟨g, rfl⟩ := mem_imageGroupBasis_iff.mp hu
    rw [mem_normalizedUnits_iff]
    change MonoidAlgebra.augmentation ℤ G (α (single g 1)) = 1
    rw [hα (single g 1), MonoidAlgebra.augmentation_single]
  · rw [eq_top_iff]; rintro y -; rw [← α.apply_symm_apply y]; generalize α.symm y = x
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x₁ x₂ hx₁ hx₂ => rw [map_add]; exact Submodule.add_mem _ hx₁ hx₂
    | single g r =>
      have hsr : (single g r : MonoidAlgebra ℤ G) = r • single g 1 := by simp
      rw [hsr, map_zsmul]
      exact Submodule.smul_mem _ r (Submodule.subset_span
        ⟨imageGroupBasisMulEquiv α g, (imageGroupBasisMulEquiv α g).property, rfl⟩)

end GroupBasisFinite

section RationalEmbedding

/-- Canonical ring homomorphism `MonoidAlgebra ℤ G →+* MonoidAlgebra ℚ G` extending coefficients. -/
noncomputable def intToRatRingHom (G : Type*) [Monoid G] :
    MonoidAlgebra ℤ G →+* MonoidAlgebra ℚ G := mapRingHom G (Int.castRingHom ℚ)

theorem intToRatRingHom_def (G : Type*) [Monoid G] :
    intToRatRingHom G = mapRingHom G (Int.castRingHom ℚ) := by rfl

@[simp, grind =] theorem coeff_intToRatRingHom {G : Type*} [Monoid G] (x : MonoidAlgebra ℤ G)
    (g : G) : (intToRatRingHom G x).coeff g = (x.coeff g : ℚ) := by
  rw [intToRatRingHom_def, coeff_mapRingHom, Int.coe_castRingHom]

@[simp, grind =] theorem intToRatRingHom_single {G : Type*} [Monoid G] (g : G) (n : ℤ) :
    intToRatRingHom G (single g n) = single g (n : ℚ) := by simp [intToRatRingHom_def]

/-- `intToRatRingHom G` maps `of ℤ G g` to `of ℚ G g`. -/
theorem intToRatRingHom_of {G : Type*} [Monoid G] (g : G) :
    intToRatRingHom G (of ℤ G g) = of ℚ G g := by simp [of_apply]

/-- The integral-to-rational coefficient map `intToRatRingHom G` is injective. -/
theorem intToRatRingHom_injective (G : Type*) [Monoid G] :
    Function.Injective (intToRatRingHom G) := fun _ _ h ↦ by
  ext g; simpa using congrArg (fun z : MonoidAlgebra ℚ G ↦ z.coeff g) h

/-- Canonical unit embedding `(MonoidAlgebra ℤ G)ˣ →* (MonoidAlgebra ℚ G)ˣ`. -/
noncomputable def intToRatUnitsHom (G : Type*) [Monoid G] :
    (MonoidAlgebra ℤ G)ˣ →* (MonoidAlgebra ℚ G)ˣ :=
  Units.map (intToRatRingHom G : MonoidAlgebra ℤ G →* MonoidAlgebra ℚ G)

theorem intToRatUnitsHom_def (G : Type*) [Monoid G] :
    intToRatUnitsHom G =
      Units.map (intToRatRingHom G : MonoidAlgebra ℤ G →* MonoidAlgebra ℚ G) := by rfl

@[simp, grind =] theorem coe_intToRatUnitsHom {G : Type*} [Monoid G] (u : (MonoidAlgebra ℤ G)ˣ) :
    (intToRatUnitsHom G u : MonoidAlgebra ℚ G) = intToRatRingHom G (u : MonoidAlgebra ℤ G) := by
  rfl

@[simp] theorem intToRatUnitsHom_toHomUnits_of {G : Type*} [Group G] (g : G) :
    intToRatUnitsHom G ((of ℤ G).toHomUnits g) = (of ℚ G).toHomUnits g := by ext; simp [of_apply]

/-- The unit embedding `intToRatUnitsHom G` is injective. -/
theorem intToRatUnitsHom_injective (G : Type*) [Monoid G] :
    Function.Injective (intToRatUnitsHom G) := Units.map_injective (intToRatRingHom_injective G)

/-- Canonical subgroup `G ≤ (MonoidAlgebra ℚ G)ˣ`, the range of `(of ℚ G).toHomUnits`. -/
noncomputable def ratGroupSubgroup (G : Type*) [Group G] : Subgroup (MonoidAlgebra ℚ G)ˣ :=
  ((of ℚ G).toHomUnits).range

theorem ratGroupSubgroup_def (G : Type*) [Group G] :
    ratGroupSubgroup G = ((of ℚ G).toHomUnits).range := by rfl

@[simp, grind =] theorem mem_ratGroupSubgroup_iff {G : Type*} [Group G]
    {u : (MonoidAlgebra ℚ G)ˣ} :
    u ∈ ratGroupSubgroup G ↔ ∃ g : G, (of ℚ G).toHomUnits g = u := by exact Iff.rfl

/-- Canonical multiplicative isomorphism `G ≃* ratGroupSubgroup G`. -/
noncomputable def ratGroupSubgroupMulEquiv (G : Type*) [Group G] : G ≃* ratGroupSubgroup G :=
  MulEquiv.ofBijective ((of ℚ G).toHomUnits).rangeRestrict
    ⟨fun _ _ h ↦ of_rat_toHomUnits_injective G (congrArg Subtype.val h),
      ((of ℚ G).toHomUnits).rangeRestrict_surjective⟩

@[simp, grind =] theorem coe_ratGroupSubgroupMulEquiv_apply {G : Type*} [Group G] (g : G) :
    (ratGroupSubgroupMulEquiv G g : (MonoidAlgebra ℚ G)ˣ) = (of ℚ G).toHomUnits g := by rfl

@[simp] theorem ratGroupSubgroupMulEquiv_symm_toHomUnits {G : Type*} [Group G] (g : G) :
    (ratGroupSubgroupMulEquiv G).symm
        ⟨(of ℚ G).toHomUnits g, mem_ratGroupSubgroup_iff.mpr ⟨g, rfl⟩⟩ = g :=
  (ratGroupSubgroupMulEquiv G).symm_apply_apply g

/-- Pointwise rational conjugacy of `Y` into `(of ℚ G).toHomUnits` by `x : (MonoidAlgebra ℚ G)ˣ` is
equivalent to subgroup containment into `ratGroupSubgroup G`. -/
theorem forall_exists_conj_eq_toHomUnits_iff_map_le {G : Type*} [Group G]
    (Y : Subgroup (MonoidAlgebra ℤ G)ˣ) (x : (MonoidAlgebra ℚ G)ˣ) :
    (∀ y ∈ Y, ∃ g : G, x⁻¹ * intToRatUnitsHom G y * x = (of ℚ G).toHomUnits g) ↔
      (Y.map (intToRatUnitsHom G)).map (MulAut.conj x⁻¹).toMonoidHom ≤ ratGroupSubgroup G := by
  rw [Subgroup.map_map]
  refine ⟨?_, fun h y hy ↦ ?_⟩
  · rintro h _ ⟨y, hy, rfl⟩; obtain ⟨g, hg⟩ := h y hy
    exact mem_ratGroupSubgroup_iff.mpr ⟨g, by simpa [MulAut.conj_apply] using hg.symm⟩
  · obtain ⟨g, hg⟩ := mem_ratGroupSubgroup_iff.mp (h ⟨y, hy, rfl⟩)
    exact ⟨g, by simpa [MulAut.conj_apply] using hg.symm⟩

end RationalEmbedding

section ZassenhausConjectures

/-- **Equal-order rational conjugacy equivalence**: for a finite group `G` and
`Y ≤ (MonoidAlgebra ℤ G)ˣ` with `Nat.card Y = Nat.card G`, conjugating `Y` into `G` inside
`(MonoidAlgebra ℚ G)ˣ` is equivalent to conjugating `Y` onto `ratGroupSubgroup G`. -/
theorem forall_exists_conj_eq_toHomUnits_iff_map_eq {G : Type*} [Group G] [Finite G]
    {Y : Subgroup (MonoidAlgebra ℤ G)ˣ} (hcard : Nat.card Y = Nat.card G)
    (x : (MonoidAlgebra ℚ G)ˣ) :
    (∀ y ∈ Y, ∃ g : G, x⁻¹ * intToRatUnitsHom G y * x = (of ℚ G).toHomUnits g) ↔
      (Y.map (intToRatUnitsHom G)).map (MulAut.conj x⁻¹).toMonoidHom = ratGroupSubgroup G := by
  rw [forall_exists_conj_eq_toHomUnits_iff_map_le]
  refine ⟨fun hle ↦ ?_, fun heq ↦ heq.le⟩
  have : Finite (ratGroupSubgroup G) := Finite.of_equiv G (ratGroupSubgroupMulEquiv G).toEquiv
  let f : (MonoidAlgebra ℤ G)ˣ →* (MonoidAlgebra ℚ G)ˣ :=
    (MulAut.conj x⁻¹).toMonoidHom.comp (intToRatUnitsHom G)
  have hfinj : Function.Injective f :=
    (MulAut.conj x⁻¹).injective.comp (intToRatUnitsHom_injective G)
  have hmap_eq : (Y.map (intToRatUnitsHom G)).map (MulAut.conj x⁻¹).toMonoidHom = Y.map f := by
    rw [Subgroup.map_map]
  rw [hmap_eq] at hle ⊢
  have hcard_map : Nat.card (Y.map f) = Nat.card (ratGroupSubgroup G) :=
    ((Nat.card_congr (Subgroup.equivMapOfInjective Y f hfinj).toEquiv).symm.trans hcard).trans
      (Nat.card_congr (ratGroupSubgroupMulEquiv G).toEquiv)
  exact Subgroup.eq_of_le_of_card_ge hle hcard_map.ge

/-- **First Zassenhaus Conjecture `(ZC1)`** at a group `G`: every finite-order normalized unit
`u ∈ normalizedUnits ℤ G` is conjugate in `(MonoidAlgebra ℚ G)ˣ` to an element of `G`. -/
def SatisfiesZC1 (G : Type*) [Group G] : Prop :=
  ∀ u ∈ normalizedUnits ℤ G, IsOfFinOrder u →
    ∃ (x : (MonoidAlgebra ℚ G)ˣ) (g : G),
      x⁻¹ * intToRatUnitsHom G u * x = (of ℚ G).toHomUnits g

theorem satisfiesZC1_def (G : Type*) [Group G] :
    SatisfiesZC1 G =
      ∀ u ∈ normalizedUnits ℤ G, IsOfFinOrder u →
        ∃ (x : (MonoidAlgebra ℚ G)ˣ) (g : G),
          x⁻¹ * intToRatUnitsHom G u * x = (of ℚ G).toHomUnits g := by rfl

@[grind =] theorem satisfiesZC1_iff (G : Type*) [Group G] :
    SatisfiesZC1 G ↔
      ∀ u ∈ normalizedUnits ℤ G, IsOfFinOrder u →
        ∃ (x : (MonoidAlgebra ℚ G)ˣ) (g : G),
          x⁻¹ * intToRatUnitsHom G u * x = (of ℚ G).toHomUnits g := by exact Iff.rfl

/-- **Second Zassenhaus Conjecture `(ZC2)`** at a group `G`: every normalized group basis `Y` of
`MonoidAlgebra ℤ G` is conjugate in `(MonoidAlgebra ℚ G)ˣ` to `ratGroupSubgroup G`. -/
def SatisfiesZC2 (G : Type*) [Group G] : Prop :=
  ∀ Y : Subgroup (MonoidAlgebra ℤ G)ˣ, IsGroupBasis G Y →
    ∃ x : (MonoidAlgebra ℚ G)ˣ,
      (Y.map (intToRatUnitsHom G)).map (MulAut.conj x⁻¹).toMonoidHom = ratGroupSubgroup G

theorem satisfiesZC2_def (G : Type*) [Group G] :
    SatisfiesZC2 G =
      ∀ Y : Subgroup (MonoidAlgebra ℤ G)ˣ, IsGroupBasis G Y →
        ∃ x : (MonoidAlgebra ℚ G)ˣ,
          (Y.map (intToRatUnitsHom G)).map (MulAut.conj x⁻¹).toMonoidHom = ratGroupSubgroup G := by
  rfl

@[grind =] theorem satisfiesZC2_iff (G : Type*) [Group G] :
    SatisfiesZC2 G ↔
      ∀ Y : Subgroup (MonoidAlgebra ℤ G)ˣ, IsGroupBasis G Y →
        ∃ x : (MonoidAlgebra ℚ G)ˣ,
          (Y.map (intToRatUnitsHom G)).map (MulAut.conj x⁻¹).toMonoidHom = ratGroupSubgroup G := by
  exact Iff.rfl

/-- **Third Zassenhaus Conjecture `(ZC3)`** at a group `G`: every finite subgroup
`Y ≤ normalizedUnits ℤ G` is conjugate in `(MonoidAlgebra ℚ G)ˣ` into `ratGroupSubgroup G`. -/
def SatisfiesZC3 (G : Type*) [Group G] : Prop :=
  ∀ Y : Subgroup (MonoidAlgebra ℤ G)ˣ, Y ≤ normalizedUnits ℤ G → Finite Y →
    ∃ x : (MonoidAlgebra ℚ G)ˣ,
      (Y.map (intToRatUnitsHom G)).map (MulAut.conj x⁻¹).toMonoidHom ≤ ratGroupSubgroup G

theorem satisfiesZC3_def (G : Type*) [Group G] :
    SatisfiesZC3 G =
      ∀ Y : Subgroup (MonoidAlgebra ℤ G)ˣ, Y ≤ normalizedUnits ℤ G → Finite Y →
        ∃ x : (MonoidAlgebra ℚ G)ˣ,
          (Y.map (intToRatUnitsHom G)).map (MulAut.conj x⁻¹).toMonoidHom ≤ ratGroupSubgroup G := by
  rfl

@[grind =] theorem satisfiesZC3_iff (G : Type*) [Group G] :
    SatisfiesZC3 G ↔
      ∀ Y : Subgroup (MonoidAlgebra ℤ G)ˣ, Y ≤ normalizedUnits ℤ G → Finite Y →
        ∃ x : (MonoidAlgebra ℚ G)ˣ,
          (Y.map (intToRatUnitsHom G)).map (MulAut.conj x⁻¹).toMonoidHom ≤ ratGroupSubgroup G := by
  exact Iff.rfl

/-- `(ZC3)` implies `(ZC1)` for every group `G`. -/
theorem SatisfiesZC3.satisfiesZC1 {G : Type*} [Group G] (h : SatisfiesZC3 G) : SatisfiesZC1 G := by
  rw [satisfiesZC1_iff]; intro u hu hfin_ord
  obtain ⟨n, hn_pos, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin_ord
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hfin_zpow : Finite (Subgroup.zpowers u) := by
    refine Finite.of_surjective
      (fun k : Fin n ↦ (⟨u ^ (k : ℕ), Subgroup.npow_mem_zpowers u k⟩ : Subgroup.zpowers u)) ?_
    rintro ⟨_, ⟨m, rfl⟩⟩
    have hm_nonneg : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by positivity)
    have hm_lt : (m % (n : ℤ)).toNat < n := by
      have := Int.emod_lt_of_pos m (by positivity : (0 : ℤ) < n); omega
    refine ⟨⟨(m % (n : ℤ)).toNat, hm_lt⟩, Subtype.ext ?_⟩
    change u ^ (m % (n : ℤ)).toNat = u ^ m
    rw [← zpow_natCast, Int.toNat_of_nonneg hm_nonneg]
    conv_rhs => rw [← Int.mul_ediv_add_emod m n]
    rw [zpow_add, zpow_mul, zpow_natCast, hpow, one_zpow, one_mul]
  obtain ⟨x, hx⟩ := (satisfiesZC3_iff G).mp h (Subgroup.zpowers u)
    (Subgroup.zpowers_le.mpr hu) hfin_zpow
  obtain ⟨g, hg⟩ :=
    (forall_exists_conj_eq_toHomUnits_iff_map_le (Subgroup.zpowers u) x).mpr hx u
      (Subgroup.mem_zpowers u)
  exact ⟨x, g, hg⟩

variable {G : Type*} [Group G] [Finite G]

/-- `(ZC3)` implies `(ZC2)` for every finite group `G`. -/
theorem SatisfiesZC3.satisfiesZC2 (h : SatisfiesZC3 G) : SatisfiesZC2 G := by
  rw [satisfiesZC2_iff]; intro Y hY
  obtain ⟨hle, hfin, hcard, -⟩ := isGroupBasis_iff.mp hY
  obtain ⟨x, hx⟩ := (satisfiesZC3_iff G).mp h Y hle hfin
  exact ⟨x, (forall_exists_conj_eq_toHomUnits_iff_map_eq hcard x).mp
    ((forall_exists_conj_eq_toHomUnits_iff_map_le Y x).mpr hx)⟩

/-- Refutation criterion for `(ZC2)` on a finite group `G` from a group basis not rationally
conjugate into `G`. -/
theorem not_satisfiesZC2_of_isGroupBasis {Y : Subgroup (MonoidAlgebra ℤ G)ˣ} (hY : IsGroupBasis G Y)
    (hno : ∀ x : (MonoidAlgebra ℚ G)ˣ,
      ¬ ∀ y ∈ Y, ∃ g : G, x⁻¹ * intToRatUnitsHom G y * x = (of ℚ G).toHomUnits g) :
    ¬ SatisfiesZC2 G := by
  intro h2
  obtain ⟨x, hx⟩ := (satisfiesZC2_iff G).mp h2 Y hY
  have hcard : Nat.card Y = Nat.card G := (isGroupBasis_iff.mp hY).2.2.1
  exact hno x ((forall_exists_conj_eq_toHomUnits_iff_map_eq hcard x).mpr hx)

/-- Refutation criterion for `(ZC3)` on a finite group `G` from a group basis not rationally
conjugate into `G`. -/
theorem not_satisfiesZC3_of_isGroupBasis {Y : Subgroup (MonoidAlgebra ℤ G)ˣ} (hY : IsGroupBasis G Y)
    (hno : ∀ x : (MonoidAlgebra ℚ G)ˣ,
      ¬ ∀ y ∈ Y, ∃ g : G, x⁻¹ * intToRatUnitsHom G y * x = (of ℚ G).toHomUnits g) :
    ¬ SatisfiesZC3 G :=
  fun h3 ↦ not_satisfiesZC2_of_isGroupBasis hY hno h3.satisfiesZC2

end ZassenhausConjectures

end MonoidAlgebra

/-! ### 4. Central Ring Automorphisms, Zassenhaus Factorizations, and Quotient Descent -/

namespace RingEquiv

section Central

variable {R : Type*} [Semiring R]

/-- A ring automorphism `χ : R ≃+* R` of a semiring `R` is **central** if it fixes `Set.center R`
pointwise. -/
def IsCentral (χ : R ≃+* R) : Prop := ∀ z ∈ Set.center R, χ z = z

theorem isCentral_def (χ : R ≃+* R) : χ.IsCentral = ∀ z ∈ Set.center R, χ z = z := by rfl

@[grind =] theorem isCentral_iff {χ : R ≃+* R} : χ.IsCentral ↔ ∀ z ∈ Set.center R, χ z = z := by
  exact Iff.rfl

variable (R) in
@[simp] theorem isCentral_refl : (RingEquiv.refl R).IsCentral := fun _ _ ↦ rfl

/-- Composition of central ring automorphisms is central. -/
theorem IsCentral.trans {χ₁ χ₂ : R ≃+* R} (h₁ : χ₁.IsCentral) (h₂ : χ₂.IsCentral) :
    (χ₁.trans χ₂).IsCentral := fun z hz ↦ (congrArg χ₂ (h₁ z hz)).trans (h₂ z hz)

/-- The inverse of a central ring automorphism is central. -/
theorem IsCentral.symm {χ : R ≃+* R} (h : χ.IsCentral) : χ.symm.IsCentral :=
  fun z hz ↦ χ.injective ((χ.apply_symm_apply z).trans (h z hz).symm)

@[simp] theorem isCentral_symm_iff {χ : R ≃+* R} : χ.symm.IsCentral ↔ χ.IsCentral :=
  ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Conjugating a central ring automorphism `χ` by any `α : R ≃+* R` yields a central automorphism.
-/
theorem IsCentral.conj_aut {χ : R ≃+* R} (hχ : χ.IsCentral) (α : R ≃+* R) :
    (α.trans (χ.trans α.symm)).IsCentral := by
  rw [isCentral_iff]; intro z hz
  have hαz : α z ∈ Set.center R := (MulEquivClass.apply_mem_center_iff α).mpr hz
  change α.symm (χ (α z)) = z
  rw [isCentral_iff.mp hχ (α z) hαz, α.symm_apply_apply]

/-- Inner ring automorphism `x ↦ u * x * u⁻¹` of a semiring `R` induced by a unit `u : Rˣ`. -/
def conj (u : Rˣ) : R ≃+* R where
  toFun x := (u : R) * x * (↑u⁻¹ : R)
  invFun x := (↑u⁻¹ : R) * x * (u : R)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]

theorem conj_def (u : Rˣ) (x : R) : conj u x = (u : R) * x * (↑u⁻¹ : R) := by rfl

@[simp, grind =] theorem conj_apply (u : Rˣ) (x : R) : conj u x = (u : R) * x * (↑u⁻¹ : R) := by rfl

@[simp, grind =] theorem conj_symm_apply (u : Rˣ) (x : R) :
    (conj u).symm x = (↑u⁻¹ : R) * x * (u : R) := by rfl

/-- Every inner ring automorphism `RingEquiv.conj u` fixes `Set.center R` pointwise. -/
@[simp] theorem isCentral_conj (u : Rˣ) : (conj u).IsCentral := by
  rw [isCentral_iff]; intro z hz
  rw [conj_apply, _root_.Semigroup.mem_center_iff.mp hz (u : R), mul_assoc, Units.mul_inv, mul_one]

end Central

end RingEquiv

namespace MonoidAlgebra

section ZassenhausFactorizationGeneral

private lemma mem_set_center_iff_mem_subalgebra_center {R G : Type*} [CommSemiring R] [Group G]
    {z : MonoidAlgebra R G} :
    z ∈ Set.center (MonoidAlgebra R G) ↔ z ∈ Subalgebra.center R (MonoidAlgebra R G) := by
  rw [_root_.Semigroup.mem_center_iff, Subalgebra.mem_center_iff]

variable {G : Type*} [Group G]

/-- A ring automorphism `η` of `MonoidAlgebra ℤ G` admits a **Zassenhaus factorization** if
`η = (mapDomainRingEquiv ℤ τ).trans χ` for some central `χ` and `τ : MulAut G`. -/
def HasZassenhausFactorization (η : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G) : Prop :=
  ∃ (χ : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G) (τ : MulAut G),
    χ.IsCentral ∧ η = (mapDomainRingEquiv ℤ τ).trans χ

theorem hasZassenhausFactorization_def (η : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G) :
    HasZassenhausFactorization η =
      ∃ (χ : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G) (τ : MulAut G),
        χ.IsCentral ∧ η = (mapDomainRingEquiv ℤ τ).trans χ := by rfl

@[grind =] theorem hasZassenhausFactorization_iff {η : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G} :
    HasZassenhausFactorization η ↔
      ∃ (χ : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G) (τ : MulAut G),
        χ.IsCentral ∧ η = (mapDomainRingEquiv ℤ τ).trans χ := by exact Iff.rfl

/-- **Symmetric order equivalence**: `HasZassenhausFactorization η` holds iff `η = χ.trans
(mapDomainRingEquiv ℤ τ)` for some central `χ` and `τ : MulAut G`. -/
theorem hasZassenhausFactorization_iff_exists_trans {η : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G} :
    HasZassenhausFactorization η ↔
      ∃ (χ : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G) (τ : MulAut G),
        χ.IsCentral ∧ η = χ.trans (mapDomainRingEquiv ℤ τ) := by
  rw [hasZassenhausFactorization_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨χ, τ, hχ, rfl⟩
    let E : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G := mapDomainRingEquiv ℤ τ
    refine ⟨E.trans (χ.trans E.symm), τ, hχ.conj_aut E, RingEquiv.ext fun x ↦ ?_⟩
    change χ (E x) = E (E.symm (χ (E x))); rw [E.apply_symm_apply]
  · rintro ⟨χ, τ, hχ, rfl⟩
    let E : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G := mapDomainRingEquiv ℤ τ
    refine ⟨E.symm.trans (χ.trans E), τ, hχ.conj_aut E.symm, RingEquiv.ext fun x ↦ ?_⟩
    change E (χ x) = E (χ (E.symm (E x))); rw [E.symm_apply_apply]

private lemma mapDomainRingEquiv_one {R : Type*} [Semiring R] (x : MonoidAlgebra R G) :
    mapDomainRingEquiv R (1 : MulAut G) x = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | single g r => simp

variable (G) in
@[simp] theorem hasZassenhausFactorization_refl :
    HasZassenhausFactorization (RingEquiv.refl (MonoidAlgebra ℤ G)) :=
  ⟨RingEquiv.refl _, 1, RingEquiv.isCentral_refl _,
    RingEquiv.ext fun x ↦ (mapDomainRingEquiv_one x).symm⟩

/-- Every linear extension `mapDomainRingEquiv ℤ τ` admits a Zassenhaus factorization. -/
@[simp] theorem hasZassenhausFactorization_mapDomainRingEquiv (τ : MulAut G) :
    HasZassenhausFactorization (mapDomainRingEquiv ℤ τ) :=
  ⟨RingEquiv.refl _, τ, RingEquiv.isCentral_refl _, RingEquiv.ext fun _ ↦ rfl⟩

/-- Every central ring automorphism of `MonoidAlgebra ℤ G` admits a Zassenhaus factorization. -/
theorem HasZassenhausFactorization.of_isCentral {χ : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G}
    (hχ : χ.IsCentral) : HasZassenhausFactorization χ :=
  ⟨χ, 1, hχ, RingEquiv.ext fun x ↦ by
    change χ x = χ (mapDomainRingEquiv ℤ (1 : MulAut G) x); rw [mapDomainRingEquiv_one]⟩

/-- Zassenhaus-factorizable automorphisms of `MonoidAlgebra ℤ G` are closed under composition. -/
theorem HasZassenhausFactorization.trans {η₁ η₂ : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G}
    (h₁ : HasZassenhausFactorization η₁) (h₂ : HasZassenhausFactorization η₂) :
    HasZassenhausFactorization (η₁.trans η₂) := by
  rcases hasZassenhausFactorization_iff.mp h₁ with ⟨χ₁, τ₁, hχ₁, rfl⟩
  rcases hasZassenhausFactorization_iff.mp h₂ with ⟨χ₂, τ₂, hχ₂, rfl⟩
  let E₂ : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G := mapDomainRingEquiv ℤ τ₂
  refine ⟨(E₂.symm.trans (χ₁.trans E₂)).trans χ₂, τ₂ * τ₁, (hχ₁.conj_aut E₂.symm).trans hχ₂,
    RingEquiv.ext fun x ↦ ?_⟩
  change χ₂ (E₂ (χ₁ (mapDomainRingEquiv ℤ τ₁ x))) =
    χ₂ (E₂ (χ₁ (E₂.symm (mapDomainRingEquiv ℤ (τ₂ * τ₁) x))))
  have hcomp : mapDomainRingEquiv ℤ (τ₂ * τ₁) x = E₂ (mapDomainRingEquiv ℤ τ₁ x) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | single g r => simp [E₂]
  rw [hcomp, E₂.symm_apply_apply]

/-- Zassenhaus-factorizable automorphisms of `MonoidAlgebra ℤ G` are closed under inversion. -/
theorem HasZassenhausFactorization.symm {η : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G}
    (h : HasZassenhausFactorization η) : HasZassenhausFactorization η.symm := by
  rcases hasZassenhausFactorization_iff.mp h with ⟨χ, τ, hχ, rfl⟩
  refine hasZassenhausFactorization_iff_exists_trans.mpr ⟨χ.symm, τ⁻¹, hχ.symm,
    RingEquiv.ext fun x ↦ ?_⟩
  change (mapDomainRingEquiv ℤ τ).symm (χ.symm x) = mapDomainRingEquiv ℤ τ⁻¹ (χ.symm x)
  generalize χ.symm x = y
  apply (mapDomainRingEquiv ℤ τ).injective; rw [RingEquiv.apply_symm_apply]
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]
  | single g r => simp

/-- For any group `G` and `τ ∈ MulAut.classPreservingSubgroup G`, `mapDomainRingEquiv R τ` is
central over any commutative semiring `R`. -/
theorem isCentral_mapDomainRingEquiv_of_mem_classPreservingSubgroup {R : Type*} [CommSemiring R]
    {τ : MulAut G} (hτ : τ ∈ MulAut.classPreservingSubgroup G) :
    (mapDomainRingEquiv R τ).IsCentral := by
  rw [RingEquiv.isCentral_iff]; intro z hz
  have hz' := mem_center_iff_coeff_eq_of_isConj.mp
    (mem_set_center_iff_mem_subalgebra_center.mp hz)
  ext g; change (mapDomain τ z).coeff g = z.coeff g
  conv_lhs => rw [(τ.apply_symm_apply g).symm]
  rw [coeff_mapDomain, Finsupp.mapDomain_apply_of_injective τ.injective]
  have hconj : IsConj g (τ.symm g) := by
    have hc := MulAut.mem_classPreservingSubgroup_iff.mp hτ (τ.symm g)
    rwa [τ.apply_symm_apply] at hc
  exact (hz' hconj).symm

/-- `intToRatRingHom G` maps `Set.center (MonoidAlgebra ℤ G)` into
`Set.center (MonoidAlgebra ℚ G)`. -/
theorem intToRatRingHom_mem_center {z : MonoidAlgebra ℤ G}
    (hz : z ∈ Set.center (MonoidAlgebra ℤ G)) :
    intToRatRingHom G z ∈ Set.center (MonoidAlgebra ℚ G) := by
  rw [mem_set_center_iff_mem_subalgebra_center, mem_center_iff_coeff_conj] at hz ⊢
  intro x g; rw [coeff_intToRatRingHom, coeff_intToRatRingHom, hz x g]

end ZassenhausFactorizationGeneral

section ZassenhausFactorizationFinite

variable {G : Type*} [Group G] [Finite G]

/-- Every central ring automorphism of `MonoidAlgebra ℤ G` on a finite group `G` preserves
augmentation. -/
theorem isAugmentationPreserving_of_isCentral {χ : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G}
    (hχ : χ.IsCentral) : IsAugmentationPreserving χ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let N : MonoidAlgebra ℤ G := ∑ g : G, single g (1 : ℤ)
  have hN_coeff (g : G) : N.coeff g = 1 := by
    simp [N, coeff_sum, coeff_single, Finsupp.single_apply]
  have hN_center : N ∈ Set.center (MonoidAlgebra ℤ G) := by
    rw [mem_set_center_iff_mem_subalgebra_center, mem_center_iff_coeff_conj]
    intro x g; rw [hN_coeff, hN_coeff]
  have hmul_N (x : MonoidAlgebra ℤ G) :
      x * N = MonoidAlgebra.augmentation ℤ G x • N := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [add_mul, map_add, add_smul, ha, hb]
    | single g r =>
      rw [MonoidAlgebra.augmentation_single]; ext h
      rw [coeff_smul_apply, smul_eq_mul, hN_coeff, mul_one,
        coeff_single_mul_apply, hN_coeff, mul_one]
  rw [isAugmentationPreserving_iff]; intro x
  have hfixN : χ N = N := RingEquiv.isCentral_iff.mp hχ N hN_center
  have heq :
      MonoidAlgebra.augmentation ℤ G (χ x) • N =
        MonoidAlgebra.augmentation ℤ G x • N := by
    rw [← hmul_N (χ x), ← hfixN, ← map_mul, hmul_N x, map_zsmul, hfixN]
  have hc := congrArg (fun z : MonoidAlgebra ℤ G ↦ z.coeff 1) heq
  rw [coeff_smul_apply, coeff_smul_apply, hN_coeff,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hc
  exact hc

/-- Every ring automorphism of `MonoidAlgebra ℤ G` on a finite group `G` admitting a Zassenhaus
factorization is augmentation-preserving. -/
theorem HasZassenhausFactorization.isAugmentationPreserving
    {η : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G} (h : HasZassenhausFactorization η) :
    IsAugmentationPreserving η := by
  rcases hasZassenhausFactorization_iff.mp h with ⟨χ, τ, hχ, rfl⟩
  exact (isAugmentationPreserving_mapDomainRingEquiv τ).trans
    (isAugmentationPreserving_of_isCentral hχ)

/-- **Linear extension central iff class-preserving**: on a finite group `G`,
`(mapDomainRingEquiv ℤ τ).IsCentral ↔ τ ∈ MulAut.classPreservingSubgroup G`. -/
theorem isCentral_mapDomainRingEquiv_iff (τ : MulAut G) :
    (mapDomainRingEquiv ℤ τ).IsCentral ↔ τ ∈ MulAut.classPreservingSubgroup G := by
  refine ⟨fun hC ↦ MulAut.mem_classPreservingSubgroup_iff.mpr fun x ↦ ?_,
    isCentral_mapDomainRingEquiv_of_mem_classPreservingSubgroup⟩
  classical
  let C : {C : ConjClasses G // C.carrier.Finite} := ⟨ConjClasses.mk x, Set.toFinite _⟩
  have hmem : fcClassSum ℤ C ∈ Set.center (MonoidAlgebra ℤ G) :=
    mem_set_center_iff_mem_subalgebra_center.mpr (fcClassSum_mem_center ℤ C)
  have hfix := congrArg (fun z : MonoidAlgebra ℤ G ↦ z.coeff (τ x))
    (RingEquiv.isCentral_iff.mp hC (fcClassSum ℤ C) hmem)
  change (mapDomain τ (fcClassSum ℤ C)).coeff (τ x) = (fcClassSum ℤ C).coeff (τ x) at hfix
  rw [coeff_mapDomain, Finsupp.mapDomain_apply_of_injective τ.injective, coeff_fcClassSum,
    coeff_fcClassSum, ite_eq_left rfl] at hfix
  by_contra hnot
  have hne : ConjClasses.mk (τ x) ≠ C.val := fun heq ↦ hnot (ConjClasses.mk_eq_mk_iff_isConj.mp heq)
  rw [ite_eq_right hne] at hfix
  exact one_ne_zero hfix

/-- **Rational conjugacy of `imageGroupBasis α` implies Zassenhaus factorization**: if `G` is
finite and `x : (MonoidAlgebra ℚ G)ˣ` conjugates every element of `imageGroupBasis α` into `G`,
then `HasZassenhausFactorization α`. -/
theorem hasZassenhausFactorization_of_imageGroupBasis_conj_le
    {α : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G} {x : (MonoidAlgebra ℚ G)ˣ}
    (hconj : ∀ y ∈ imageGroupBasis α,
      ∃ g : G, x⁻¹ * intToRatUnitsHom G y * x = (of ℚ G).toHomUnits g) :
    HasZassenhausFactorization α := by
  rw [hasZassenhausFactorization_iff]
  let ψ : G →* (MonoidAlgebra ℚ G)ˣ :=
    ((MulAut.conj x⁻¹).toMonoidHom.comp (intToRatUnitsHom G)).comp
      ((Units.mapEquiv α.toMulEquiv).toMonoidHom.comp (of ℤ G).toHomUnits)
  have hψ_inj : Function.Injective ψ :=
    ((MulAut.conj x⁻¹).injective.comp (intToRatUnitsHom_injective G)).comp
      ((Units.mapEquiv α.toMulEquiv).injective.comp (of_int_toHomUnits_injective G))
  have hψ_mem (g : G) : ψ g ∈ ratGroupSubgroup G := by
    obtain ⟨h, hh⟩ := hconj (Units.mapEquiv α.toMulEquiv ((of ℤ G).toHomUnits g))
      (mem_imageGroupBasis_iff.mpr ⟨g, rfl⟩)
    exact mem_ratGroupSubgroup_iff.mpr ⟨h, by simpa [ψ, MulAut.conj_apply] using hh.symm⟩
  let τHom : G →* G := (ratGroupSubgroupMulEquiv G).symm.toMonoidHom.comp (ψ.codRestrict _ hψ_mem)
  have hτ_inj : Function.Injective τHom :=
    (ratGroupSubgroupMulEquiv G).symm.injective.comp fun _ _ h ↦ hψ_inj (congrArg Subtype.val h)
  let τ : MulAut G := MulEquiv.ofBijective τHom (Finite.injective_iff_bijective.mp hτ_inj)
  have hτ_spec (g : G) :
      x⁻¹ * intToRatUnitsHom G (Units.mapEquiv α.toMulEquiv ((of ℤ G).toHomUnits g)) * x =
        (of ℚ G).toHomUnits (τ g) := by
    have h1 : (ratGroupSubgroupMulEquiv G (τ g) : (MonoidAlgebra ℚ G)ˣ) = ψ g := by
      change (ratGroupSubgroupMulEquiv G ((ratGroupSubgroupMulEquiv G).symm ⟨ψ g, hψ_mem g⟩) :
        (MonoidAlgebra ℚ G)ˣ) = ψ g
      rw [MulEquiv.apply_symm_apply]
    simpa [ψ, MulAut.conj_apply] using h1.symm
  let E : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G := mapDomainRingEquiv ℤ τ
  let χ : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G := E.symm.trans α
  refine ⟨χ, τ, RingEquiv.isCentral_iff.mpr ?_, RingEquiv.ext fun a ↦ ?_⟩
  · have hχ_single (h : G) :
        intToRatRingHom G (χ (single h 1)) = RingEquiv.conj x (intToRatRingHom G (single h 1)) := by
      let g : G := τ.symm h
      have hEsymm : E.symm (single h 1) = single g 1 :=
        E.injective (by rw [E.apply_symm_apply]; simp [E, g])
      have hval := congrArg (Units.val : (MonoidAlgebra ℚ G)ˣ → MonoidAlgebra ℚ G) (hτ_spec g)
      simp only [Units.val_mul, coe_intToRatUnitsHom, RingEquiv.conj_apply, hEsymm, χ,
        RingEquiv.trans_apply, intToRatRingHom_single, Int.cast_one] at hval ⊢
      have hτg : (of ℚ G (τ g) : MonoidAlgebra ℚ G) = single h (1 : ℚ) := by simp [of_apply, g]
      change (↑x⁻¹ : MonoidAlgebra ℚ G) * intToRatRingHom G (α (single g 1)) *
          (x : MonoidAlgebra ℚ G) = (of ℚ G (τ g) : MonoidAlgebra ℚ G) at hval
      rw [hτg] at hval
      calc
        intToRatRingHom G (α (single g 1)) =
            (x : MonoidAlgebra ℚ G) *
              ((↑x⁻¹ : MonoidAlgebra ℚ G) * intToRatRingHom G (α (single g 1)) *
                (x : MonoidAlgebra ℚ G)) * (↑x⁻¹ : MonoidAlgebra ℚ G) := by simp [mul_assoc]
        _ = (x : MonoidAlgebra ℚ G) * single h (1 : ℚ) * (↑x⁻¹ : MonoidAlgebra ℚ G) := by rw [hval]
    have hχ_rat (a : MonoidAlgebra ℤ G) :
        intToRatRingHom G (χ a) = RingEquiv.conj x (intToRatRingHom G a) := by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a₁ a₂ ha₁ ha₂ => rw [map_add, map_add, map_add, map_add, ha₁, ha₂]
      | single h r =>
        have hsr : (single h r : MonoidAlgebra ℤ G) = r • single h 1 := by simp
        rw [hsr, map_zsmul, map_zsmul, map_zsmul, map_zsmul, hχ_single]
    intro z hz
    apply intToRatRingHom_injective G
    rw [hχ_rat z, RingEquiv.isCentral_iff.mp (RingEquiv.isCentral_conj x) _
      (intToRatRingHom_mem_center hz)]
  · change α a = α (E.symm (E a)); rw [E.symm_apply_apply]

/-- Automorphism obstruction to `(ZC2)` on a finite group `G`: an augmentation-preserving
automorphism `α` without a Zassenhaus factorization refutes `SatisfiesZC2 G`. -/
theorem not_satisfiesZC2_of_not_hasZassenhausFactorization
    {α : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G} (hα : IsAugmentationPreserving α)
    (hnot : ¬ HasZassenhausFactorization α) : ¬ SatisfiesZC2 G :=
  not_satisfiesZC2_of_isGroupBasis (isGroupBasis_imageGroupBasis hα)
    fun _ hx ↦ hnot (hasZassenhausFactorization_of_imageGroupBasis_conj_le hx)

/-- Automorphism obstruction to `(ZC3)` on a finite group `G`: an augmentation-preserving
automorphism `α` without a Zassenhaus factorization refutes `SatisfiesZC3 G`. -/
theorem not_satisfiesZC3_of_not_hasZassenhausFactorization
    {α : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G} (hα : IsAugmentationPreserving α)
    (hnot : ¬ HasZassenhausFactorization α) : ¬ SatisfiesZC3 G :=
  fun h3 ↦ not_satisfiesZC2_of_not_hasZassenhausFactorization hα hnot h3.satisfiesZC2

end ZassenhausFactorizationFinite

section QuotientDescent

/-- **Central-automorphism quotient descent**: if `X` is a finite group, `K ◁ X` is normal, `χ` is
a central ring automorphism of `MonoidAlgebra ℤ X`, and `χBar` on `MonoidAlgebra ℤ (X ⧸ K)`
intertwines with `χ` along `mapDomainRingHom ℤ (QuotientGroup.mk' K)`, then `χBar.IsCentral`. -/
theorem isCentral_quotientAut {X : Type*} [Group X] [Finite X] (K : Subgroup X) [K.Normal]
    {χ : MonoidAlgebra ℤ X ≃+* MonoidAlgebra ℤ X}
    {χBar : MonoidAlgebra ℤ (X ⧸ K) ≃+* MonoidAlgebra ℤ (X ⧸ K)}
    (hχ : χ.IsCentral)
    (hintertwine : ∀ a : MonoidAlgebra ℤ X,
      mapDomainRingHom ℤ (QuotientGroup.mk' K) (χ a) =
        χBar (mapDomainRingHom ℤ (QuotientGroup.mk' K) a)) :
    χBar.IsCentral := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let πG : X →* X ⧸ K := QuotientGroup.mk' K
  let π : MonoidAlgebra ℤ X →+* MonoidAlgebra ℤ (X ⧸ K) := mapDomainRingHom ℤ πG
  have hcardK_ne : Nat.card K ≠ 0 := (Nat.card_pos (α := K)).ne'
  have hclass (C : {C : ConjClasses (X ⧸ K) // C.carrier.Finite}) :
      χBar (fcClassSum ℤ C) = fcClassSum ℤ C := by
    let S : Finset X := Finset.univ.filter fun x ↦ ConjClasses.mk (πG x) = C.val
    let zS : MonoidAlgebra ℤ X := ∑ x ∈ S, single x (1 : ℤ)
    have hzS_coeff (x : X) :
        zS.coeff x = if ConjClasses.mk (πG x) = C.val then 1 else 0 := by
      simp [zS, S, coeff_sum, coeff_single, Finsupp.single_apply]
    have hzS_center : zS ∈ Set.center (MonoidAlgebra ℤ X) := by
      rw [mem_set_center_iff_mem_subalgebra_center, mem_center_iff_coeff_conj]
      intro u x
      have hconj : ConjClasses.mk (πG (u * x * u⁻¹)) = ConjClasses.mk (πG x) := by
        rw [map_mul, map_mul, map_inv]
        exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨πG u, rfl⟩).symm
      rw [hzS_coeff, hzS_coeff, hconj]
    have hπ_zS : π zS = Nat.card K • fcClassSum ℤ C := by
      ext y
      have hlhs : (π zS).coeff y = ((S.filter fun x ↦ πG x = y).card : ℤ) := by
        have hmap : π zS = ∑ x ∈ S, single (πG x) (1 : ℤ) := by simp [π, zS]
        rw [hmap, coeff_sum, sum_apply, Finset.card_filter]
        refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (Nat.cast_sum _ _).symm
        by_cases hxy : πG x = y <;> simp [coeff_single, hxy]
      rw [hlhs, coeff_smul_apply, coeff_fcClassSum, nsmul_eq_mul]
      by_cases hyC : ConjClasses.mk y = C.val
      · rw [ite_eq_left hyC, mul_one]
        have hfilt : (S.filter fun x ↦ πG x = y) = Finset.univ.filter fun x ↦ πG x = y := by
          ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hyC, h⟩⟩
        rw [hfilt]; obtain ⟨x₀, rfl⟩ := QuotientGroup.mk'_surjective K y
        let e : K ≃ {x : X // πG x = πG x₀} :=
          { toFun := fun k ↦ ⟨x₀ * k.val, by
              change QuotientGroup.mk (x₀ * k.val) = QuotientGroup.mk x₀
              exact QuotientGroup.eq.mpr (by simp [k.property])⟩
            invFun := fun x ↦ ⟨x₀⁻¹ * x.val, QuotientGroup.eq.mp x.property.symm⟩
            left_inv := fun k ↦ Subtype.ext (inv_mul_cancel_left x₀ k.val)
            right_inv := fun x ↦ Subtype.ext (mul_inv_cancel_left x₀ x.val) }
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, (Nat.card_congr e).symm]
      · rw [ite_eq_right hyC, mul_zero]
        have hempty : (S.filter fun x ↦ πG x = y) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact hyC (hx.2 ▸ hx.1)
        rw [hempty, Finset.card_empty, Nat.cast_zero]
    have hnsmul : Nat.card K • χBar (fcClassSum ℤ C) = Nat.card K • fcClassSum ℤ C := by
      rw [← map_nsmul, ← hπ_zS, ← hintertwine zS, RingEquiv.isCentral_iff.mp hχ zS hzS_center]
    exact ((AddCommute.all _ _).nsmul_right_inj hcardK_ne).mp hnsmul
  rw [RingEquiv.isCentral_iff]; intro w hw
  let wSub : Subalgebra.center ℤ (MonoidAlgebra ℤ (X ⧸ K)) :=
    ⟨w, mem_set_center_iff_mem_subalgebra_center.mp hw⟩
  have hw_eq :
      w = (((centerEquivFinsuppFCClass ℤ (X ⧸ K)).symm
        (centerEquivFinsuppFCClass ℤ (X ⧸ K) wSub) :
          Subalgebra.center ℤ (MonoidAlgebra ℤ (X ⧸ K))) : MonoidAlgebra ℤ (X ⧸ K)) := by
    rw [LinearEquiv.symm_apply_apply]
  rw [hw_eq]; generalize centerEquivFinsuppFCClass ℤ (X ⧸ K) wSub = f
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero, Subalgebra.coe_zero, map_zero]
  | add f₁ f₂ hf₁ hf₂ => rw [map_add, Subalgebra.coe_add, map_add, hf₁, hf₂]
  | single C r =>
    rw [centerEquivFinsuppFCClass_symm_single, Subalgebra.coe_smul, coe_fcClassSumCenter,
      map_zsmul, hclass C]

end QuotientDescent

end MonoidAlgebra

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

namespace MulAut

/-- Positive `[Nontrivial]` witness: on `Equiv.Perm (Fin 3)`, `MulAut.conj (Equiv.swap 0 1)` is
nontrivial (`≠ 1`) and belongs to `MulAut.classPreservingSubgroup`. -/
theorem exists_nontrivial_mem_classPreservingSubgroup :
    ∃ φ : MulAut (Equiv.Perm (Fin 3)),
      φ ≠ 1 ∧ φ ∈ classPreservingSubgroup (Equiv.Perm (Fin 3)) :=
  ⟨MulAut.conj (Equiv.swap (0 : Fin 3) 1),
    CategoryTheory.SingleObj.mulAut_conj_swap_perm_fin_three_ne_one,
    conj_mem_classPreservingSubgroup _⟩

/-- Negative `[Nontrivial]` witness: inversion `MulEquiv.inv (Multiplicative (ZMod 4))` is not
class-preserving. -/
theorem inv_notMem_classPreservingSubgroup_zmod_four :
    MulEquiv.inv (Multiplicative (ZMod 4)) ∉
      classPreservingSubgroup (Multiplicative (ZMod 4)) := by
  rw [classPreservingSubgroup_eq_bot_of_commGroup, Subgroup.mem_bot]; intro h
  have heval := MulEquiv.congr_fun h (Multiplicative.ofAdd (1 : ZMod 4))
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 4))⁻¹ ≠ Multiplicative.ofAdd 1) heval

end MulAut

namespace MonoidAlgebra

section Witnesses

/-- Whenever `normalizedUnits ℤ G = canonicalGroupBasis G` on a group `G`, `(ZC3)` holds. -/
theorem satisfiesZC3_of_normalizedUnits_eq_canonicalGroupBasis {G : Type*} [Group G]
    (h : normalizedUnits ℤ G = canonicalGroupBasis G) : SatisfiesZC3 G := by
  rw [satisfiesZC3_iff]; rintro Y hY -
  refine ⟨1, (forall_exists_conj_eq_toHomUnits_iff_map_le Y 1).mp fun y hy ↦ ?_⟩
  obtain ⟨g, rfl⟩ := mem_canonicalGroupBasis_iff.mp (h ▸ hY hy)
  exact ⟨g, by simp⟩

/-- Concrete `[Nontrivial]` witness: `Multiplicative (ZMod 2)` (`C₂`) satisfies `(ZC3)`. -/
theorem satisfiesZC3_multiplicative_zmod_two : SatisfiesZC3 (Multiplicative (ZMod 2)) :=
  satisfiesZC3_of_normalizedUnits_eq_canonicalGroupBasis
    (normalizedUnits_int_zmod_two_eq.trans (canonicalGroupBasis_def _).symm)

/-- Concrete `[Nontrivial]` witness: `Multiplicative (ZMod 2)` (`C₂`) satisfies `(ZC2)`. -/
theorem satisfiesZC2_multiplicative_zmod_two : SatisfiesZC2 (Multiplicative (ZMod 2)) :=
  satisfiesZC3_multiplicative_zmod_two.satisfiesZC2

/-- Concrete `[Nontrivial]` witness: `Multiplicative (ZMod 2)` (`C₂`) satisfies `(ZC1)`. -/
theorem satisfiesZC1_multiplicative_zmod_two : SatisfiesZC1 (Multiplicative (ZMod 2)) :=
  satisfiesZC3_multiplicative_zmod_two.satisfiesZC1

/-- Concrete `[Nontrivial]` witness: `Multiplicative (ZMod 4)` (`C₄`) satisfies `(ZC3)`. -/
theorem satisfiesZC3_multiplicative_zmod_four : SatisfiesZC3 (Multiplicative (ZMod 4)) :=
  satisfiesZC3_of_normalizedUnits_eq_canonicalGroupBasis
    (normalizedUnits_int_zmod_four_eq.trans (canonicalGroupBasis_def _).symm)

/-- Concrete `[Nontrivial]` witness: `Multiplicative (ZMod 4)` (`C₄`) satisfies `(ZC2)`. -/
theorem satisfiesZC2_multiplicative_zmod_four : SatisfiesZC2 (Multiplicative (ZMod 4)) :=
  satisfiesZC3_multiplicative_zmod_four.satisfiesZC2

/-- Concrete `[Nontrivial]` witness: `Multiplicative (ZMod 4)` (`C₄`) satisfies `(ZC1)`. -/
theorem satisfiesZC1_multiplicative_zmod_four : SatisfiesZC1 (Multiplicative (ZMod 4)) :=
  satisfiesZC3_multiplicative_zmod_four.satisfiesZC1

/-- Involutive sign-twist ring automorphism of `MonoidAlgebra ℤ (Multiplicative (ZMod 2))` sending
`a + bσ` to `a - bσ`. -/
noncomputable def cyclicTwoSignEquiv :
    MonoidAlgebra ℤ (Multiplicative (ZMod 2)) ≃+*
      MonoidAlgebra ℤ (Multiplicative (ZMod 2)) where
  toFun x := single 1 (x.coeff 1) +
    single (Multiplicative.ofAdd 1) (-x.coeff (Multiplicative.ofAdd 1))
  invFun x := single 1 (x.coeff 1) +
    single (Multiplicative.ofAdd 1) (-x.coeff (Multiplicative.ofAdd 1))
  left_inv x := by
    simp [coeff_add, coeff_single, TauCeti.one_ne_ofAdd_one, TauCeti.one_ne_ofAdd_one.symm,
      ← eq_single_one_add_single_ofAdd_one]
  right_inv x := by
    simp [coeff_add, coeff_single, TauCeti.one_ne_ofAdd_one, TauCeti.one_ne_ofAdd_one.symm,
      ← eq_single_one_add_single_ofAdd_one]
  map_mul' x y := by
    conv_lhs => rw [eq_single_one_add_single_ofAdd_one x, eq_single_one_add_single_ofAdd_one y]
    rw [single_one_add_single_ofAdd_one_mul, single_one_add_single_ofAdd_one_mul]
    simp only [coeff_add, coeff_single, add_apply, Finsupp.single_apply,
      TauCeti.one_ne_ofAdd_one, TauCeti.one_ne_ofAdd_one.symm, ite_true, ite_false,
      add_zero, zero_add]
    congr 1 <;> congr 1 <;> ring
  map_add' x y := by
    simp only [coeff_add, add_apply, neg_add, single_add]; abel

/-- Sharpness witness on `ℤ[C₂]`: `cyclicTwoSignEquiv` is not augmentation-preserving and its
`imageGroupBasis` is not a normalized group basis. -/
theorem not_isAugmentationPreserving_cyclicTwoSignEquiv :
    ¬ IsAugmentationPreserving cyclicTwoSignEquiv ∧
      ¬ IsGroupBasis (Multiplicative (ZMod 2)) (imageGroupBasis cyclicTwoSignEquiv) := by
  have himg : cyclicTwoSignEquiv (single (Multiplicative.ofAdd 1) 1) =
      single (Multiplicative.ofAdd 1) (-1 : ℤ) := by
    simp [cyclicTwoSignEquiv, coeff_single, TauCeti.one_ne_ofAdd_one.symm]
  refine ⟨fun haug ↦ ?_, fun hbasis ↦ ?_⟩
  · have h := isAugmentationPreserving_iff.mp haug (single (Multiplicative.ofAdd 1) 1)
    rw [himg, MonoidAlgebra.augmentation_single,
      MonoidAlgebra.augmentation_single] at h
    omega
  · have hmem :
        (imageGroupBasisMulEquiv cyclicTwoSignEquiv (Multiplicative.ofAdd 1) :
          (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))ˣ) ∈ imageGroupBasis cyclicTwoSignEquiv :=
      (imageGroupBasisMulEquiv cyclicTwoSignEquiv (Multiplicative.ofAdd 1)).property
    have hnorm := mem_normalizedUnits_iff.mp ((isGroupBasis_iff.mp hbasis).1 hmem)
    rw [val_coe_imageGroupBasisMulEquiv_apply, himg,
      MonoidAlgebra.augmentation_single] at hnorm
    omega

end Witnesses

end MonoidAlgebra
