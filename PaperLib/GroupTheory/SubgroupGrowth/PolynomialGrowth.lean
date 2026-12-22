module

public import PaperLib.GroupTheory.Geometric.SubgroupSeparability
public import PaperLib.GroupTheory.SubgroupGrowth.Polycyclic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic

import PaperLib.GroupTheory.SubgroupGrowth.WohlfahrtFormula
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.GroupTheory.IndexNormal
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Polynomial Subgroup Growth, Virtual Polycyclicity, and Growth Dichotomies

Asymptotic polynomial subgroup growth (`Group.HasPolynomialSubgroupGrowth`), virtual polycyclicity
(`Group.IsVirtuallyPolycyclic`), virtual commutativity (`Group.IsVirtuallyCommutative`), and
abstract commensurability (`Group.IsAbstractlyCommensurable`) across arbitrary groups. We establish
the totalized-cardinality guard and normal-core factorial index bounds on `subgroupsOfIndex`, the
equivalence between pointwise and cumulative polynomial subgroup growth, permanence under
isomorphisms, surjective homomorphisms, cyclic-quotient normal extensions, finite-index subgroups,
and abstract commensurability, the Schreier finite-generation equivalence across finite-index
subgroups, Segal's theorem for polycyclic, virtually polycyclic, finitely generated commutative,
finitely generated nilpotent, and finitely generated virtually nilpotent groups, Pride's
superexponential obstruction for non-abelian free groups and large groups (`Group.IsLarge`), and the
strict separation of all five structural and subgroup growth regimes on `Multiplicative ℤ`,
`DihedralGroup 0`, `Multiplicative ℚ`, `FreeGroup (Fin 2)`, and `ℕ → Multiplicative (ZMod 2)`.

## Main declarations

- `Subgroup.subgroupOfSymmMulEquiv`.
- `Group.subgroupGrowth_two_pi_nat_zmod_two`,
  `Group.index_normalCore_bounds_of_mem_subgroupsOfIndex`,
  `Group.normalCore_mem_normalSubgroupsOfIndexLe`.
- `Group.HasPolynomialSubgroupGrowth`, `Group.hasPolynomialSubgroupGrowth_iff`,
  `Group.instHasPolynomialSubgroupGrowthOfFinite`,
  `Group.hasPolynomialSubgroupGrowth_iff_exists_real`.
- `Group.IsVirtuallyPolycyclic`, `Group.isVirtuallyPolycyclic_iff`,
  `Group.instIsVirtuallyPolycyclicOfIsPolycyclic`, `Group.instIsVirtuallyPolycyclicOfFinite`,
  `Group.isVirtuallyPolycyclic_congr`, `Group.IsVirtuallyPolycyclic.subgroup`,
  `Group.isVirtuallyPolycyclic_iff_of_finiteIndex`.
- `Group.IsVirtuallyCommutative`, `Group.isVirtuallyCommutative_iff`,
  `Group.instIsVirtuallyCommutativeOfIsMulCommutative`,
  `Group.instIsVirtuallyCommutativeOfIsVirtuallyCyclic`, `Group.isVirtuallyCommutative_congr`,
  `Group.isVirtuallyCommutative_iff_of_finiteIndex`,
  `Group.IsVirtuallyCommutative.isVirtuallyNilpotent`.
- `Group.IsAbstractlyCommensurable`, `Group.isAbstractlyCommensurable_def`,
  `Group.isAbstractlyCommensurable_iff`, `Group.IsAbstractlyCommensurable.refl`,
  `Group.IsAbstractlyCommensurable.symm`, `Group.IsAbstractlyCommensurable.trans`,
  `Group.IsAbstractlyCommensurable.of_mulEquiv`, `Group.IsAbstractlyCommensurable.of_finiteIndex`.
- `Group.hasPolynomialSubgroupGrowth_iff_cumulSubgroupGrowth`,
  `Group.hasPolynomialSubgroupGrowth_congr`, `Group.HasPolynomialSubgroupGrowth.of_surjective`,
  `Group.HasPolynomialSubgroupGrowth.of_normal_quotient_isCyclic`,
  `Group.hasPolynomialSubgroupGrowth_iff_of_finiteIndex`,
  `Group.IsAbstractlyCommensurable.hasFiniteSubgroupGrowth_iff`,
  `Group.IsAbstractlyCommensurable.hasPolynomialSubgroupGrowth_iff`,
  `Group.IsAbstractlyCommensurable.isVirtuallyPolycyclic_iff`,
  `Group.IsAbstractlyCommensurable.isVirtuallyCommutative_iff`.
- `Group.fg_iff_fg_of_finiteIndex`, `Group.IsAbstractlyCommensurable.fg_iff`.
- `Group.instHasPolynomialSubgroupGrowthOfIsPolycyclic`,
  `Group.instHasPolynomialSubgroupGrowthOfIsVirtuallyPolycyclic`,
  `Group.HasPolynomialSubgroupGrowth.of_commGroup_fg`,
  `Group.HasPolynomialSubgroupGrowth.of_fg_isNilpotent`,
  `Group.IsVirtuallyPolycyclic.of_fg_isVirtuallyNilpotent`,
  `Group.HasPolynomialSubgroupGrowth.of_fg_isVirtuallyNilpotent`.
- `Group.not_hasPolynomialSubgroupGrowth_freeGroup`,
  `Group.not_hasPolynomialSubgroupGrowth_freeGroup_of_two_le_card`,
  `Group.IsLarge.not_hasPolynomialSubgroupGrowth`.
- `Group.unbounded_cumulSubgroupGrowth_multiplicative_int`, `Group.regime_multiplicative_int`,
  `DihedralGroup.instIsVirtuallyCommutative`, `DihedralGroup.not_isNilpotent_zero`,
  `Group.isAbstractlyCommensurable_multiplicative_int_dihedralGroup_zero`,
  `Group.regime_dihedralGroup_zero`, `Group.subgroupsOfIndex_multiplicative_rat_of_two_le`,
  `Group.subgroupGrowth_multiplicative_rat_of_two_le`,
  `Group.instHasPolynomialSubgroupGrowthMultiplicativeRat`,
  `Group.cumulSubgroupGrowth_multiplicative_rat`, `Group.not_fg_multiplicative_rat`,
  `Group.not_isPolycyclic_multiplicative_rat`,
  `Group.not_isVirtuallyPolycyclic_multiplicative_rat`, `Group.regime_multiplicative_rat`,
  `Group.not_isVirtuallyPolycyclic_freeGroup_two`,
  `Group.not_isVirtuallyCommutative_freeGroup_two`,
  `Group.not_isAbstractlyCommensurable_multiplicative_int_freeGroup_two`,
  `Group.regime_freeGroup_two`, `Group.not_hasPolynomialSubgroupGrowth_pi_nat_zmod_two`,
  `Group.regime_pi_nat_zmod_two`.
-/

public section

universe u v w

namespace Subgroup

/-- Canonical symmetry isomorphism `A.subgroupOf B ≃* B.subgroupOf A` for subgroups `A, B ≤ G`. -/
def subgroupOfSymmMulEquiv {G : Type*} [Group G] (A B : Subgroup G) :
    A.subgroupOf B ≃* B.subgroupOf A where
  toFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  invFun y := ⟨⟨y.val.val, y.property⟩, y.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `Subgroup.subgroupOfSymmMulEquiv` on an element of `A.subgroupOf B`. -/
@[simp, grind =] theorem subgroupOfSymmMulEquiv_apply {G : Type*} [Group G] (A B : Subgroup G)
    (x : A.subgroupOf B) :
    A.subgroupOfSymmMulEquiv B x = ⟨⟨x.val.val, x.property⟩, x.val.property⟩ := by
  rfl

/-- Evaluation of `(Subgroup.subgroupOfSymmMulEquiv A B).symm` on an element of
`B.subgroupOf A`. -/
@[simp, grind =] theorem subgroupOfSymmMulEquiv_symm_apply {G : Type*} [Group G] (A B : Subgroup G)
    (y : B.subgroupOf A) :
    (A.subgroupOfSymmMulEquiv B).symm y = ⟨⟨y.val.val, y.property⟩, y.val.property⟩ := by
  rfl

/-- The inverse of `Subgroup.subgroupOfSymmMulEquiv A B` is
`Subgroup.subgroupOfSymmMulEquiv B A`. -/
theorem subgroupOfSymmMulEquiv_symm {G : Type*} [Group G] (A B : Subgroup G) :
    (A.subgroupOfSymmMulEquiv B).symm = B.subgroupOfSymmMulEquiv A := by
  rfl

end Subgroup

namespace Group

/-! ### Totalized Cardinality Guard and Normal Core Bounds -/

section TotalizedGuardAndNormalCore

/-- On `ℕ → Multiplicative (ZMod 2)`, the infinitude of `subgroupsOfIndex _ 2` forces its totalized
`Nat.card` count `subgroupGrowth _ 2` to vanish, demonstrating why `HasFiniteSubgroupGrowth` and
`HasPolynomialSubgroupGrowth` must require explicit slice finiteness rather than numerical upper
bounds on `subgroupGrowth` alone. -/
theorem subgroupGrowth_two_pi_nat_zmod_two :
    subgroupGrowth (ℕ → Multiplicative (ZMod 2)) 2 = 0 := by
  rw [subgroupGrowth_of_ne_zero two_ne_zero]
  have : Infinite ↥(subgroupsOfIndex (ℕ → Multiplicative (ZMod 2)) 2) :=
    Set.infinite_coe_iff.mpr infinite_subgroupsOfIndex_two_pi_nat_zmod_two
  exact Nat.card_eq_zero_of_infinite

/-- For any subgroup `H ∈ subgroupsOfIndex G n` at positive index `n ≠ 0`, its normal core
`H.normalCore` (the kernel of `MulAction.toPermHom G (G ⧸ H)`) has finite index satisfying
`1 ≤ H.normalCore.index ∧ H.normalCore.index ≤ n.factorial`. -/
theorem index_normalCore_bounds_of_mem_subgroupsOfIndex {G : Type*} [Group G] {n : ℕ} (hn : n ≠ 0)
    {H : Subgroup G} (hH : H ∈ subgroupsOfIndex G n) :
    1 ≤ H.normalCore.index ∧ H.normalCore.index ≤ n.factorial := by
  have : H.FiniteIndex := finiteIndex_of_mem_subgroupsOfIndex hn hH
  refine ⟨Nat.one_le_iff_ne_zero.mpr Subgroup.index_ne_zero, ?_⟩
  rw [← mem_subgroupsOfIndex_iff.mp hH]
  exact H.index_normalCore_le_factorial_index

/-- Every subgroup `H ∈ subgroupsOfIndex G n` (`n ≠ 0`) has normal core lying in the cumulative
normal slice `normalSubgroupsOfIndexLe G n.factorial`. -/
theorem normalCore_mem_normalSubgroupsOfIndexLe {G : Type*} [Group G] {n : ℕ} (hn : n ≠ 0)
    {H : Subgroup G} (hH : H ∈ subgroupsOfIndex G n) :
    H.normalCore ∈ normalSubgroupsOfIndexLe G n.factorial :=
  mem_normalSubgroupsOfIndexLe_iff.mpr
    ⟨H.normalCore_normal, index_normalCore_bounds_of_mem_subgroupsOfIndex hn hH⟩

end TotalizedGuardAndNormalCore

/-! ### Polynomial Subgroup Growth, Virtual Classes, and Abstract Commensurability -/

section DefinitionsAndVirtualClasses

/-- A group `G` has polynomial subgroup growth if it has finite subgroup growth and there exist
`C ≥ 1` and `d : ℕ` such that `subgroupGrowth G n ≤ C * n ^ d` for every positive index `n ≠ 0`. -/
class HasPolynomialSubgroupGrowth (G : Type*) [Group G] : Prop
    extends HasFiniteSubgroupGrowth G where
  /-- Existence of polynomial upper bound constants `C ≥ 1` and `d : ℕ` on `subgroupGrowth G`. -/
  exists_subgroupGrowth_le_mul_pow :
    ∃ C ≥ 1, ∃ d : ℕ, ∀ {n : ℕ}, n ≠ 0 → subgroupGrowth G n ≤ C * n ^ d

/-- Unfolding equivalence characterizing `Group.HasPolynomialSubgroupGrowth G`. -/
@[simp, grind =] theorem hasPolynomialSubgroupGrowth_iff {G : Type*} [Group G] :
    HasPolynomialSubgroupGrowth G ↔
      HasFiniteSubgroupGrowth G ∧
        ∃ C ≥ 1, ∃ d : ℕ, ∀ {n : ℕ}, n ≠ 0 → subgroupGrowth G n ≤ C * n ^ d :=
  ⟨fun h ↦ ⟨h.toHasFiniteSubgroupGrowth, h.exists_subgroupGrowth_le_mul_pow⟩,
    fun ⟨h₁, h₂⟩ ↦ @HasPolynomialSubgroupGrowth.mk G _ h₁ h₂⟩

/-- Every finite group has polynomial subgroup growth (with degree `d = 0`). -/
instance (priority := 100) instHasPolynomialSubgroupGrowthOfFinite {G : Type*} [Group G]
    [Finite G] : HasPolynomialSubgroupGrowth G where
  exists_subgroupGrowth_le_mul_pow := by
    have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
    refine ⟨Nat.card (Subgroup G), Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne', 0, fun {n} hn ↦ ?_⟩
    rw [subgroupGrowth_of_ne_zero hn, pow_zero, mul_one]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Equivalent characterization of `Group.HasPolynomialSubgroupGrowth` using a real multiplicative
constant `1 ≤ C'` (converted to `ℕ` via `Nat.ceil`). -/
theorem hasPolynomialSubgroupGrowth_iff_exists_real {G : Type*} [Group G] :
    HasPolynomialSubgroupGrowth G ↔
      HasFiniteSubgroupGrowth G ∧
        ∃ C' : ℝ, 1 ≤ C' ∧ ∃ d : ℕ, ∀ {n : ℕ}, n ≠ 0 →
          (subgroupGrowth G n : ℝ) ≤ C' * (n : ℝ) ^ d := by
  rw [hasPolynomialSubgroupGrowth_iff]
  refine and_congr_right' ⟨fun ⟨C, hC, d, h⟩ ↦ ⟨(C : ℝ), by exact_mod_cast hC, d, fun {n} hn ↦ ?_⟩,
    fun ⟨C', hC', d, h⟩ ↦ ⟨⌈C'⌉₊, ?_, d, fun {n} hn ↦ ?_⟩⟩
  · exact_mod_cast h hn
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hC')).ne'
  · have hle : (subgroupGrowth G n : ℝ) ≤ (⌈C'⌉₊ : ℝ) * (n : ℝ) ^ d :=
      (h hn).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C') (by positivity))
    exact_mod_cast hle

private lemma finiteIndex_map_subtype_of_finiteIndex {G : Type*} [Group G] {H : Subgroup G}
    [H.FiniteIndex] (L : Subgroup H) [hL : L.FiniteIndex] : (L.map H.subtype).FiniteIndex :=
  ⟨by rw [Subgroup.index_map_subtype]; exact mul_ne_zero hL.index_ne_zero Subgroup.index_ne_zero⟩

/-- A group `G` is virtually polycyclic if it admits a finite-index polycyclic subgroup. -/
class IsVirtuallyPolycyclic (G : Type*) [Group G] : Prop where
  /-- Existence of a finite-index subgroup of `G` that is polycyclic. -/
  exists_finiteIndex_isPolycyclic : ∃ H : Subgroup G, H.FiniteIndex ∧ IsPolycyclic H

/-- Unfolding equivalence characterizing `Group.IsVirtuallyPolycyclic G`. -/
@[simp, grind =] theorem isVirtuallyPolycyclic_iff {G : Type*} [Group G] :
    IsVirtuallyPolycyclic G ↔ ∃ H : Subgroup G, H.FiniteIndex ∧ IsPolycyclic H :=
  ⟨fun h ↦ h.exists_finiteIndex_isPolycyclic, fun h ↦ ⟨h⟩⟩

/-- Every polycyclic group is virtually polycyclic. -/
instance (priority := 100) instIsVirtuallyPolycyclicOfIsPolycyclic {G : Type*} [Group G]
    [IsPolycyclic G] : IsVirtuallyPolycyclic G :=
  ⟨⟨⊤, inferInstance, inferInstance⟩⟩

/-- Every finite group is virtually polycyclic (via its trivial subgroup `⊥`). -/
instance (priority := 100) instIsVirtuallyPolycyclicOfFinite {G : Type*} [Group G] [Finite G] :
    IsVirtuallyPolycyclic G :=
  ⟨⟨⊥, inferInstance, inferInstance⟩⟩

/-- Virtual polycyclicity is invariant under group isomorphism. -/
theorem isVirtuallyPolycyclic_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsVirtuallyPolycyclic G ↔ IsVirtuallyPolycyclic H := by
  refine ⟨fun ⟨K, hFI, hPoly⟩ ↦ ?_, fun ⟨L, hFI, hPoly⟩ ↦ ?_⟩
  · have : K.FiniteIndex := hFI
    exact ⟨⟨K.map e.toMonoidHom, Subgroup.FiniteIndex.map_of_surjective K e.surjective,
      (isPolycyclic_congr (K.equivMapOfInjective e.toMonoidHom e.injective)).mp hPoly⟩⟩
  · have : L.FiniteIndex := hFI
    exact ⟨⟨L.map e.symm.toMonoidHom, Subgroup.FiniteIndex.map_of_surjective L e.symm.surjective,
      (isPolycyclic_congr (L.equivMapOfInjective e.symm.toMonoidHom e.symm.injective)).mp hPoly⟩⟩

/-- Every subgroup of a virtually polycyclic group is virtually polycyclic. -/
instance IsVirtuallyPolycyclic.subgroup {G : Type*} [Group G] [IsVirtuallyPolycyclic G]
    (H : Subgroup G) : IsVirtuallyPolycyclic H := by
  obtain ⟨K, hFI, hPoly⟩ := IsVirtuallyPolycyclic.exists_finiteIndex_isPolycyclic (G := G)
  exact ⟨⟨K.subgroupOf H, inferInstance,
    (isPolycyclic_congr (Subgroup.subgroupOfSymmMulEquiv K H)).mpr inferInstance⟩⟩

/-- For a finite-index subgroup `H ≤ G`, `G` is virtually polycyclic iff `H` is virtually
polycyclic. -/
theorem isVirtuallyPolycyclic_iff_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] : IsVirtuallyPolycyclic G ↔ IsVirtuallyPolycyclic H :=
  ⟨fun _ ↦ inferInstance, fun ⟨L, _, hPoly⟩ ↦ ⟨⟨L.map H.subtype,
    finiteIndex_map_subtype_of_finiteIndex L,
    (isPolycyclic_congr (L.equivMapOfInjective H.subtype H.subtype_injective)).mp hPoly⟩⟩⟩

/-- A group `G` is virtually commutative (virtually abelian) if it admits a finite-index
commutative subgroup. -/
class IsVirtuallyCommutative (G : Type*) [Group G] : Prop where
  /-- Existence of a finite-index commutative subgroup of `G`. -/
  exists_finiteIndex_isMulCommutative : ∃ H : Subgroup G, H.FiniteIndex ∧ IsMulCommutative H

/-- Unfolding equivalence characterizing `Group.IsVirtuallyCommutative G`. -/
@[simp, grind =] theorem isVirtuallyCommutative_iff {G : Type*} [Group G] :
    IsVirtuallyCommutative G ↔ ∃ H : Subgroup G, H.FiniteIndex ∧ IsMulCommutative H :=
  ⟨fun h ↦ h.exists_finiteIndex_isMulCommutative, fun h ↦ ⟨h⟩⟩

/-- Every commutative group is virtually commutative. -/
instance (priority := 100) instIsVirtuallyCommutativeOfIsMulCommutative {G : Type*} [Group G]
    [IsMulCommutative G] : IsVirtuallyCommutative G :=
  ⟨⟨⊤, inferInstance, ⟨⟨fun a b ↦ Subtype.ext (mul_comm' a.val b.val)⟩⟩⟩⟩

/-- Every virtually cyclic group is virtually commutative. -/
instance (priority := 100) instIsVirtuallyCommutativeOfIsVirtuallyCyclic {G : Type*} [Group G]
    [IsVirtuallyCyclic G] : IsVirtuallyCommutative G := by
  obtain ⟨H, hCyc, hFI⟩ := IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex G
  exact ⟨⟨H, hFI, hCyc.isMulCommutative⟩⟩

private lemma isMulCommutative_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    IsMulCommutative A ↔ IsMulCommutative B :=
  ⟨fun _ ↦ ⟨⟨fun x y ↦ e.symm.injective (by simpa using mul_comm' (e.symm x) (e.symm y))⟩⟩,
   fun _ ↦ ⟨⟨fun x y ↦ e.injective (by simpa using mul_comm' (e x) (e y))⟩⟩⟩

/-- Virtual commutativity is invariant under group isomorphism. -/
theorem isVirtuallyCommutative_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsVirtuallyCommutative G ↔ IsVirtuallyCommutative H := by
  refine ⟨fun ⟨K, hFI, hComm⟩ ↦ ?_, fun ⟨L, hFI, hComm⟩ ↦ ?_⟩
  · have : K.FiniteIndex := hFI
    exact ⟨⟨K.map e.toMonoidHom, Subgroup.FiniteIndex.map_of_surjective K e.surjective,
      (isMulCommutative_congr (K.equivMapOfInjective e.toMonoidHom e.injective)).mp hComm⟩⟩
  · have : L.FiniteIndex := hFI
    exact ⟨⟨L.map e.symm.toMonoidHom, Subgroup.FiniteIndex.map_of_surjective L e.symm.surjective,
      (isMulCommutative_congr
        (L.equivMapOfInjective e.symm.toMonoidHom e.symm.injective)).mp hComm⟩⟩

/-- For a finite-index subgroup `H ≤ G`, `G` is virtually commutative iff `H` is virtually
commutative. -/
theorem isVirtuallyCommutative_iff_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] : IsVirtuallyCommutative G ↔ IsVirtuallyCommutative H := by
  refine ⟨fun ⟨K, hFI, hComm⟩ ↦ ?_, fun ⟨L, hFI, hComm⟩ ↦ ?_⟩
  · have : K.FiniteIndex := hFI
    have : IsMulCommutative K := hComm
    have : IsMulCommutative (H.subgroupOf K) := ⟨⟨fun a b ↦ Subtype.ext (mul_comm' a.val b.val)⟩⟩
    exact ⟨⟨K.subgroupOf H, inferInstance,
      (isMulCommutative_congr (Subgroup.subgroupOfSymmMulEquiv K H)).mpr this⟩⟩
  · have : L.FiniteIndex := hFI
    exact ⟨⟨L.map H.subtype, finiteIndex_map_subtype_of_finiteIndex L,
      (isMulCommutative_congr (L.equivMapOfInjective H.subtype H.subtype_injective)).mp hComm⟩⟩

/-- Every virtually commutative group is virtually nilpotent. -/
theorem IsVirtuallyCommutative.isVirtuallyNilpotent {G : Type*} [Group G]
    [IsVirtuallyCommutative G] : IsVirtuallyNilpotent G := by
  obtain ⟨H, hFI, hComm⟩ := IsVirtuallyCommutative.exists_finiteIndex_isMulCommutative (G := G)
  let _ : CommGroup H := { (inferInstance : Group H) with mul_comm := mul_comm' }
  exact ⟨H, inferInstance, hFI⟩

/-- Two groups `G₁` and `G₂` are abstractly commensurable if they contain isomorphic finite-index
subgroups `H₁ ≤ G₁` and `H₂ ≤ G₂`. -/
def IsAbstractlyCommensurable (G₁ : Type u) [Group G₁] (G₂ : Type v) [Group G₂] : Prop :=
  ∃ (H₁ : Subgroup G₁) (H₂ : Subgroup G₂), H₁.FiniteIndex ∧ H₂.FiniteIndex ∧ Nonempty (H₁ ≃* H₂)

/-- Definitional unfolding of `Group.IsAbstractlyCommensurable`. -/
theorem isAbstractlyCommensurable_def (G₁ : Type u) [Group G₁] (G₂ : Type v) [Group G₂] :
    IsAbstractlyCommensurable G₁ G₂ =
      ∃ (H₁ : Subgroup G₁) (H₂ : Subgroup G₂),
        H₁.FiniteIndex ∧ H₂.FiniteIndex ∧ Nonempty (H₁ ≃* H₂) := by
  rw [IsAbstractlyCommensurable]

/-- Unfolding equivalence characterizing `Group.IsAbstractlyCommensurable G₁ G₂`. -/
@[simp, grind =] theorem isAbstractlyCommensurable_iff {G₁ : Type u} [Group G₁] {G₂ : Type v}
    [Group G₂] :
    IsAbstractlyCommensurable G₁ G₂ ↔
      ∃ (H₁ : Subgroup G₁) (H₂ : Subgroup G₂),
        H₁.FiniteIndex ∧ H₂.FiniteIndex ∧ Nonempty (H₁ ≃* H₂) := by
  rw [isAbstractlyCommensurable_def]

/-- Abstract commensurability of groups is reflexive. -/
theorem IsAbstractlyCommensurable.refl (G : Type u) [Group G] : IsAbstractlyCommensurable G G :=
  ⟨⊤, ⊤, inferInstance, inferInstance, ⟨MulEquiv.refl _⟩⟩

/-- Abstract commensurability of groups is symmetric. -/
theorem IsAbstractlyCommensurable.symm {G₁ : Type u} [Group G₁] {G₂ : Type v} [Group G₂]
    (h : IsAbstractlyCommensurable G₁ G₂) : IsAbstractlyCommensurable G₂ G₁ :=
  let ⟨H₁, H₂, h₁, h₂, ⟨e⟩⟩ := h
  ⟨H₂, H₁, h₂, h₁, ⟨e.symm⟩⟩

/-- Abstract commensurability of groups is transitive across arbitrary universes. -/
theorem IsAbstractlyCommensurable.trans {G₁ : Type u} [Group G₁] {G₂ : Type v} [Group G₂]
    {G₃ : Type w} [Group G₃] (h₁₂ : IsAbstractlyCommensurable G₁ G₂)
    (h₂₃ : IsAbstractlyCommensurable G₂ G₃) : IsAbstractlyCommensurable G₁ G₃ := by
  obtain ⟨H₁, H₂, _, _, ⟨e₁₂⟩⟩ := h₁₂
  obtain ⟨K₂, K₃, _, _, ⟨e₂₃⟩⟩ := h₂₃
  let L₂ : Subgroup H₂ := K₂.subgroupOf H₂
  let R₂ : Subgroup K₂ := H₂.subgroupOf K₂
  let L₁ : Subgroup H₁ := L₂.comap e₁₂.toMonoidHom
  let R₃ : Subgroup K₃ := R₂.map e₂₃.toMonoidHom
  have : R₃.FiniteIndex := Subgroup.FiniteIndex.map_of_surjective R₂ e₂₃.surjective
  let eL : L₁ ≃* L₂ := (e₁₂.subgroupMap L₁).trans (MulEquiv.subgroupCongr
    (Subgroup.map_comap_eq_self_of_surjective e₁₂.surjective L₂))
  let eR : R₂ ≃* R₃ := R₂.equivMapOfInjective e₂₃.toMonoidHom e₂₃.injective
  let M₁ : Subgroup G₁ := L₁.map H₁.subtype
  let M₃ : Subgroup G₃ := R₃.map K₃.subtype
  let eM₁ : L₁ ≃* M₁ := L₁.equivMapOfInjective H₁.subtype H₁.subtype_injective
  let eM₃ : R₃ ≃* M₃ := R₃.equivMapOfInjective K₃.subtype K₃.subtype_injective
  exact ⟨M₁, M₃, finiteIndex_map_subtype_of_finiteIndex L₁,
    finiteIndex_map_subtype_of_finiteIndex R₃,
    ⟨eM₁.symm.trans (eL.trans ((Subgroup.subgroupOfSymmMulEquiv K₂ H₂).trans (eR.trans eM₃)))⟩⟩

/-- Isomorphic groups are abstractly commensurable. -/
theorem IsAbstractlyCommensurable.of_mulEquiv {G₁ : Type u} [Group G₁] {G₂ : Type v} [Group G₂]
    (e : G₁ ≃* G₂) : IsAbstractlyCommensurable G₁ G₂ :=
  ⟨⊤, ⊤, inferInstance, inferInstance, ⟨Subgroup.topEquiv.trans (e.trans Subgroup.topEquiv.symm)⟩⟩

/-- Any group `G` is abstractly commensurable with every finite-index subgroup `H ≤ G`. -/
theorem IsAbstractlyCommensurable.of_finiteIndex {G : Type u} [Group G] (H : Subgroup G)
    [H.FiniteIndex] : IsAbstractlyCommensurable G H :=
  ⟨H, ⊤, inferInstance, inferInstance, ⟨Subgroup.topEquiv.symm⟩⟩

end DefinitionsAndVirtualClasses

/-! ### Pointwise–Cumulative Equivalence and Permanence of Polynomial Subgroup Growth -/

section EquivalenceAndPermanence

/-- Pointwise–cumulative equivalence: `G` has polynomial subgroup growth iff every cumulative slice
`subgroupsOfIndexLe G N` is finite and `cumulSubgroupGrowth G N` is bounded by `C * N ^ d` for
`N ≠ 0`. -/
theorem hasPolynomialSubgroupGrowth_iff_cumulSubgroupGrowth {G : Type*} [Group G] :
    HasPolynomialSubgroupGrowth G ↔
      (∀ N : ℕ, (subgroupsOfIndexLe G N).Finite) ∧
        ∃ C ≥ 1, ∃ d : ℕ, ∀ {N : ℕ}, N ≠ 0 → cumulSubgroupGrowth G N ≤ C * N ^ d := by
  refine ⟨fun h ↦ ?_, fun ⟨hfin, C, hC, d, hbound⟩ ↦ ?_⟩
  · obtain ⟨C, hC, d, hbound⟩ := h.exists_subgroupGrowth_le_mul_pow
    refine ⟨HasFiniteSubgroupGrowth.finite_subgroupsOfIndexLe, C, hC, d + 1, fun {N} hN ↦ ?_⟩
    rw [cumulSubgroupGrowth_eq_sum_Icc]
    have hcard : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
    calc
      ∑ k ∈ Finset.Icc 1 N, subgroupGrowth G k
        ≤ ∑ _k ∈ Finset.Icc 1 N, C * N ^ d := Finset.sum_le_sum fun k hk ↦ by
          obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
          exact (hbound (by omega)).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hkN d))
      _ = N * (C * N ^ d) := by rw [Finset.sum_const, hcard, smul_eq_mul]
      _ = C * N ^ (d + 1) := by ring
  · have : HasFiniteSubgroupGrowth G :=
      hasFiniteSubgroupGrowth_iff_forall_subgroupsOfIndexLe.mpr hfin
    exact hasPolynomialSubgroupGrowth_iff.mpr ⟨this, C, hC, d, fun {n} hn ↦
      (subgroupGrowth_le_cumulSubgroupGrowth le_rfl).trans (hbound hn)⟩

/-- Polynomial subgroup growth is invariant under group isomorphism. -/
theorem hasPolynomialSubgroupGrowth_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    HasPolynomialSubgroupGrowth G ↔ HasPolynomialSubgroupGrowth H := by
  simp only [hasPolynomialSubgroupGrowth_iff, hasFiniteSubgroupGrowth_congr e,
    subgroupGrowth_congr e]

/-- Surjective homomorphic images of groups with polynomial subgroup growth have polynomial
subgroup growth. -/
theorem HasPolynomialSubgroupGrowth.of_surjective {G Q : Type*} [Group G] [Group Q]
    [HasPolynomialSubgroupGrowth G] (f : G →* Q) (hf : Function.Surjective f) :
    HasPolynomialSubgroupGrowth Q := by
  obtain ⟨C, hC, d, hG⟩ := HasPolynomialSubgroupGrowth.exists_subgroupGrowth_le_mul_pow (G := G)
  exact hasPolynomialSubgroupGrowth_iff.mpr ⟨HasFiniteSubgroupGrowth.of_surjective f hf,
    C, hC, d, fun {n} hn ↦ (subgroupGrowth_le_of_surjective f hf n).trans (hG hn)⟩

/-- Normal extensions by cyclic quotients preserve polynomial subgroup growth: if `N ◁ G`, `G ⧸ N`
is cyclic, and `HasPolynomialSubgroupGrowth N`, then `HasPolynomialSubgroupGrowth G`. -/
theorem HasPolynomialSubgroupGrowth.of_normal_quotient_isCyclic {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] [HasPolynomialSubgroupGrowth N] :
    HasPolynomialSubgroupGrowth G := by
  have : HasFiniteSubgroupGrowth G := HasFiniteSubgroupGrowth.of_normal_quotient_isCyclic N
  obtain ⟨_, C, hC, d, hcumul⟩ :=
    hasPolynomialSubgroupGrowth_iff_cumulSubgroupGrowth.mp ‹HasPolynomialSubgroupGrowth N›
  refine hasPolynomialSubgroupGrowth_iff.mpr ⟨this, C, hC, d + 2, fun {n} hn ↦ ?_⟩
  calc
    subgroupGrowth G n
      ≤ n ^ 2 * cumulSubgroupGrowth N n :=
        subgroupGrowth_le_sq_mul_cumulSubgroupGrowth_of_normal_quotient_isCyclic N hn
    _ ≤ n ^ 2 * (C * n ^ d) := Nat.mul_le_mul_left _ (hcumul hn)
    _ = C * n ^ (d + 2) := by ring

/-- Two-way finite-index permanence: for a finite-index subgroup `H ≤ G`, `G` has polynomial
subgroup growth iff `H` has polynomial subgroup growth. -/
theorem hasPolynomialSubgroupGrowth_iff_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] : HasPolynomialSubgroupGrowth G ↔ HasPolynomialSubgroupGrowth H := by
  refine ⟨fun hG ↦ ?_, fun hH ↦ ?_⟩
  · have : HasFiniteSubgroupGrowth H := (hasFiniteSubgroupGrowth_iff_of_finiteIndex H).mp
      hG.toHasFiniteSubgroupGrowth
    obtain ⟨C, hC, d, hbound⟩ := hG.exists_subgroupGrowth_le_mul_pow
    have hm0 : H.index ≠ 0 := Subgroup.index_ne_zero
    have hmpos : 0 < H.index := Nat.pos_of_ne_zero hm0
    refine hasPolynomialSubgroupGrowth_iff.mpr
      ⟨this, C * H.index ^ d, Nat.mul_le_mul hC (Nat.one_le_pow d H.index hmpos), d,
        fun {n} hn ↦ ?_⟩
    calc
      subgroupGrowth H n
        ≤ subgroupGrowth G (H.index * n) := subgroupGrowth_subgroup_le H n
      _ ≤ C * (H.index * n) ^ d := hbound (mul_ne_zero hm0 hn)
      _ = (C * H.index ^ d) * n ^ d := by ring
  · have : HasFiniteSubgroupGrowth G := (hasFiniteSubgroupGrowth_iff_of_finiteIndex H).mpr
      hH.toHasFiniteSubgroupGrowth
    obtain ⟨_, C, hC, d, hcumul⟩ := hasPolynomialSubgroupGrowth_iff_cumulSubgroupGrowth.mp hH
    refine hasPolynomialSubgroupGrowth_iff_cumulSubgroupGrowth.mpr
      ⟨HasFiniteSubgroupGrowth.finite_subgroupsOfIndexLe, C * 2 ^ H.index,
        Nat.mul_le_mul hC (Nat.one_le_pow H.index 2 (by decide)), d + H.index, fun {N} hN ↦ ?_⟩
    have h1N : 1 + N ≤ 2 * N := by omega
    calc
      cumulSubgroupGrowth G N
        ≤ cumulSubgroupGrowth H N * (1 + N) ^ H.index :=
          cumulSubgroupGrowth_le_mul_pow_of_finiteIndex H N
      _ ≤ (C * N ^ d) * (2 * N) ^ H.index :=
          Nat.mul_le_mul (hcumul hN) (Nat.pow_le_pow_left h1N H.index)
      _ = (C * 2 ^ H.index) * N ^ (d + H.index) := by ring

/-- Finite subgroup growth is an abstract commensurability invariant across arbitrary groups. -/
theorem IsAbstractlyCommensurable.hasFiniteSubgroupGrowth_iff {G₁ : Type u} [Group G₁]
    {G₂ : Type v} [Group G₂] (h : IsAbstractlyCommensurable G₁ G₂) :
    HasFiniteSubgroupGrowth G₁ ↔ HasFiniteSubgroupGrowth G₂ := by
  obtain ⟨H₁, H₂, _, _, ⟨e⟩⟩ := h
  rw [hasFiniteSubgroupGrowth_iff_of_finiteIndex H₁, hasFiniteSubgroupGrowth_congr e,
    ← hasFiniteSubgroupGrowth_iff_of_finiteIndex H₂]

/-- Polynomial subgroup growth is an abstract commensurability invariant across arbitrary groups. -/
theorem IsAbstractlyCommensurable.hasPolynomialSubgroupGrowth_iff {G₁ : Type u} [Group G₁]
    {G₂ : Type v} [Group G₂] (h : IsAbstractlyCommensurable G₁ G₂) :
    HasPolynomialSubgroupGrowth G₁ ↔ HasPolynomialSubgroupGrowth G₂ := by
  obtain ⟨H₁, H₂, _, _, ⟨e⟩⟩ := h
  rw [hasPolynomialSubgroupGrowth_iff_of_finiteIndex H₁, hasPolynomialSubgroupGrowth_congr e,
    ← hasPolynomialSubgroupGrowth_iff_of_finiteIndex H₂]

/-- Virtual polycyclicity is an abstract commensurability invariant across arbitrary groups. -/
theorem IsAbstractlyCommensurable.isVirtuallyPolycyclic_iff {G₁ : Type u} [Group G₁]
    {G₂ : Type v} [Group G₂] (h : IsAbstractlyCommensurable G₁ G₂) :
    IsVirtuallyPolycyclic G₁ ↔ IsVirtuallyPolycyclic G₂ := by
  obtain ⟨H₁, H₂, _, _, ⟨e⟩⟩ := h
  rw [isVirtuallyPolycyclic_iff_of_finiteIndex H₁, isVirtuallyPolycyclic_congr e,
    ← isVirtuallyPolycyclic_iff_of_finiteIndex H₂]

/-- Virtual commutativity is an abstract commensurability invariant across arbitrary groups. -/
theorem IsAbstractlyCommensurable.isVirtuallyCommutative_iff {G₁ : Type u} [Group G₁]
    {G₂ : Type v} [Group G₂] (h : IsAbstractlyCommensurable G₁ G₂) :
    IsVirtuallyCommutative G₁ ↔ IsVirtuallyCommutative G₂ := by
  obtain ⟨H₁, H₂, _, _, ⟨e⟩⟩ := h
  rw [isVirtuallyCommutative_iff_of_finiteIndex H₁, isVirtuallyCommutative_congr e,
    ← isVirtuallyCommutative_iff_of_finiteIndex H₂]

end EquivalenceAndPermanence

/-! ### Schreier Finite-Generation Equivalence Across Finite-Index Subgroups -/

section SchreierFG

/-- For any finite-index subgroup `H ≤ G`, `G` is finitely generated if and only if `H` is finitely
generated (combining Schreier's lemma `Subgroup.fg_of_index_ne_zero` with finite left-coset
lift generation). -/
theorem fg_iff_fg_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    Group.FG G ↔ Group.FG H := by
  refine ⟨fun _ ↦ inferInstance, fun hH ↦ ?_⟩
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  choose s hs using QuotientGroup.mk_surjective (s := H)
  obtain ⟨SH, hSH, hfinSH⟩ := Group.fg_iff.mp hH
  let S : Set G := (H.subtype '' SH) ∪ Set.range s
  refine Group.fg_iff.mpr
    ⟨S, eq_top_iff.mpr ?_, (hfinSH.image H.subtype).union (Set.finite_range s)⟩
  let K : Subgroup G := Subgroup.closure S
  have hHK : H ≤ K := by
    have hsub : Subgroup.closure SH ≤ K.comap H.subtype := by
      rw [Subgroup.closure_le]
      exact fun x hx ↦ Subgroup.subset_closure (Or.inl ⟨x, hx, rfl⟩)
    rw [hSH] at hsub
    exact fun h hh ↦ hsub (Subgroup.mem_top (⟨h, hh⟩ : H))
  intro g _
  have hrel : (s (g : G ⧸ H))⁻¹ * g ∈ H := QuotientGroup.eq.mp (hs (g : G ⧸ H))
  have hsK : s (g : G ⧸ H) ∈ K := Subgroup.subset_closure (Or.inr ⟨(g : G ⧸ H), rfl⟩)
  simpa [mul_assoc] using K.mul_mem hsK (hHK hrel)

/-- Finite generation is an abstract commensurability invariant across arbitrary groups. -/
theorem IsAbstractlyCommensurable.fg_iff {G₁ : Type u} [Group G₁] {G₂ : Type v} [Group G₂]
    (h : IsAbstractlyCommensurable G₁ G₂) : Group.FG G₁ ↔ Group.FG G₂ := by
  obtain ⟨H₁, H₂, _, _, ⟨e⟩⟩ := h
  rw [fg_iff_fg_of_finiteIndex H₁, fg_iff_fg_of_finiteIndex H₂]
  exact ⟨fun _ ↦ Group.fg_of_surjective (f := e.toMonoidHom) e.surjective,
    fun _ ↦ Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective⟩

end SchreierFG

/-! ### Segal's Theorem for Virtually Polycyclic and Virtually Nilpotent Groups -/

section SegalTheorem

/-- **Segal's theorem (polycyclic case)**: every polycyclic group has polynomial subgroup growth. -/
instance (priority := 100) instHasPolynomialSubgroupGrowthOfIsPolycyclic {G : Type*} [Group G]
    [IsPolycyclic G] : HasPolynomialSubgroupGrowth G := by
  obtain ⟨r, S, hS⟩ := IsPolycyclic.exists_isPolycyclicSeries (G := G)
  have hchain : ∀ j : Fin (r + 1), HasPolynomialSubgroupGrowth ↥(S j) := fun j ↦ by
    refine Fin.induction ?_ ?_ j
    · have : Subsingleton ↥(S 0) := (MulEquiv.subgroupCongr hS.bot_eq).toEquiv.subsingleton
      infer_instance
    · intro i ih
      let K : Subgroup ↥(S i.succ) := (S i.castSucc).subgroupOf (S i.succ)
      have : K.Normal := hS.normal_subgroupOf i
      have : IsCyclic (↥(S i.succ) ⧸ K) := hS.isCyclic_quotient i
      have : HasPolynomialSubgroupGrowth ↥K :=
        (hasPolynomialSubgroupGrowth_congr
          (Subgroup.subgroupOfEquivOfLe (hS.castSucc_le_succ i))).mpr ih
      exact HasPolynomialSubgroupGrowth.of_normal_quotient_isCyclic K
  exact (hasPolynomialSubgroupGrowth_congr
    ((MulEquiv.subgroupCongr hS.last_eq).trans Subgroup.topEquiv)).mp (hchain (Fin.last r))

/-- **Segal's theorem**: every virtually polycyclic group has polynomial subgroup growth. -/
instance (priority := 100) instHasPolynomialSubgroupGrowthOfIsVirtuallyPolycyclic {G : Type*}
    [Group G] [IsVirtuallyPolycyclic G] : HasPolynomialSubgroupGrowth G := by
  obtain ⟨H, _, _⟩ := IsVirtuallyPolycyclic.exists_finiteIndex_isPolycyclic (G := G)
  exact (hasPolynomialSubgroupGrowth_iff_of_finiteIndex H).mpr inferInstance

/-- Every finitely generated commutative group has polynomial subgroup growth. -/
theorem HasPolynomialSubgroupGrowth.of_commGroup_fg {G : Type*} [CommGroup G] [Group.FG G] :
    HasPolynomialSubgroupGrowth G := by
  have : IsPolycyclic G := IsPolycyclic.of_commGroup_fg
  infer_instance

/-- Every finitely generated nilpotent group has polynomial subgroup growth. -/
theorem HasPolynomialSubgroupGrowth.of_fg_isNilpotent {G : Type*} [Group G] [Group.FG G]
    [Group.IsNilpotent G] : HasPolynomialSubgroupGrowth G := by
  have : IsPolycyclic G := IsPolycyclic.of_fg_isNilpotent
  infer_instance

/-- Every finitely generated virtually nilpotent group is virtually polycyclic. -/
theorem IsVirtuallyPolycyclic.of_fg_isVirtuallyNilpotent {G : Type*} [Group G] [Group.FG G]
    (h : Group.IsVirtuallyNilpotent G) : IsVirtuallyPolycyclic G := by
  obtain ⟨N, _, _⟩ := h
  exact ⟨⟨N, inferInstance, IsPolycyclic.of_fg_isNilpotent⟩⟩

/-- Every finitely generated virtually nilpotent group has polynomial subgroup growth. -/
theorem HasPolynomialSubgroupGrowth.of_fg_isVirtuallyNilpotent {G : Type*} [Group G] [Group.FG G]
    (h : Group.IsVirtuallyNilpotent G) : HasPolynomialSubgroupGrowth G := by
  have : IsVirtuallyPolycyclic G := IsVirtuallyPolycyclic.of_fg_isVirtuallyNilpotent h
  infer_instance

end SegalTheorem

/-! ### Superexponential Obstruction for Free Groups and Pride's Large Groups -/

section LargeGroupObstruction

private lemma pow_le_add_factorial (m : ℕ) : ∀ k : ℕ, m ^ k ≤ (m + k).factorial
  | 0 => Nat.factorial_pos m
  | k + 1 => by
    rw [pow_succ', Nat.add_succ, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (pow_le_add_factorial m k)

/-- Non-abelian finitely generated free groups `FreeGroup (Fin r)` (`2 ≤ r`) do not have polynomial
subgroup growth, because `a_n(F_r) ≥ (n!)^{r - 1} ≥ n!` grows superexponentially. -/
theorem not_hasPolynomialSubgroupGrowth_freeGroup {r : ℕ} (hr : 2 ≤ r) :
    ¬ HasPolynomialSubgroupGrowth (FreeGroup (Fin r)) := by
  intro h
  obtain ⟨C, hC, d, hbound⟩ := h.exists_subgroupGrowth_le_mul_pow
  let m : ℕ := C * 2 ^ d + d + 1
  have hm0 : 0 < m := by positivity
  have hn0 : 2 * m ≠ 0 := by omega
  have h1 : m * m ^ d ≤ (2 * m).factorial := by
    calc m * m ^ d = m ^ (d + 1) := by rw [pow_succ']
      _ ≤ m ^ m := Nat.pow_le_pow_right hm0 (by omega)
      _ ≤ (m + m).factorial := pow_le_add_factorial m m
      _ = (2 * m).factorial := by rw [two_mul]
  have h2 : (2 * m).factorial ≤ C * (2 * m) ^ d := by
    calc (2 * m).factorial = ((2 * m).factorial) ^ 1 := (pow_one _).symm
      _ ≤ ((2 * m).factorial) ^ (r - 1) :=
        Nat.pow_le_pow_right (Nat.factorial_pos _) (by omega)
      _ ≤ subgroupGrowth (FreeGroup (Fin r)) (2 * m) :=
        factorial_pow_pred_le_subgroupGrowth_freeGroup (by omega) hn0
      _ ≤ C * (2 * m) ^ d := hbound hn0
  have hle : m * m ^ d ≤ (C * 2 ^ d) * m ^ d :=
    h1.trans (h2.trans_eq (by rw [mul_pow, ← mul_assoc]))
  have hmle : m ≤ C * 2 ^ d := Nat.le_of_mul_le_mul_right hle (by positivity)
  omega

/-- No free group `FreeGroup B` on a finite basis `B` with `2 ≤ Fintype.card B` has polynomial
subgroup growth. -/
theorem not_hasPolynomialSubgroupGrowth_freeGroup_of_two_le_card {B : Type*} [Fintype B]
    (hB : 2 ≤ Fintype.card B) : ¬ HasPolynomialSubgroupGrowth (FreeGroup B) := by
  intro h
  classical
  exact not_hasPolynomialSubgroupGrowth_freeGroup hB
    ((hasPolynomialSubgroupGrowth_congr (FreeGroup.freeGroupCongr (Fintype.equivFin B))).mp h)

/-- **Pride's large-group obstruction**: no large group `G` (`[Group.IsLarge G]`) has polynomial
subgroup growth. -/
theorem IsLarge.not_hasPolynomialSubgroupGrowth {G : Type*} [Group G] [IsLarge G] :
    ¬ HasPolynomialSubgroupGrowth G := by
  intro hG
  obtain ⟨H, _, π, hπ⟩ := isLarge_iff.mp ‹IsLarge G›
  have : HasPolynomialSubgroupGrowth H := (hasPolynomialSubgroupGrowth_iff_of_finiteIndex H).mp hG
  have : HasPolynomialSubgroupGrowth (FreeGroup (Fin 2)) :=
    HasPolynomialSubgroupGrowth.of_surjective π hπ
  exact not_hasPolynomialSubgroupGrowth_freeGroup (by decide : 2 ≤ 2) inferInstance

end LargeGroupObstruction

end Group

/-! ### Strict Separation of Subgroup Growth and Structural Regimes -/

namespace DihedralGroup

/-- Every dihedral group `DihedralGroup n` (including the infinite dihedral group `DihedralGroup 0`)
is virtually commutative via its index-`2` cyclic rotation subgroup
`TauCeti.dihedralRotations n`. -/
instance instIsVirtuallyCommutative (n : ℕ) : Group.IsVirtuallyCommutative (DihedralGroup n) :=
  ⟨⟨TauCeti.dihedralRotations n, inferInstance,
    (TauCeti.isCyclic_dihedralRotations n).isMulCommutative⟩⟩

/-- The infinite dihedral group `DihedralGroup 0` is not nilpotent, as its center is trivial while
it is nontrivial. -/
theorem not_isNilpotent_zero : ¬ Group.IsNilpotent (DihedralGroup 0) := by
  rintro ⟨n, hn⟩
  have hbot : ∀ k : ℕ, Subgroup.upperCentralSeries (DihedralGroup 0) k = ⊥ := fun k ↦ by
    induction k with
    | zero => exact Subgroup.upperCentralSeries_zero (DihedralGroup 0)
    | succ k ih =>
      ext x
      rw [Subgroup.mem_upperCentralSeries_succ_iff, ih]
      simp only [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      have hcomm : (∀ y : DihedralGroup 0, x * y = y * x) ↔
          x ∈ Subgroup.center (DihedralGroup 0) :=
        (forall_congr' fun _ ↦ eq_comm).trans Subgroup.mem_center_iff.symm
      rw [hcomm, DihedralGroup.center_eq_bot_of_zero, Subgroup.mem_bot]
  rw [hbot n] at hn
  have hsr : DihedralGroup.sr (0 : ZMod 0) ∈ (⊥ : Subgroup (DihedralGroup 0)) :=
    hn.symm ▸ Subgroup.mem_top _
  exact TauCeti.dihedralSr_ne_one 0 (Subgroup.mem_bot.mp hsr)

end DihedralGroup

namespace Group

section RegimeSeparation

/-- Cumulative subgroup growth of `Multiplicative ℤ` is unbounded (`s_N(ℤ) = N`). -/
theorem unbounded_cumulSubgroupGrowth_multiplicative_int :
    ∀ M : ℕ, ∃ N : ℕ, M ≤ cumulSubgroupGrowth (Multiplicative ℤ) N :=
  fun M ↦ ⟨M, by simp⟩

/-- **Regime (a)** (`Multiplicative ℤ`): finitely generated, commutative, nilpotent, polycyclic,
and of unbounded polynomial subgroup growth. -/
theorem regime_multiplicative_int :
    Group.FG (Multiplicative ℤ) ∧
      IsMulCommutative (Multiplicative ℤ) ∧
      Group.IsNilpotent (Multiplicative ℤ) ∧
      IsPolycyclic (Multiplicative ℤ) ∧
      HasPolynomialSubgroupGrowth (Multiplicative ℤ) ∧
      (∀ n : ℕ, n ≠ 0 → subgroupGrowth (Multiplicative ℤ) n = 1) ∧
      ∀ M : ℕ, ∃ N : ℕ, M ≤ cumulSubgroupGrowth (Multiplicative ℤ) N :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ hn ↦ subgroupGrowth_multiplicative_int hn,
    unbounded_cumulSubgroupGrowth_multiplicative_int⟩

/-- `Multiplicative ℤ` and `DihedralGroup 0` are abstractly commensurable (via the index-`2`
rotation subgroup `TauCeti.dihedralRotations 0 ≃* Multiplicative ℤ`), providing a non-isomorphic
`[Nontrivial]` positive witness for `Group.IsAbstractlyCommensurable`. -/
theorem isAbstractlyCommensurable_multiplicative_int_dihedralGroup_zero :
    IsAbstractlyCommensurable (Multiplicative ℤ) (DihedralGroup 0) :=
  ⟨⊤, TauCeti.dihedralRotations 0, inferInstance, inferInstance,
    ⟨Subgroup.topEquiv.trans (TauCeti.dihedralRotationsMulEquiv 0).symm⟩⟩

/-- **Regime (b)** (`DihedralGroup 0`): finitely generated, polycyclic, virtually commutative, and
of polynomial subgroup growth, yet neither commutative nor nilpotent. -/
theorem regime_dihedralGroup_zero :
    Group.FG (DihedralGroup 0) ∧
      IsPolycyclic (DihedralGroup 0) ∧
      IsVirtuallyCommutative (DihedralGroup 0) ∧
      HasPolynomialSubgroupGrowth (DihedralGroup 0) ∧
      ¬ IsMulCommutative (DihedralGroup 0) ∧
      ¬ Group.IsNilpotent (DihedralGroup 0) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    DihedralGroup.not_isMulCommutative_zero, DihedralGroup.not_isNilpotent_zero⟩

/-- Because `ℚ` is divisible, `Multiplicative ℚ` has no subgroups of finite index `n ≥ 2`. -/
theorem subgroupsOfIndex_multiplicative_rat_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    subgroupsOfIndex (Multiplicative ℚ) n = ∅ := by
  ext H
  simp only [mem_subgroupsOfIndex_iff, Set.mem_empty_iff_false, iff_false]
  intro hH
  have : H.FiniteIndex := ⟨by omega⟩
  have : Finite (Multiplicative ℚ ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htop : H = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    let q : ℚ := Multiplicative.toAdd x
    let y : Multiplicative ℚ := Multiplicative.ofAdd (q / (n : ℚ))
    have hyn : y ^ n = x := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_div_cancel₀ q hn0, ofAdd_toAdd]
    have hqpow : ((y : Multiplicative ℚ ⧸ H) ^ n) = 1 := by
      rw [← hH, H.index_eq_card]
      exact pow_card_eq_one'
    rw [← hyn, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hqpow]
  rw [htop, Subgroup.index_top] at hH
  omega

/-- For every `n ≥ 2`, `subgroupGrowth (Multiplicative ℚ) n = 0`. -/
theorem subgroupGrowth_multiplicative_rat_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    subgroupGrowth (Multiplicative ℚ) n = 0 := by
  rw [subgroupGrowth_of_ne_zero (by omega), subgroupsOfIndex_multiplicative_rat_of_two_le hn,
    Nat.card_coe_set_eq, Set.ncard_empty]

/-- The divisible group `Multiplicative ℚ` has bounded polynomial subgroup growth (`a_1 = 1` and
`a_n = 0` for `n ≥ 2`). -/
instance instHasPolynomialSubgroupGrowthMultiplicativeRat :
    HasPolynomialSubgroupGrowth (Multiplicative ℚ) where
  finite_subgroupsOfIndex {n} hn := by
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · rw [subgroupsOfIndex_one]
      exact Set.finite_singleton ⊤
    · rw [subgroupsOfIndex_multiplicative_rat_of_two_le hn2]
      exact Set.finite_empty
  exists_subgroupGrowth_le_mul_pow := ⟨1, le_rfl, 0, fun {n} hn ↦ by
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · simp
    · simp [subgroupGrowth_multiplicative_rat_of_two_le hn2]⟩

/-- For every positive cutoff `N ≠ 0`, `cumulSubgroupGrowth (Multiplicative ℚ) N = 1`. -/
theorem cumulSubgroupGrowth_multiplicative_rat {N : ℕ} (hN : N ≠ 0) :
    cumulSubgroupGrowth (Multiplicative ℚ) N = 1 := by
  rw [cumulSubgroupGrowth_eq_sum_Icc, Finset.sum_eq_single 1]
  · exact subgroupGrowth_one
  · intro k hk hk1
    obtain ⟨hk_ge, _⟩ := Finset.mem_Icc.mp hk
    exact subgroupGrowth_multiplicative_rat_of_two_le (by omega)
  · intro h1
    exact False.elim (h1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))

/-- The multiplicative group `Multiplicative ℚ` of rational numbers is not finitely generated. -/
theorem not_fg_multiplicative_rat : ¬ Group.FG (Multiplicative ℚ) := by
  intro hfg
  have : AddGroup.FG ℚ := AddGroup.fg_iff_mul_fg.mpr hfg
  obtain ⟨S, hS⟩ := AddGroup.exists_of_isAddFG ℚ
  let D : ℕ := ∏ q ∈ S, q.den
  have hDpos : 0 < D := Finset.prod_pos fun q _ ↦ q.den_pos
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  let φ : ℚ →+ ℚ := AddMonoidHom.mulLeft (D : ℚ)
  let L : AddSubgroup ℚ := (Int.castAddHom ℚ).range.comap φ
  have hle : (⊤ : AddSubgroup ℚ) ≤ L := by
    rw [← hS, AddSubgroup.closure_le]
    intro q hq
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun r : ℚ ↦ r.den) hq
    have hDk : (D : ℚ) = (q.den : ℚ) * (k : ℚ) := by exact_mod_cast hk
    refine ⟨(k : ℤ) * q.num, ?_⟩
    change (((k : ℤ) * q.num : ℤ) : ℚ) = (D : ℚ) * q
    push_cast
    calc (k : ℚ) * (q.num : ℚ) = (k : ℚ) * (q * (q.den : ℚ)) := by rw [Rat.mul_den_eq_num]
      _ = ((q.den : ℚ) * (k : ℚ)) * q := by ring
      _ = (D : ℚ) * q := by rw [← hDk]
  obtain ⟨z, hz⟩ := hle (AddSubgroup.mem_top ((1 : ℚ) / (2 * (D : ℚ))))
  change (z : ℚ) = (D : ℚ) * ((1 : ℚ) / (2 * (D : ℚ))) at hz
  have h2z : ((2 * z : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast
    rw [hz]
    field_simp [hD0]
  have := Int.cast_injective h2z
  omega

/-- `Multiplicative ℚ` is not polycyclic. -/
theorem not_isPolycyclic_multiplicative_rat : ¬ IsPolycyclic (Multiplicative ℚ) :=
  fun _ ↦ not_fg_multiplicative_rat IsPolycyclic.fg

/-- `Multiplicative ℚ` is not virtually polycyclic. -/
theorem not_isVirtuallyPolycyclic_multiplicative_rat :
    ¬ IsVirtuallyPolycyclic (Multiplicative ℚ) := by
  rintro ⟨H, _, _⟩
  exact not_fg_multiplicative_rat ((fg_iff_fg_of_finiteIndex H).mpr IsPolycyclic.fg)

/-- **Regime (c) and Lubotzky–Mann–Segal sharpness witness** (`Multiplicative ℚ`): has bounded
polynomial subgroup growth (`s_N(ℚ) = 1` for `N ≠ 0` and no subgroups of index `n ≥ 2`), yet fails
finite generation, polycyclicity, virtual polycyclicity, and residual finiteness. -/
theorem regime_multiplicative_rat :
    subgroupsOfIndex (Multiplicative ℚ) 1 = {⊤} ∧
      (∀ n : ℕ, 2 ≤ n → subgroupsOfIndex (Multiplicative ℚ) n = ∅) ∧
      (∀ N : ℕ, N ≠ 0 → cumulSubgroupGrowth (Multiplicative ℚ) N = 1) ∧
      HasPolynomialSubgroupGrowth (Multiplicative ℚ) ∧
      ¬ Group.FG (Multiplicative ℚ) ∧
      ¬ IsPolycyclic (Multiplicative ℚ) ∧
      ¬ IsVirtuallyPolycyclic (Multiplicative ℚ) ∧
      ¬ ResiduallyFinite (Multiplicative ℚ) :=
  ⟨subgroupsOfIndex_one, fun _ hn ↦ subgroupsOfIndex_multiplicative_rat_of_two_le hn,
    fun _ hN ↦ cumulSubgroupGrowth_multiplicative_rat hN, inferInstance,
    not_fg_multiplicative_rat, not_isPolycyclic_multiplicative_rat,
    not_isVirtuallyPolycyclic_multiplicative_rat, not_residuallyFinite_multiplicative_rat⟩

/-- `FreeGroup (Fin 2)` is not virtually polycyclic. -/
theorem not_isVirtuallyPolycyclic_freeGroup_two : ¬ IsVirtuallyPolycyclic (FreeGroup (Fin 2)) :=
  fun _ ↦ not_hasPolynomialSubgroupGrowth_freeGroup (by decide : 2 ≤ 2) inferInstance

/-- `FreeGroup (Fin 2)` is not virtually commutative. -/
theorem not_isVirtuallyCommutative_freeGroup_two : ¬ IsVirtuallyCommutative (FreeGroup (Fin 2)) :=
  fun _ ↦ not_hasPolynomialSubgroupGrowth_freeGroup (by decide : 2 ≤ 2)
    (HasPolynomialSubgroupGrowth.of_fg_isVirtuallyNilpotent
      IsVirtuallyCommutative.isVirtuallyNilpotent)

/-- `Multiplicative ℤ` and `FreeGroup (Fin 2)` are not abstractly commensurable, providing a
`[Nontrivial]` negative witness for `Group.IsAbstractlyCommensurable`. -/
theorem not_isAbstractlyCommensurable_multiplicative_int_freeGroup_two :
    ¬ IsAbstractlyCommensurable (Multiplicative ℤ) (FreeGroup (Fin 2)) :=
  fun h ↦ not_hasPolynomialSubgroupGrowth_freeGroup (by decide : 2 ≤ 2)
    (h.hasPolynomialSubgroupGrowth_iff.mp inferInstance)

/-- **Regime (d)** (`FreeGroup (Fin 2)`): finitely generated with finite subgroup growth, yet
failing polynomial subgroup growth. -/
theorem regime_freeGroup_two :
    Group.FG (FreeGroup (Fin 2)) ∧
      HasFiniteSubgroupGrowth (FreeGroup (Fin 2)) ∧
      ¬ HasPolynomialSubgroupGrowth (FreeGroup (Fin 2)) :=
  ⟨inferInstance, inferInstance, not_hasPolynomialSubgroupGrowth_freeGroup (by decide : 2 ≤ 2)⟩

/-- `ℕ → Multiplicative (ZMod 2)` does not have polynomial subgroup growth. -/
theorem not_hasPolynomialSubgroupGrowth_pi_nat_zmod_two :
    ¬ HasPolynomialSubgroupGrowth (ℕ → Multiplicative (ZMod 2)) :=
  fun h ↦ not_hasFiniteSubgroupGrowth_pi_nat_zmod_two h.toHasFiniteSubgroupGrowth

/-- **Regime (e)** (`ℕ → Multiplicative (ZMod 2)`): commutative and nilpotent, yet failing both
finite subgroup growth and polynomial subgroup growth. -/
theorem regime_pi_nat_zmod_two :
    IsMulCommutative (ℕ → Multiplicative (ZMod 2)) ∧
      Group.IsNilpotent (ℕ → Multiplicative (ZMod 2)) ∧
      ¬ HasFiniteSubgroupGrowth (ℕ → Multiplicative (ZMod 2)) ∧
      ¬ HasPolynomialSubgroupGrowth (ℕ → Multiplicative (ZMod 2)) :=
  ⟨inferInstance, inferInstance, not_hasFiniteSubgroupGrowth_pi_nat_zmod_two,
    not_hasPolynomialSubgroupGrowth_pi_nat_zmod_two⟩

end RegimeSeparation

end Group

end
