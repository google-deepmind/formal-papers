module

public import PaperLib.GroupTheory.Index.NormalCore
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.CompleteSublattice
public import Mathlib.Order.ModularLattice

import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Algebra.Group.Subgroup.ModularLaw

/-!
# The Complete Modular Sublattice of Normal Subgroups and Adjoint Reflections

For any group $G$, arbitrary suprema (`sSup`, `⨆`) and arbitrary infima (`sInf`, `⨅`) of normal
subgroups in `Subgroup G` remain normal, so the normal subgroups assemble into a complete
sublattice `Subgroup.normalSublattice G: CompleteSublattice (Subgroup G)`. Because the subgroup
join of two normal subgroups coincides with their pointwise set product, Dedekind's modular law
makes `Subgroup.normalSublattice G` a modular lattice, canonically order-isomorphic to the lattice
`Con G` of multiplicative congruence relations on $G$.

The forgetful inclusion `Subgroup.normalSublattice G → Subgroup G` admits both a left adjoint
(`Subgroup.normalClosureSubgroup`, forming a `GaloisInsertion`) and a right adjoint
(`Subgroup.normalCoreSubgroup`, forming a `GaloisCoinsertion`), inducing the closure operator
`Subgroup.normalClosureOperator G: ClosureOperator (Subgroup G)` whose closed elements are
precisely the normal subgroups of $G$. Consequently, normal closure commutes with arbitrary joins
and normal core commutes with arbitrary meets on `Subgroup G`.

Along group homomorphisms $f: G \to G'$, normality reflects across saturated surjective images
($\ker f \le H$) and across injective images inside the range $f(G)$, surjective preimages and
images commute with normal closure and normal core, preimage induces a contravariant `sInfHom`
`Subgroup.normalSublatticeComap f`, and for any normal subgroup $N \trianglelefteq G$ the Fourth
Isomorphism Theorem restricts to an explicit order isomorphism
`QuotientGroup.normalSublatticeOrderIsoIci N` between `Subgroup.normalSublattice (G ⧸ N)` and the
principal filter of normal subgroups of $G$ containing $N$.

## Main declarations

- `Subgroup.normal_sInf`: closure of `Subgroup.Normal` under arbitrary setwise infima `sInf`
  (complementing Mathlib's `Subgroup.normal_iInf_normal`, `Subgroup.iSup_normal`,
  `Subgroup.biSup_normal`, and `Subgroup.sSup_normal`).
- `Subgroup.normalSublattice`, `Subgroup.instNormalCoeNormalSublattice`,
  `Subgroup.instIsModularLatticeNormalSublattice`, `Subgroup.normalSublatticeOrderIsoCon`: the
  complete modular sublattice of normal subgroups of $G$ and its order isomorphism with `Con G`.
- `Subgroup.normalClosureSubgroup`, `Subgroup.normalCoreSubgroup`,
  `Subgroup.giNormalClosureSubgroup`, `Subgroup.gciNormalCoreSubgroup`,
  `Subgroup.normalClosureOperator`: left-adjoint normal-closure `GaloisInsertion`, right-adjoint
  normal-core `GaloisCoinsertion`, and bundled `ClosureOperator` on `Subgroup G`.
- `Subgroup.normal_iff_normalClosure_eq_self`, `Subgroup.normal_iff_normalCore_eq_self`,
  `Subgroup.normal_iff_normalClosure_eq_normalCore`, `Subgroup.normalClosure_sup`,
  `Subgroup.normalClosure_iSup`, `Subgroup.normalClosure_sSup`, `Subgroup.normalCore_inf`,
  `Subgroup.normalCore_iInf`, `Subgroup.normalCore_sInf`: normality characterizations and join/meet
  preservation laws for `Subgroup.normalClosure` and `Subgroup.normalCore`.
- `Subgroup.normal_map_iff_of_surjective_of_ker_le`,
  `Subgroup.normal_subgroupOf_range_map_iff_of_injective`,
  `Subgroup.comap_normalCore_of_surjective`, `Subgroup.map_normalClosure_subgroup_of_surjective`,
  `Subgroup.comap_normalClosure_of_surjective`, `Subgroup.normalSublatticeComap`: homomorphism
  normality reflection, surjective exactness for normal core and normal closure, and contravariant
  `sInfHom` pullback on `Subgroup.normalSublattice`.
- `QuotientGroup.normalSublatticeOrderIsoIci`, `QuotientGroup.comap_mk'_normalCore`,
  `QuotientGroup.map_mk'_normalClosure`, `QuotientGroup.comap_mk'_normalClosure`: the Fourth
  Isomorphism Theorem for normal subgroup lattices and quotient reflection exactness.
- `Subgroup.not_mem_normalSublattice_zpowers_swap_fin_three`,
  `Subgroup.normalCore_zpowers_swap_fin_three`, `Subgroup.normalClosure_zpowers_swap_fin_three`,
  `Subgroup.mem_normalSublattice_ker_sign_fin_three`: concrete non-vacuity and separation witnesses
  on `Equiv.Perm (Fin 3)`.

## Source correspondence

-
  `Subgroup.normalSublattice`, `Subgroup.normalSublattice_def`,
  `Subgroup.mem_normalSublattice_iff`, `Subgroup.instNormalCoeNormalSublattice`,
  `Subgroup.normalClosureSubgroup`, `Subgroup.normalClosureSubgroup_def`,
  `Subgroup.coe_normalClosureSubgroup`, `Subgroup.normalCoreSubgroup`,
  `Subgroup.normalCoreSubgroup_def`, `Subgroup.coe_normalCoreSubgroup`,
  `Subgroup.normalClosureOperator`, `Subgroup.normalClosureOperator_def`,
  `Subgroup.normalClosureOperator_apply`, `Subgroup.isClosed_normalClosureOperator_iff`,
  `Subgroup.not_mem_normalSublattice_zpowers_swap_fin_three`,
  `Subgroup.normalCore_zpowers_swap_fin_three`, `Subgroup.normalClosure_zpowers_swap_fin_three`,
  `Subgroup.mem_normalSublattice_ker_sign_fin_three`, `Subgroup.ker_sign_fin_three_ne_bot`,
  `Subgroup.ker_sign_fin_three_ne_top`, `Subgroup.exists_not_mem_normalSublattice_perm_fin_three`,
  `Subgroup.exists_proper_nontrivial_mem_normalSublattice_perm_fin_three`.
-
  `Subgroup.normal_sInf` (together with Mathlib's `Subgroup.iSup_normal`,
  `Subgroup.biSup_normal`, `Subgroup.sSup_normal`, and `Subgroup.normal_iInf_normal`),
  `Subgroup.instIsModularLatticeNormalSublattice`, `Subgroup.normalSublatticeOrderIsoCon`,
  `Subgroup.normalSublatticeOrderIsoCon_def`, `Subgroup.normalSublatticeOrderIsoCon_apply`,
  `Subgroup.coe_normalSublatticeOrderIsoCon_symm_apply`.
-
  `Subgroup.giNormalClosureSubgroup`, `Subgroup.normalClosureSubgroup_le_iff`,
  `Subgroup.normalClosureSubgroup_coe`, `Subgroup.gciNormalCoreSubgroup`,
  `Subgroup.coe_le_iff_le_normalCoreSubgroup`, `Subgroup.normalCoreSubgroup_coe`,
  `Subgroup.normal_iff_normalClosure_eq_self`, `Subgroup.normal_iff_normalCore_eq_self`,
  `Subgroup.normal_iff_normalClosure_eq_normalCore`, `Subgroup.normalClosure_sup`,
  `Subgroup.normalClosure_iSup`, `Subgroup.normalClosure_sSup`, `Subgroup.normalCore_inf`,
  `Subgroup.normalCore_iInf`, `Subgroup.normalCore_sInf`, `Subgroup.normalCore_bot`,
  `Subgroup.normalCore_top`, `Subgroup.normalClosure_singleton_one`,
  `Subgroup.normalClosure_univ`, `Subgroup.normalClosure_bot`, `Subgroup.normalClosure_top`.
-
  `Subgroup.normal_map_iff_of_surjective_of_ker_le`,
  `Subgroup.normal_subgroupOf_range_map_iff_of_injective`,
  `Subgroup.comap_normalCore_of_surjective`,
  `Subgroup.map_normalClosure_subgroup_of_surjective`,
  `Subgroup.comap_normalClosure_of_surjective`,
  `Subgroup.normalSublatticeComap`, `Subgroup.normalSublatticeComap_def`,
  `Subgroup.coe_normalSublatticeComap_apply`, `Subgroup.normalSublatticeComap_id`,
  `Subgroup.normalSublatticeComap_comp`.
-
  `QuotientGroup.normalSublatticeOrderIsoIci`, `QuotientGroup.normalSublatticeOrderIsoIci_def`,
  `QuotientGroup.coe_normalSublatticeOrderIsoIci_apply`,
  `QuotientGroup.coe_normalSublatticeOrderIsoIci_symm_apply`,
  `QuotientGroup.comap_mk'_normalCore`, `QuotientGroup.map_mk'_normalClosure`,
  `QuotientGroup.comap_mk'_normalClosure`.

## References

* Sekhar Jyoti Baishya, *On Leinster groups of order pqrs*, arXiv:1911.04829 (2019) (source
  licensed under CC0 1.0).
-/

public section

open scoped Pointwise

namespace Subgroup

section NormalCompleteModularSublattice

variable {G : Type*} [Group G]

/-- The infimum `sInf S` of any set `S` of normal subgroups of `G` is normal. -/
theorem normal_sInf {S : Set (Subgroup G)} (hS : ∀ H ∈ S, H.Normal) :
    (sInf S).Normal := by
  rw [sInf_eq_iInf']
  exact normal_iInf_normal fun H ↦ hS H.val H.property

variable (G) in
/-- The complete sublattice of `Subgroup G` consisting of all normal subgroups of `G`. -/
def normalSublattice : CompleteSublattice (Subgroup G) :=
  CompleteSublattice.mk' {N : Subgroup G | N.Normal}
    (fun _ hS ↦ sSup_normal _ fun _ hH ↦ hS hH)
    (fun _ hS ↦ normal_sInf fun _ hH ↦ hS hH)

variable (G) in
/-- Definitional expansion of `Subgroup.normalSublattice`. -/
theorem normalSublattice_def :
    normalSublattice G =
      CompleteSublattice.mk' {N : Subgroup G | N.Normal}
        (fun _ hS ↦ sSup_normal _ fun _ hH ↦ hS hH)
        (fun _ hS ↦ normal_sInf fun _ hH ↦ hS hH) := by
  rfl

/-- A subgroup `N : Subgroup G` belongs to `Subgroup.normalSublattice G` if and only if `N` is
normal in `G`. -/
@[simp, grind =]
theorem mem_normalSublattice_iff {N : Subgroup G} :
    N ∈ normalSublattice G ↔ N.Normal := by
  rfl

/-- Every element of `Subgroup.normalSublattice G` coerces to a normal subgroup of `G`. -/
instance instNormalCoeNormalSublattice (N : normalSublattice G) : (N : Subgroup G).Normal :=
  mem_normalSublattice_iff.mp N.property

/-- The complete sublattice `Subgroup.normalSublattice G` of normal subgroups of `G` is modular:
whenever `x ≤ z` in `Subgroup.normalSublattice G`, `(x ⊔ y) ⊓ z ≤ x ⊔ (y ⊓ z)`. -/
instance instIsModularLatticeNormalSublattice : IsModularLattice (normalSublattice G) where
  sup_inf_le_assoc_of_le := fun {x} y {z} hxz ↦ by
    change ((x : Subgroup G) ⊔ (y : Subgroup G)) ⊓ (z : Subgroup G) ≤
      (x : Subgroup G) ⊔ (y : Subgroup G) ⊓ (z : Subgroup G)
    have hmul : (((y : Subgroup G) ⊔ (x : Subgroup G) : Subgroup G) : Set G) =
        (y : Set G) * (x : Set G) := mul_normal (y : Subgroup G) (x : Subgroup G)
    have hmod := inf_sup_assoc_of_le (K := (z : Subgroup G)) hmul hxz
    rw [sup_comm (x : Subgroup G) (y : Subgroup G), inf_comm _ (z : Subgroup G), ← hmod,
      sup_comm, inf_comm (z : Subgroup G) (y : Subgroup G)]

variable (G) in
/-- The canonical order isomorphism between the complete modular lattice
`Subgroup.normalSublattice G` of normal subgroups of `G` and the lattice `Con G` of multiplicative
congruences on `G`. -/
def normalSublatticeOrderIsoCon : normalSublattice G ≃o Con G where
  toFun N := Subgroup.orderIsoCon ⟨(N : Subgroup G), inferInstance⟩
  invFun c := ⟨(Subgroup.orderIsoCon.symm c : Subgroup G),
    mem_normalSublattice_iff.mpr (Subgroup.orderIsoCon.symm c).property⟩
  left_inv N := Subtype.ext <| congrArg Subtype.val
    (Subgroup.orderIsoCon.left_inv ⟨(N : Subgroup G), inferInstance⟩)
  right_inv c := Subgroup.orderIsoCon.right_inv c
  map_rel_iff' := @fun A B ↦
    Subgroup.orderIsoCon.map_rel_iff (a := ⟨(A : Subgroup G), inferInstance⟩)
      (b := ⟨(B : Subgroup G), inferInstance⟩)

/-- Definitional identification of `Subgroup.normalSublatticeOrderIsoCon G` on elements with
`Subgroup.orderIsoCon`. -/
theorem normalSublatticeOrderIsoCon_def (N : normalSublattice G) :
    normalSublatticeOrderIsoCon G N = Subgroup.orderIsoCon ⟨(N : Subgroup G), inferInstance⟩ := by
  rfl

/-- Forward evaluation of `Subgroup.normalSublatticeOrderIsoCon G` sends a normal subgroup `N` to
its quotient congruence `QuotientGroup.con (N : Subgroup G)`. -/
@[simp, grind =]
theorem normalSublatticeOrderIsoCon_apply (N : normalSublattice G) :
    normalSublatticeOrderIsoCon G N = QuotientGroup.con (N : Subgroup G) := by
  rfl

/-- Inverse evaluation of `Subgroup.normalSublatticeOrderIsoCon G` sends a multiplicative
congruence `c : Con G` to its normal kernel subgroup `c.subgroup`. -/
@[simp, grind =]
theorem coe_normalSublatticeOrderIsoCon_symm_apply (c : Con G) :
    ((normalSublatticeOrderIsoCon G).symm c : Subgroup G) = c.subgroup := by
  rfl

end NormalCompleteModularSublattice

section AdjointReflections

variable {G : Type*} [Group G]

/-- Subgroup-level normal closure reflection sending `H : Subgroup G` to its normal closure viewed
as an element of `Subgroup.normalSublattice G`. -/
def normalClosureSubgroup (H : Subgroup G) : normalSublattice G :=
  ⟨normalClosure (H : Set G), mem_normalSublattice_iff.mpr normalClosure_normal⟩

/-- Definitional expansion of `Subgroup.normalClosureSubgroup`. -/
theorem normalClosureSubgroup_def (H : Subgroup G) :
    H.normalClosureSubgroup =
      ⟨normalClosure (H : Set G), mem_normalSublattice_iff.mpr normalClosure_normal⟩ := by
  rfl

/-- Coercing `H.normalClosureSubgroup` to `Subgroup G` recovers `normalClosure (H : Set G)`. -/
@[simp, grind =]
theorem coe_normalClosureSubgroup (H : Subgroup G) :
    (H.normalClosureSubgroup : Subgroup G) = normalClosure (H : Set G) := by
  rfl

/-- Subgroup-level normal core reflection sending `H : Subgroup G` to its normal core viewed as an
element of `Subgroup.normalSublattice G`. -/
def normalCoreSubgroup (H : Subgroup G) : normalSublattice G :=
  ⟨H.normalCore, mem_normalSublattice_iff.mpr H.normalCore_normal⟩

/-- Definitional expansion of `Subgroup.normalCoreSubgroup`. -/
theorem normalCoreSubgroup_def (H : Subgroup G) :
    H.normalCoreSubgroup = ⟨H.normalCore, mem_normalSublattice_iff.mpr H.normalCore_normal⟩ := by
  rfl

/-- Coercing `H.normalCoreSubgroup` to `Subgroup G` recovers `H.normalCore`. -/
@[simp, grind =]
theorem coe_normalCoreSubgroup (H : Subgroup G) :
    (H.normalCoreSubgroup : Subgroup G) = H.normalCore := by
  rfl

variable (G) in
/-- `Subgroup.normalClosureSubgroup` and the forgetful inclusion
`Subtype.val : normalSublattice G → Subgroup G` form a Galois insertion. -/
def giNormalClosureSubgroup :
    GaloisInsertion (normalClosureSubgroup (G := G)) Subtype.val where
  choice H _ := H.normalClosureSubgroup
  gc _ _ := normalClosure_subset_iff.symm
  le_l_u N := le_of_eq (Subtype.ext (normalClosure_eq_self (N : Subgroup G)).symm)
  choice_eq _ _ := rfl

/-- Left-adjunction law for `Subgroup.normalClosureSubgroup`: `H.normalClosureSubgroup ≤ N` in
`Subgroup.normalSublattice G` if and only if `H ≤ (N : Subgroup G)`. -/
@[simp, grind =]
theorem normalClosureSubgroup_le_iff {H : Subgroup G} {N : normalSublattice G} :
    H.normalClosureSubgroup ≤ N ↔ H ≤ (N : Subgroup G) :=
  (giNormalClosureSubgroup G).gc H N

/-- Applying `Subgroup.normalClosureSubgroup` to the underlying subgroup of `N : normalSublattice G`
returns `N`. -/
@[simp, grind =]
theorem normalClosureSubgroup_coe (N : normalSublattice G) :
    (N : Subgroup G).normalClosureSubgroup = N :=
  (giNormalClosureSubgroup G).l_u_eq N

variable (G) in
/-- The forgetful inclusion `Subtype.val : normalSublattice G → Subgroup G` and
`Subgroup.normalCoreSubgroup` form a Galois coinsertion. -/
def gciNormalCoreSubgroup :
    GaloisCoinsertion (Subtype.val : normalSublattice G → Subgroup G) normalCoreSubgroup where
  choice H _ := H.normalCoreSubgroup
  gc _ _ := normal_le_normalCore.symm
  u_l_le N := le_of_eq (Subtype.ext (normalCore_eq_self (N : Subgroup G)))
  choice_eq _ _ := rfl

/-- Right-adjunction law for `Subgroup.normalCoreSubgroup`: `(N : Subgroup G) ≤ H` if and only if
`N ≤ H.normalCoreSubgroup` in `Subgroup.normalSublattice G`. -/
@[simp, grind =]
theorem coe_le_iff_le_normalCoreSubgroup {N : normalSublattice G} {H : Subgroup G} :
    (N : Subgroup G) ≤ H ↔ N ≤ H.normalCoreSubgroup :=
  (gciNormalCoreSubgroup G).gc N H

/-- Applying `Subgroup.normalCoreSubgroup` to the underlying subgroup of `N : normalSublattice G`
returns `N`. -/
@[simp, grind =]
theorem normalCoreSubgroup_coe (N : normalSublattice G) :
    (N : Subgroup G).normalCoreSubgroup = N :=
  (gciNormalCoreSubgroup G).u_l_eq N

/-- A subgroup `H : Subgroup G` is normal if and only if its normal closure equals `H`. -/
theorem normal_iff_normalClosure_eq_self {H : Subgroup G} :
    H.Normal ↔ normalClosure (H : Set G) = H :=
  ⟨fun h ↦ @normalClosure_eq_self G _ H h, fun h ↦ h ▸ normalClosure_normal⟩

/-- A subgroup `H : Subgroup G` is normal if and only if its normal closure coincides with its
normal core. -/
theorem normal_iff_normalClosure_eq_normalCore {H : Subgroup G} :
    H.Normal ↔ normalClosure (H : Set G) = H.normalCore := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [normal_iff_normalClosure_eq_self.mp h, normal_iff_normalCore_eq_self.mp h]
  · have hH : H = H.normalCore := le_antisymm (h ▸ le_normalClosure) H.normalCore_le
    exact hH ▸ H.normalCore_normal

variable (G) in
/-- Bundled closure operator `H ↦ normalClosure (H : Set G)` on `Subgroup G`, whose closed elements
are definitionally the normal subgroups `H.Normal`. -/
def normalClosureOperator : ClosureOperator (Subgroup G) where
  toFun H := normalClosure (H : Set G)
  monotone' _ _ h := normalClosure_mono h
  le_closure' _ := le_normalClosure
  idempotent' _ := normalClosure_idempotent
  IsClosed H := H.Normal
  isClosed_iff := normal_iff_normalClosure_eq_self

variable (G) in
/-- Definitional expansion of `Subgroup.normalClosureOperator`. -/
theorem normalClosureOperator_def :
    normalClosureOperator G =
      { toFun := fun H ↦ normalClosure (H : Set G)
        monotone' := fun _ _ h ↦ normalClosure_mono h
        le_closure' := fun _ ↦ le_normalClosure
        idempotent' := fun _ ↦ normalClosure_idempotent
        IsClosed := fun H ↦ H.Normal
        isClosed_iff := normal_iff_normalClosure_eq_self } := by
  rfl

/-- Evaluation of `Subgroup.normalClosureOperator G` on a subgroup `H` is `normalClosure ↑H`. -/
@[simp, grind =]
theorem normalClosureOperator_apply (H : Subgroup G) :
    normalClosureOperator G H = normalClosure (H : Set G) := by
  rfl

/-- A subgroup `H : Subgroup G` is closed for `Subgroup.normalClosureOperator G` if and only if `H`
is normal in `G`. -/
@[simp, grind =]
theorem isClosed_normalClosureOperator_iff {H : Subgroup G} :
    (normalClosureOperator G).IsClosed H ↔ H.Normal := by
  rfl

/-- Normal closure preserves binary subgroup joins: the normal closure of `H ⊔ K` is the join of
the normal closures of `H` and `K`. -/
theorem normalClosure_sup (H K : Subgroup G) :
    normalClosure ((H ⊔ K : Subgroup G) : Set G) =
      normalClosure (H : Set G) ⊔ normalClosure (K : Set G) :=
  congrArg Subtype.val ((giNormalClosureSubgroup G).gc.l_sup (a₁ := H) (a₂ := K))

/-- Normal closure preserves arbitrary indexed subgroup joins `⨆ i, f i`. -/
theorem normalClosure_iSup {ι : Sort*} (f : ι → Subgroup G) :
    normalClosure ((⨆ i, f i : Subgroup G) : Set G) = ⨆ i, normalClosure (f i : Set G) := by
  have h := congrArg (Subtype.val : normalSublattice G → Subgroup G)
    ((giNormalClosureSubgroup G).gc.l_iSup (f := f))
  simpa only [coe_normalClosureSubgroup, CompleteSublattice.coe_iSup] using h

/-- Normal closure preserves arbitrary setwise subgroup suprema `sSup S`. -/
theorem normalClosure_sSup (S : Set (Subgroup G)) :
    normalClosure ((sSup S : Subgroup G) : Set G) = ⨆ H ∈ S, normalClosure (H : Set G) := by
  rw [sSup_eq_iSup, normalClosure_iSup]
  exact iSup_congr fun H ↦ normalClosure_iSup _

/-- Normal core preserves arbitrary setwise subgroup infima `sInf S`. -/
theorem normalCore_sInf (S : Set (Subgroup G)) :
    (sInf S).normalCore = ⨅ H ∈ S, H.normalCore := by
  rw [sInf_eq_iInf, normalCore_iInf]
  exact iInf_congr fun H ↦ normalCore_iInf _

/-- The normal closure of the singleton `{1}` is `⊥`. -/
@[simp]
theorem normalClosure_singleton_one : normalClosure ({1} : Set G) = ⊥ :=
  normalClosure_eq_bot_iff.mpr Set.Subset.rfl

/-- The normal closure of the universal set `Set.univ` is `⊤`. -/
@[simp]
theorem normalClosure_univ : normalClosure (Set.univ : Set G) = ⊤ :=
  normalClosure_eq_self (⊤ : Subgroup G)

/-- The normal closure of the trivial subgroup `⊥` is `⊥`. -/
theorem normalClosure_bot : normalClosure ((⊥ : Subgroup G) : Set G) = ⊥ :=
  normalClosure_eq_self ⊥

/-- The normal closure of the whole subgroup `⊤` is `⊤`. -/
theorem normalClosure_top : normalClosure ((⊤ : Subgroup G) : Set G) = ⊤ :=
  normalClosure_eq_self ⊤

end AdjointReflections

section HomomorphismReflection

variable {G G' G'' : Type*} [Group G] [Group G'] [Group G'']

/-- Along a surjective homomorphism `f : G →* G'`, a kernel-saturated subgroup `H` (`f.ker ≤ H`)
has normal image `H.map f` if and only if `H` is normal in `G`. -/
theorem normal_map_iff_of_surjective_of_ker_le {f : G →* G'} (hf : Function.Surjective f)
    {H : Subgroup G} (hker : f.ker ≤ H) : (H.map f).Normal ↔ H.Normal := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f hf⟩
  have hcomap : (H.map f).comap f = H := comap_map_eq_self hker
  exact hcomap ▸ h.comap f

/-- Along an injective homomorphism `f : G →* G'`, the image `H.map f` viewed inside `f.range` via
`Subgroup.subgroupOf` is normal in `f.range` if and only if `H` is normal in `G`. -/
theorem normal_subgroupOf_range_map_iff_of_injective {f : G →* G'} (hf : Function.Injective f)
    {H : Subgroup G} : ((H.map f).subgroupOf f.range).Normal ↔ H.Normal := by
  have hmap : (H.map f).subgroupOf f.range = H.map f.rangeRestrict := by
    ext ⟨y, hy⟩
    simp only [mem_subgroupOf, mem_map]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrArg Subtype.val hxy⟩⟩
  rw [hmap]
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f.rangeRestrict f.rangeRestrict_surjective⟩
  have hcomap : (H.map f.rangeRestrict).comap f.rangeRestrict = H :=
    comap_map_eq_self_of_injective (f.rangeRestrict_injective_iff.mpr hf) H
  exact hcomap ▸ h.comap f.rangeRestrict

/-- Preimage along a surjective homomorphism `f : G →* G'` commutes with taking the normal core of
any subgroup `K : Subgroup G'`. -/
theorem comap_normalCore_of_surjective {f : G →* G'} (hf : Function.Surjective f)
    (K : Subgroup G') : K.normalCore.comap f = (K.comap f).normalCore :=
  (normalCore_comap_of_forall_exists_mul_eq f fun g ↦
    let ⟨x, hx⟩ := hf g
    ⟨x, 1, one_mem _, by rw [mul_one, hx]⟩).symm

/-- Direct image along a surjective homomorphism `f : G →* G'` commutes with subgroup normal
closure. -/
theorem map_normalClosure_subgroup_of_surjective {f : G →* G'} (hf : Function.Surjective f)
    (H : Subgroup G) :
    (normalClosure (H : Set G)).map f = normalClosure ((H.map f : Subgroup G') : Set G') := by
  rw [map_normalClosure (H : Set G) f hf, coe_map]

/-- Preimage along a surjective homomorphism `f : G →* G'` commutes with subgroup normal closure of
any subgroup `K : Subgroup G'`. -/
theorem comap_normalClosure_of_surjective {f : G →* G'} (hf : Function.Surjective f)
    (K : Subgroup G') :
    (normalClosure (K : Set G')).comap f = normalClosure ((K.comap f : Subgroup G) : Set G) := by
  have hker : f.ker ≤ normalClosure ((K.comap f : Subgroup G) : Set G) := by
    refine fun x hx ↦ le_normalClosure ?_
    rw [mem_comap, MonoidHom.mem_ker.mp hx]
    exact K.one_mem
  have hmap : (normalClosure ((K.comap f : Subgroup G) : Set G)).map f =
      normalClosure (K : Set G') := by
    rw [map_normalClosure_subgroup_of_surjective hf, map_comap_eq_self_of_surjective hf]
  rw [← hmap, comap_map_eq_self hker]

/-- Contravariant `sInf`-preserving pullback `normalSublattice G' → normalSublattice G` induced by
taking preimages along a group homomorphism `f : G →* G'`. -/
def normalSublatticeComap (f : G →* G') :
    sInfHom (normalSublattice G') (normalSublattice G) where
  toFun K := ⟨(K : Subgroup G').comap f, mem_normalSublattice_iff.mpr (normal_comap f)⟩
  map_sInf' S := by
    apply Subtype.ext
    change ((sInf S : normalSublattice G') : Subgroup G').comap f = _
    rw [CompleteSublattice.coe_sInf', CompleteSublattice.coe_sInf', iInf_image, comap_iInf]
    exact iInf_congr fun K ↦ comap_iInf f (fun _ : K ∈ S ↦ (K : Subgroup G'))

/-- Definitional evaluation of `Subgroup.normalSublatticeComap` as a normal subgroup preimage. -/
theorem normalSublatticeComap_def (f : G →* G') (K : normalSublattice G') :
    normalSublatticeComap f K =
      ⟨(K : Subgroup G').comap f, mem_normalSublattice_iff.mpr (normal_comap f)⟩ := by
  rfl

/-- Coercing `Subgroup.normalSublatticeComap f K` to `Subgroup G` yields the subgroup preimage
`(K : Subgroup G').comap f`. -/
@[simp, grind =]
theorem coe_normalSublatticeComap_apply (f : G →* G') (K : normalSublattice G') :
    (normalSublatticeComap f K : Subgroup G) = (K : Subgroup G').comap f := by
  rfl

/-- Pullback on `Subgroup.normalSublattice` along `MonoidHom.id G` is the identity `sInfHom`. -/
@[simp]
theorem normalSublatticeComap_id :
    normalSublatticeComap (MonoidHom.id G) = sInfHom.id (normalSublattice G) := by
  apply sInfHom.ext
  intro K
  apply Subtype.ext
  exact comap_id (K : Subgroup G)

/-- Pullback on `Subgroup.normalSublattice` is contravariantly functorial under homomorphism
composition. -/
@[simp]
theorem normalSublatticeComap_comp (g : G' →* G'') (f : G →* G') :
    normalSublatticeComap (g.comp f) =
      (normalSublatticeComap f).comp (normalSublatticeComap g) := by
  apply sInfHom.ext
  intro K
  apply Subtype.ext
  exact (comap_comap (K : Subgroup G'') g f).symm

end HomomorphismReflection

section NonVacuityWitnesses

private lemma zpow_swap_zero_one_apply_two (n : ℤ) :
    (Equiv.swap (0 : Fin 3) 1 ^ n) 2 = 2 := by
  have hfix : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  induction n using Int.induction_on with
  | zero => rfl
  | succ m ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hfix, ih]
  | pred m ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.swap_inv, hfix, ih]

/-- The transposition subgroup `Subgroup.zpowers (Equiv.swap 0 1)` does not belong to
`Subgroup.normalSublattice (Equiv.Perm (Fin 3))`. -/
theorem not_mem_normalSublattice_zpowers_swap_fin_three :
    zpowers (Equiv.swap (0 : Fin 3) 1) ∉ normalSublattice (Equiv.Perm (Fin 3)) := by
  rw [mem_normalSublattice_iff]
  intro hN
  have hconj :
      (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 3)) ∈
        zpowers (Equiv.swap (0 : Fin 3) 1) :=
    hN.conj_mem _ (mem_zpowers _) (Equiv.swap 1 2)
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hconj
  have h2 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 2) hk
  rw [zpow_swap_zero_one_apply_two k] at h2
  exact (by decide :
    (2 : Fin 3) ≠
      ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 3)) 2)) h2

/-- The normal core of `Subgroup.zpowers (Equiv.swap 0 1)` in `Equiv.Perm (Fin 3)` is `⊥`. -/
theorem normalCore_zpowers_swap_fin_three :
    (zpowers (Equiv.swap (0 : Fin 3) 1)).normalCore = ⊥ := by
  refine eq_bot_iff.mpr fun σ hσ ↦ mem_bot.mpr ?_
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp ((zpowers (Equiv.swap (0 : Fin 3) 1)).normalCore_le hσ)
  obtain ⟨m, hm⟩ := mem_zpowers_iff.mp (hσ (Equiv.swap 1 2))
  have h1 :
      ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ^ k * (Equiv.swap 1 2)⁻¹ :
        Equiv.Perm (Fin 3)) 2) = 2 := by
    rw [← hm, zpow_swap_zero_one_apply_two]
  have h2 : (Equiv.swap (0 : Fin 3) 1 ^ k) 1 = 1 := by
    have hinv : ((Equiv.swap (1 : Fin 3) 2)⁻¹ : Equiv.Perm (Fin 3)) 2 = 1 := by decide
    have hmul :
        ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ^ k * (Equiv.swap 1 2)⁻¹ :
          Equiv.Perm (Fin 3)) 2) =
          Equiv.swap (1 : Fin 3) 2 ((Equiv.swap (0 : Fin 3) 1 ^ k) 1) := by
      simp only [Equiv.Perm.mul_apply, hinv]
    rw [hmul] at h1
    exact (Equiv.swap (1 : Fin 3) 2).injective
      (h1.trans (by decide : (2 : Fin 3) = Equiv.swap 1 2 1))
  have h2' : (Equiv.swap (0 : Fin 3) 1 ^ k) 2 = 2 := zpow_swap_zero_one_apply_two k
  have h0 : (Equiv.swap (0 : Fin 3) 1 ^ k) 0 = 0 := by
    let a := (Equiv.swap (0 : Fin 3) 1 ^ k) 0
    have ha1 : a ≠ 1 := fun h ↦
      (by decide : (0 : Fin 3) ≠ 1) ((Equiv.swap (0 : Fin 3) 1 ^ k).injective (h.trans h2.symm))
    have ha2 : a ≠ 2 := fun h ↦
      (by decide : (0 : Fin 3) ≠ 2) ((Equiv.swap (0 : Fin 3) 1 ^ k).injective (h.trans h2'.symm))
    exact Fin.ext
      (by have := a.isLt; have := Fin.val_ne_of_ne ha1; have := Fin.val_ne_of_ne ha2; omega)
  ext x
  rcases x with ⟨_ | _ | _ | n, hn⟩
  · exact congrArg Fin.val h0
  · exact congrArg Fin.val h2
  · exact congrArg Fin.val h2'
  · omega

/-- The normal closure of `Subgroup.zpowers (Equiv.swap 0 1)` in `Equiv.Perm (Fin 3)` is `⊤`. -/
theorem normalClosure_zpowers_swap_fin_three :
    normalClosure ((zpowers (Equiv.swap (0 : Fin 3) 1) : Subgroup (Equiv.Perm (Fin 3))) :
      Set (Equiv.Perm (Fin 3))) = ⊤ := by
  refine top_unique ?_
  rw [← Equiv.Perm.closure_isSwap, closure_le]
  rintro σ ⟨x, y, hxy, rfl⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨c, hc⟩ := isConj_iff.mp (Equiv.Perm.isConj_swap h01 hxy)
  rw [← hc]
  exact normalClosure_normal.conj_mem _ (le_normalClosure (mem_zpowers _)) c

/-- The alternating kernel `MonoidHom.ker Equiv.Perm.sign` belongs to
`Subgroup.normalSublattice (Equiv.Perm (Fin 3))`. -/
theorem mem_normalSublattice_ker_sign_fin_three :
    MonoidHom.ker (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) ∈
      normalSublattice (Equiv.Perm (Fin 3)) :=
  mem_normalSublattice_iff.mpr (MonoidHom.normal_ker _)

/-- The alternating kernel `MonoidHom.ker Equiv.Perm.sign` in `Equiv.Perm (Fin 3)` is nontrivial.
-/
theorem ker_sign_fin_three_ne_bot :
    MonoidHom.ker (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) ≠ ⊥ := by
  intro h
  have hmem :
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) ∈
        MonoidHom.ker (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) := by
    rw [MonoidHom.mem_ker]
    decide
  rw [h, mem_bot] at hmem
  exact (by decide : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) ≠ 1) hmem

/-- The alternating kernel `MonoidHom.ker Equiv.Perm.sign` in `Equiv.Perm (Fin 3)` is proper. -/
theorem ker_sign_fin_three_ne_top :
    MonoidHom.ker (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) ≠ ⊤ := by
  intro h
  have hmem :
      Equiv.swap (0 : Fin 3) 1 ∈
        MonoidHom.ker (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) := by
    rw [h]
    exact mem_top _
  rw [MonoidHom.mem_ker] at hmem
  exact (by decide : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) ≠ 1) hmem

/-- Non-tautology witness on the nontrivial group `Equiv.Perm (Fin 3)`: there exists a subgroup not
in `Subgroup.normalSublattice (Equiv.Perm (Fin 3))` whose normal core is `⊥` and whose normal
closure is `⊤`. -/
theorem exists_not_mem_normalSublattice_perm_fin_three :
    ∃ H : Subgroup (Equiv.Perm (Fin 3)),
      H ∉ normalSublattice (Equiv.Perm (Fin 3)) ∧
        H.normalCore = ⊥ ∧
        normalClosure (H : Set (Equiv.Perm (Fin 3))) = ⊤ :=
  ⟨zpowers (Equiv.swap 0 1), not_mem_normalSublattice_zpowers_swap_fin_three,
    normalCore_zpowers_swap_fin_three, normalClosure_zpowers_swap_fin_three⟩

/-- Non-vacuity witness on the nontrivial group `Equiv.Perm (Fin 3)`: there exists a proper
nontrivial subgroup belonging to `Subgroup.normalSublattice (Equiv.Perm (Fin 3))`. -/
theorem exists_proper_nontrivial_mem_normalSublattice_perm_fin_three :
    ∃ N : Subgroup (Equiv.Perm (Fin 3)),
      N ∈ normalSublattice (Equiv.Perm (Fin 3)) ∧ N ≠ ⊥ ∧ N ≠ ⊤ :=
  ⟨MonoidHom.ker Equiv.Perm.sign, mem_normalSublattice_ker_sign_fin_three,
    ker_sign_fin_three_ne_bot, ker_sign_fin_three_ne_top⟩

end NonVacuityWitnesses

end Subgroup

namespace QuotientGroup

section QuotientNormalSublattice

variable {G : Type*} [Group G]

/-- **Fourth Isomorphism Theorem for Normal Subgroup Lattices**: for any normal subgroup `N` of `G`,
pulling back along `QuotientGroup.mk' N` gives an order isomorphism between the complete modular
lattice `Subgroup.normalSublattice (G ⧸ N)` of normal subgroups of `G ⧸ N` and the principal filter
`Set.Ici ⟨N, ...⟩` of normal subgroups of `G` containing `N`, with explicit inverse given by direct
image along `QuotientGroup.mk' N`. -/
def normalSublatticeOrderIsoIci (N : Subgroup G) [N.Normal] :
    Subgroup.normalSublattice (G ⧸ N) ≃o
      Set.Ici (⟨N, Subgroup.mem_normalSublattice_iff.mpr inferInstance⟩ :
        Subgroup.normalSublattice G) where
  toFun K :=
    ⟨⟨(K : Subgroup (G ⧸ N)).comap (mk' N),
        Subgroup.mem_normalSublattice_iff.mpr (Subgroup.normal_comap (mk' N))⟩,
      Set.mem_Ici.mpr (le_comap_mk' N (K : Subgroup (G ⧸ N)))⟩
  invFun M :=
    ⟨(M.val : Subgroup G).map (mk' N),
      Subgroup.mem_normalSublattice_iff.mpr
        (Subgroup.Normal.map inferInstance (mk' N) (mk'_surjective N))⟩
  left_inv K := Subtype.ext <| Subgroup.map_comap_eq_self_of_surjective (mk'_surjective N) _
  right_inv M := Subtype.ext <| Subtype.ext <| by
    change Subgroup.comap (mk' N) (Subgroup.map (mk' N) (M.val : Subgroup G)) = (M.val : Subgroup G)
    have hNM : N ≤ (M.val : Subgroup G) := Set.mem_Ici.mp M.property
    rw [comap_map_mk', sup_eq_right.mpr hNM]
  map_rel_iff' := Subgroup.comap_le_comap_of_surjective (mk'_surjective N)

/-- Definitional evaluation of `QuotientGroup.normalSublatticeOrderIsoIci` on a quotient normal
subgroup `K` as the principal-filter element `(K : Subgroup (G ⧸ N)).comap (mk' N)`. -/
theorem normalSublatticeOrderIsoIci_def (N : Subgroup G) [N.Normal]
    (K : Subgroup.normalSublattice (G ⧸ N)) :
    normalSublatticeOrderIsoIci N K =
      ⟨⟨(K : Subgroup (G ⧸ N)).comap (mk' N),
          Subgroup.mem_normalSublattice_iff.mpr (Subgroup.normal_comap (mk' N))⟩,
        Set.mem_Ici.mpr (le_comap_mk' N (K : Subgroup (G ⧸ N)))⟩ := by
  rfl

/-- Coercing `QuotientGroup.normalSublatticeOrderIsoIci N K` to `Subgroup G` recovers the preimage
`(K : Subgroup (G ⧸ N)).comap (mk' N)`. -/
@[simp, grind =]
theorem coe_normalSublatticeOrderIsoIci_apply (N : Subgroup G) [N.Normal]
    (K : Subgroup.normalSublattice (G ⧸ N)) :
    (((normalSublatticeOrderIsoIci N K :
      Set.Ici (⟨N, Subgroup.mem_normalSublattice_iff.mpr inferInstance⟩ :
        Subgroup.normalSublattice G)) :
        Subgroup.normalSublattice G) : Subgroup G) =
      (K : Subgroup (G ⧸ N)).comap (mk' N) := by
  rfl

/-- Coercing `(QuotientGroup.normalSublatticeOrderIsoIci N).symm M` to `Subgroup (G ⧸ N)` recovers
the quotient image `((M : Subgroup.normalSublattice G) : Subgroup G).map (mk' N)`. -/
@[simp, grind =]
theorem coe_normalSublatticeOrderIsoIci_symm_apply (N : Subgroup G) [N.Normal]
    (M : Set.Ici (⟨N, Subgroup.mem_normalSublattice_iff.mpr inferInstance⟩ :
      Subgroup.normalSublattice G)) :
    ((normalSublatticeOrderIsoIci N).symm M : Subgroup (G ⧸ N)) =
      ((M : Subgroup.normalSublattice G) : Subgroup G).map (mk' N) := by
  rfl

/-- Pulling back along the canonical quotient projection `QuotientGroup.mk' N` commutes with
`Subgroup.normalCore`. -/
@[simp]
theorem comap_mk'_normalCore (N : Subgroup G) [N.Normal] (K : Subgroup (G ⧸ N)) :
    K.normalCore.comap (mk' N) = (K.comap (mk' N)).normalCore :=
  Subgroup.comap_normalCore_of_surjective (mk'_surjective N) K

/-- Pushing forward along the canonical quotient projection `QuotientGroup.mk' N` commutes with
`Subgroup.normalClosure`. -/
@[simp]
theorem map_mk'_normalClosure (N : Subgroup G) [N.Normal] (H : Subgroup G) :
    (Subgroup.normalClosure (H : Set G)).map (mk' N) =
      Subgroup.normalClosure ((H.map (mk' N) : Subgroup (G ⧸ N)) : Set (G ⧸ N)) :=
  Subgroup.map_normalClosure_subgroup_of_surjective (mk'_surjective N) H

/-- Pulling back along the canonical quotient projection `QuotientGroup.mk' N` commutes with
`Subgroup.normalClosure`. -/
@[simp]
theorem comap_mk'_normalClosure (N : Subgroup G) [N.Normal] (K : Subgroup (G ⧸ N)) :
    (Subgroup.normalClosure (K : Set (G ⧸ N))).comap (mk' N) =
      Subgroup.normalClosure ((K.comap (mk' N) : Subgroup G) : Set G) :=
  Subgroup.comap_normalClosure_of_surjective (mk'_surjective N) K

end QuotientNormalSublattice

end QuotientGroup
