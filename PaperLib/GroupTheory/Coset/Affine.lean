module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Order.Closure

import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Affine Cosets, Ternary Heap Closure, and the Complete Lattice of Coset Subsets

This module develops the left–right symmetric theory of coset subsets and ternary-closed affine
subsets of a group $G$ under the Prüfer–Baer heap operation $(x, y, z) \mapsto x y^{-1} z$, together
with their additive counterparts via `@[to_additive]`.

## Main declarations

- `Subgroup.IsMulCoset`, `AddSubgroup.IsAddCoset`, `Subgroup.IsMulTernaryClosed`,
  `AddSubgroup.IsAddTernaryClosed`, `AddSubgroup.isAddTernaryClosed_iff_sub_add`: coset and
  ternary-closure predicates with pointwise characterizations $S S^{-1} S = S$.
- `Subgroup.IsMulTernaryClosed.rightDirectionSubgroup`,
  `Subgroup.IsMulTernaryClosed.leftDirectionSubgroup`, `Subgroup.isMulCoset_tfae`: direction
  subgroups $S^{-1} S$ and $S S^{-1}$ and the Prüfer–Baer five-way characterization.
- `Subgroup.inv_leftCoset_mul_leftCoset`, `Subgroup.leftCoset_mul_inv_leftCoset`,
  `Subgroup.rightCoset_mul_inv_rightCoset`, `Subgroup.inv_rightCoset_mul_rightCoset`,
  `Subgroup.leftCoset_eq_leftCoset_iff`, `Subgroup.rightCoset_eq_rightCoset_iff`,
  `Subgroup.inv_leftCoset_mul_eq_mul_inv_iff_mem_normalizer`,
  `Subgroup.inv_leftCoset_mul_eq_mul_inv_iff_exists_leftCoset_and_rightCoset`,
  `Subgroup.IsMulCoset.exists_eq_coe_subgroup_iff`: direction uniqueness and bilateral symmetry.
- `Subgroup.leftCoset_inter_leftCoset_of_mem`, `AffineMulCoset`, `AffineAddCoset`,
  `AffineMulCoset.instCompleteLattice`, `AffineMulCoset.ofLeftCoset`, `Subgroup.mulCosetClosure`,
  `AddSubgroup.addCosetClosure`, `Subgroup.mulCosetClosure_eq_smul_closure`,
  `Subgroup.closure_inv_smul_eq_closure_inv_mul`,
  `Subgroup.mulCosetClosure_eq_smul_closure_inv_mul`,
  `Subgroup.mulCosetClosure_eq_op_smul_closure_mul_inv`: complete lattice and coset closure.
- `Subgroup.IsMulTernaryClosed.image`, `Subgroup.IsMulCoset.image`, `Subgroup.image_leftCoset`,
  `Subgroup.image_rightCoset`, `Subgroup.mulCosetClosure_image`,
  `Subgroup.IsMulTernaryClosed.preimage`, `Subgroup.preimage_leftCoset_eq_empty_iff`,
  `Subgroup.preimage_leftCoset_of_mem`, `Subgroup.preimage_leftCoset_dichotomy`: homomorphisms.
- `AddSubgroup.isAddCoset_odd_int`, `AddSubgroup.zero_notMem_odd_int`,
  `AddSubgroup.not_isAddTernaryClosed_zero_one_three_int`,
  `AddSubgroup.addCosetClosure_zero_one_three_int`,
  `Subgroup.permFinThree_leftCoset_inv_mul_ne_mul_inv`,
  `Subgroup.not_isMulTernaryClosed_permFinThree_triple`: nontrivial witnesses in $\mathbb{Z}$ and
  $\mathrm{Sym}(\mathrm{Fin}\, 3)$.

## References

* Sergiy Koshkin, Jaeho Lee, *N-ary groups of panmagic permutations from the Post coset
  theorem*, arXiv:2606.23735 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MulOpposite
open scoped Pointwise

namespace Subgroup

section HeapAndPruferBaer

variable {G : Type*} [Group G] {S T s : Set G} {a b g g₁ g₂ x y : G} {H H₁ H₂ : Subgroup G}

/-! ### Cosets and Prüfer–Baer ternary closure -/

/-- A subset `S ⊆ G` is a coset if `S = g • (H : Set G)` for some `g : G` and `H : Subgroup G`. -/
@[to_additive /-- A subset `S ⊆ G` is a coset if `S = g +ᵥ (H : Set G)` for some `g : G` and
`H : AddSubgroup G`. -/]
def IsMulCoset (S : Set G) : Prop := ∃ (g : G) (H : Subgroup G), S = g • (H : Set G)

@[to_additive] lemma isMulCoset_def (S : Set G) :
    IsMulCoset S = ∃ (g : G) (H : Subgroup G), S = g • (H : Set G) := rfl

@[to_additive (attr := simp, grind =)] lemma isMulCoset_iff :
    IsMulCoset S ↔ ∃ (g : G) (H : Subgroup G), S = g • (H : Set G) := Iff.rfl

/-- Every coset subset of a group is nonempty. -/
@[to_additive] theorem IsMulCoset.nonempty (hS : IsMulCoset S) : S.Nonempty :=
  let ⟨g, H, h⟩ := hS; h ▸ ⟨g, mem_own_leftCoset H.toSubmonoid g⟩

/-- The empty subset of a group is not a coset. -/
@[to_additive] theorem not_isMulCoset_empty : ¬ IsMulCoset (∅ : Set G) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

/-- Every left coset `g • (H : Set G)` of a subgroup `H` is a coset. -/
@[to_additive] theorem isMulCoset_leftCoset (g : G) (H : Subgroup G) :
    IsMulCoset (g • (H : Set G)) := ⟨g, H, rfl⟩

/-- Every left coset `g • H` equals the right coset `(g H g⁻¹) g` of the conjugate subgroup. -/
@[to_additive] theorem leftCoset_eq_rightCoset_map_conj (g : G) (H : Subgroup G) :
    g • (H : Set G) = op g • (H.map (MulAut.conj g).toMonoidHom : Set G) := by
  ext x; simp only [Set.mem_smul_set, smul_eq_mul, op_smul_eq_mul, SetLike.mem_coe, mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; constructor
  · rintro ⟨h, hh, rfl⟩; exact ⟨g * h * g⁻¹, ⟨h, hh, rfl⟩, by simp [mul_assoc]⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨h, hh, by simp [mul_assoc]⟩

/-- Every right coset `H g` equals the left coset `g (g⁻¹ H g)` of the conjugate subgroup. -/
@[to_additive] theorem rightCoset_eq_leftCoset_map_conj (g : G) (H : Subgroup G) :
    op g • (H : Set G) = g • (H.map (MulAut.conj g⁻¹).toMonoidHom : Set G) := by
  ext x; simp only [Set.mem_smul_set, smul_eq_mul, op_smul_eq_mul, SetLike.mem_coe, mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]; constructor
  · rintro ⟨h, hh, rfl⟩; exact ⟨g⁻¹ * h * g, ⟨h, hh, rfl⟩, by simp [mul_assoc]⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨h, hh, by simp [mul_assoc]⟩

/-- Every right coset `MulOpposite.op g • (H : Set G)` of a subgroup `H` is a coset. -/
@[to_additive] theorem isMulCoset_rightCoset (g : G) (H : Subgroup G) :
    IsMulCoset (op g • (H : Set G)) :=
  ⟨g, H.map (MulAut.conj g⁻¹).toMonoidHom, rightCoset_eq_leftCoset_map_conj g H⟩

/-- The underlying set of any subgroup is a coset. -/
@[to_additive] theorem isMulCoset_coe (H : Subgroup G) : IsMulCoset (H : Set G) :=
  ⟨1, H, (one_smul G (H : Set G)).symm⟩

/-- Every singleton subset `{g}` of a group is a coset. -/
@[to_additive] theorem isMulCoset_singleton (g : G) : IsMulCoset ({g} : Set G) := ⟨g, ⊥, by simp⟩

/-- The ambient group `Set.univ` is a coset. -/
@[to_additive] theorem isMulCoset_univ : IsMulCoset (Set.univ : Set G) := ⟨1, ⊤, by simp⟩

/-- A subset `S ⊆ G` is ternary-closed (an affine coset, possibly empty) if `x * y⁻¹ * z ∈ S` for
all `x, y, z ∈ S`. -/
@[to_additive /-- A subset `S ⊆ G` is ternary-closed (an affine coset, possibly empty) if
`x + -y + z ∈ S` for all `x, y, z ∈ S`. -/]
def IsMulTernaryClosed (S : Set G) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → x * y⁻¹ * z ∈ S

@[to_additive] lemma isMulTernaryClosed_def (S : Set G) :
    IsMulTernaryClosed S = ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → x * y⁻¹ * z ∈ S := rfl

/-- Defining equivalence for ternary closure of a subset `S ⊆ G`. -/
@[to_additive (attr := grind =)] lemma isMulTernaryClosed_iff :
    IsMulTernaryClosed S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → x * y⁻¹ * z ∈ S := Iff.rfl

@[to_additive (attr := simp)] lemma isMulTernaryClosed_empty : IsMulTernaryClosed (∅ : Set G) :=
  fun _ hx ↦ False.elim hx

@[to_additive (attr := simp)] lemma isMulTernaryClosed_univ :
    IsMulTernaryClosed (Set.univ : Set G) := fun _ _ _ _ _ _ ↦ trivial

/-- Every coset subset of a group is closed under `(x, y, z) ↦ x * y⁻¹ * z`. -/
@[to_additive] theorem IsMulCoset.isMulTernaryClosed (hS : IsMulCoset S) :
    IsMulTernaryClosed S := by
  rcases hS with ⟨g, H, rfl⟩; intro x hx y hy z hz; rw [mem_leftCoset_iff] at hx hy hz ⊢
  have hmem : (g⁻¹ * x) * (g⁻¹ * y)⁻¹ * (g⁻¹ * z) ∈ H :=
    H.mul_mem (H.mul_mem hx (H.inv_mem hy)) hz
  rwa [show (g⁻¹ * x) * (g⁻¹ * y)⁻¹ * (g⁻¹ * z) = g⁻¹ * (x * y⁻¹ * z) by simp [mul_assoc]] at hmem

/-- Every singleton subset `{g}` of a group is ternary-closed. -/
@[to_additive] theorem isMulTernaryClosed_singleton (g : G) : IsMulTernaryClosed ({g} : Set G) :=
  (isMulCoset_singleton g).isMulTernaryClosed

/-- The underlying set of any subgroup is ternary-closed. -/
@[to_additive] theorem isMulTernaryClosed_coe (H : Subgroup G) : IsMulTernaryClosed (H : Set G) :=
  (isMulCoset_coe H).isMulTernaryClosed

/-- Every subset `S` of a group is contained in `S * S⁻¹ * S`. -/
@[to_additive] theorem subset_mul_inv_mul_self (S : Set G) : S ⊆ S * S⁻¹ * S := fun x hx ↦ by
  simpa [mul_inv_cancel, one_mul] using
    Set.mul_mem_mul (Set.mul_mem_mul hx (Set.inv_mem_inv.mpr hx)) hx

/-- A subset `S` of a group is ternary-closed if and only if `S * S⁻¹ * S ⊆ S`. -/
@[to_additive] theorem isMulTernaryClosed_iff_mul_inv_mul_subset :
    IsMulTernaryClosed S ↔ S * S⁻¹ * S ⊆ S := by
  constructor
  · rintro hS _ ⟨_, ⟨x, hx, u, hu, rfl⟩, z, hz, rfl⟩
    simpa only [inv_inv] using hS hx (Set.mem_inv.mp hu) hz
  · exact fun h x hx y hy z hz ↦
      h (Set.mul_mem_mul (Set.mul_mem_mul hx (Set.inv_mem_inv.mpr hy)) hz)

/-- Pointwise inclusion `S * S⁻¹ * S ⊆ S` for a ternary-closed subset `S`. -/
@[to_additive] theorem IsMulTernaryClosed.mul_inv_mul_subset (hS : IsMulTernaryClosed S) :
    S * S⁻¹ * S ⊆ S := isMulTernaryClosed_iff_mul_inv_mul_subset.mp hS

/-- A subset `S` of a group is ternary-closed if and only if `S * S⁻¹ * S = S`. -/
@[to_additive] theorem isMulTernaryClosed_iff_mul_inv_mul_eq_self :
    IsMulTernaryClosed S ↔ S * S⁻¹ * S = S :=
  ⟨fun hS ↦ Set.Subset.antisymm hS.mul_inv_mul_subset (subset_mul_inv_mul_self S),
   fun h ↦ isMulTernaryClosed_iff_mul_inv_mul_subset.mpr h.subset⟩

/-- For any ternary-closed subset `S`, `S * S⁻¹ * S = S`. -/
@[to_additive] theorem IsMulTernaryClosed.mul_inv_mul_eq_self (hS : IsMulTernaryClosed S) :
    S * S⁻¹ * S = S := isMulTernaryClosed_iff_mul_inv_mul_eq_self.mp hS

/-! ### Direction subgroups and the Prüfer–Baer five-way characterization -/

/-- The right direction subgroup `a⁻¹ • S` (`= S⁻¹ * S`) of a ternary-closed subset `S` at `a ∈ S`,
satisfying `S = a • rightDirectionSubgroup`. -/
@[to_additive /-- The right direction additive subgroup `-a +ᵥ S` (`= -S + S`) of a ternary-closed
subset `S` at `a ∈ S`, satisfying `S = a +ᵥ rightDirectionAddSubgroup`. -/]
def IsMulTernaryClosed.rightDirectionSubgroup (hS : IsMulTernaryClosed S) (ha : a ∈ S) :
    Subgroup G where
  carrier := a⁻¹ • S
  one_mem' := ⟨a, ha, inv_mul_cancel a⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * a⁻¹ * y, hS hx ha hy, by simp [smul_eq_mul, mul_assoc]⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨a * x⁻¹ * a, hS ha hx ha, by simp [smul_eq_mul, mul_assoc]⟩

@[to_additive] lemma IsMulTernaryClosed.rightDirectionSubgroup_def (hS : IsMulTernaryClosed S)
    (ha : a ∈ S) : (hS.rightDirectionSubgroup ha).carrier = a⁻¹ • S := rfl

@[to_additive (attr := simp, norm_cast)] lemma IsMulTernaryClosed.coe_rightDirectionSubgroup
    (hS : IsMulTernaryClosed S) (ha : a ∈ S) :
    ((hS.rightDirectionSubgroup ha : Subgroup G) : Set G) = a⁻¹ • S := rfl

@[to_additive (attr := simp, grind =)] lemma IsMulTernaryClosed.mem_rightDirectionSubgroup_iff
    (hS : IsMulTernaryClosed S) (ha : a ∈ S) :
    x ∈ hS.rightDirectionSubgroup ha ↔ a * x ∈ S := by
  change x ∈ a⁻¹ • S ↔ a * x ∈ S; rw [mem_leftCoset_iff, inv_inv]

/-- A ternary-closed subset `S` is the left coset of `hS.rightDirectionSubgroup ha` by `a`. -/
@[to_additive] theorem IsMulTernaryClosed.eq_smul_rightDirectionSubgroup (hS : IsMulTernaryClosed S)
    (ha : a ∈ S) : S = a • (hS.rightDirectionSubgroup ha : Set G) :=
  (smul_inv_smul a S).symm

/-- The carrier of `hS.rightDirectionSubgroup ha` equals `S⁻¹ * S`, independently of `a ∈ S`. -/
@[to_additive] theorem IsMulTernaryClosed.coe_rightDirectionSubgroup_eq_inv_mul
    (hS : IsMulTernaryClosed S) (ha : a ∈ S) :
    ((hS.rightDirectionSubgroup ha : Subgroup G) : Set G) = S⁻¹ * S := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩; exact Set.mul_mem_mul (Set.inv_mem_inv.mpr ha) hx
  · rintro _ ⟨u, hu, y, hy, rfl⟩; rw [SetLike.mem_coe, mem_rightDirectionSubgroup_iff]
    simpa only [inv_inv, mul_assoc] using hS ha (Set.mem_inv.mp hu) hy

/-- The right direction subgroup `hS.rightDirectionSubgroup ha` is independent of `a ∈ S`. -/
@[to_additive] theorem IsMulTernaryClosed.rightDirectionSubgroup_eq (hS : IsMulTernaryClosed S)
    (ha : a ∈ S) (hb : b ∈ S) : hS.rightDirectionSubgroup ha = hS.rightDirectionSubgroup hb :=
  SetLike.coe_injective <| (hS.coe_rightDirectionSubgroup_eq_inv_mul ha).trans
    (hS.coe_rightDirectionSubgroup_eq_inv_mul hb).symm

/-- The left direction subgroup `MulOpposite.op a⁻¹ • S` (`= S * S⁻¹`) of a ternary-closed subset
`S` at `a ∈ S`, satisfying `S = MulOpposite.op a • leftDirectionSubgroup`. -/
@[to_additive /-- The left direction additive subgroup `AddOpposite.op (-a) +ᵥ S` (`= S + -S`) of a
ternary-closed subset `S` at `a ∈ S`, satisfying
`S = AddOpposite.op a +ᵥ leftDirectionAddSubgroup`. -/]
def IsMulTernaryClosed.leftDirectionSubgroup (hS : IsMulTernaryClosed S) (ha : a ∈ S) :
    Subgroup G where
  carrier := op a⁻¹ • S
  one_mem' := ⟨a, ha, mul_inv_cancel a⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * a⁻¹ * y, hS hx ha hy, by simp [mul_assoc]⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨a * x⁻¹ * a, hS ha hx ha, by simp [mul_assoc]⟩

@[to_additive] lemma IsMulTernaryClosed.leftDirectionSubgroup_def (hS : IsMulTernaryClosed S)
    (ha : a ∈ S) : (hS.leftDirectionSubgroup ha).carrier = op a⁻¹ • S := rfl

@[to_additive (attr := simp, norm_cast)] lemma IsMulTernaryClosed.coe_leftDirectionSubgroup
    (hS : IsMulTernaryClosed S) (ha : a ∈ S) :
    ((hS.leftDirectionSubgroup ha : Subgroup G) : Set G) = op a⁻¹ • S := rfl

@[to_additive (attr := simp, grind =)] lemma IsMulTernaryClosed.mem_leftDirectionSubgroup_iff
    (hS : IsMulTernaryClosed S) (ha : a ∈ S) :
    x ∈ hS.leftDirectionSubgroup ha ↔ x * a ∈ S := by
  change x ∈ op a⁻¹ • S ↔ x * a ∈ S; rw [mem_rightCoset_iff, inv_inv]

/-- A ternary-closed subset `S` is the right coset of `hS.leftDirectionSubgroup ha` by `a`. -/
@[to_additive] theorem IsMulTernaryClosed.eq_op_smul_leftDirectionSubgroup
    (hS : IsMulTernaryClosed S)
    (ha : a ∈ S) : S = op a • (hS.leftDirectionSubgroup ha : Set G) := by
  rw [coe_leftDirectionSubgroup, ← mul_smul, ← op_mul, inv_mul_cancel, op_one, one_smul]

/-- The carrier of `hS.leftDirectionSubgroup ha` equals `S * S⁻¹`, independently of `a ∈ S`. -/
@[to_additive] theorem IsMulTernaryClosed.coe_leftDirectionSubgroup_eq_mul_inv
    (hS : IsMulTernaryClosed S) (ha : a ∈ S) :
    ((hS.leftDirectionSubgroup ha : Subgroup G) : Set G) = S * S⁻¹ := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩; exact Set.mul_mem_mul hx (Set.inv_mem_inv.mpr ha)
  · rintro _ ⟨x, hx, u, hu, rfl⟩; rw [SetLike.mem_coe, mem_leftDirectionSubgroup_iff]
    simpa only [inv_inv, mul_assoc] using hS hx (Set.mem_inv.mp hu) ha

/-- The left direction subgroup `hS.leftDirectionSubgroup ha` is independent of `a ∈ S`. -/
@[to_additive] theorem IsMulTernaryClosed.leftDirectionSubgroup_eq (hS : IsMulTernaryClosed S)
    (ha : a ∈ S) (hb : b ∈ S) : hS.leftDirectionSubgroup ha = hS.leftDirectionSubgroup hb :=
  SetLike.coe_injective <| (hS.coe_leftDirectionSubgroup_eq_mul_inv ha).trans
    (hS.coe_leftDirectionSubgroup_eq_mul_inv hb).symm

/-- At any `a ∈ S`, `hS.leftDirectionSubgroup ha` is the `a`-conjugate of
`hS.rightDirectionSubgroup ha`. -/
@[to_additive] theorem IsMulTernaryClosed.leftDirectionSubgroup_eq_map_conj
    (hS : IsMulTernaryClosed S) (ha : a ∈ S) :
    hS.leftDirectionSubgroup ha =
      (hS.rightDirectionSubgroup ha).map (MulAut.conj a).toMonoidHom := by
  ext x; simp only [mem_leftDirectionSubgroup_iff, mem_map, mem_rightDirectionSubgroup_iff,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; constructor
  · intro hx; exact ⟨a⁻¹ * x * a, by simpa [mul_assoc] using hx, by simp [mul_assoc]⟩
  · rintro ⟨u, hu, rfl⟩; simpa [mul_assoc] using hu

/-- A subset `S` of a group is a left coset if and only if it is a right coset. -/
@[to_additive] theorem isMulCoset_iff_exists_rightCoset :
    IsMulCoset S ↔ ∃ (g : G) (K : Subgroup G), S = op g • (K : Set G) :=
  ⟨fun ⟨g, H, hH⟩ ↦ ⟨g, H.map (MulAut.conj g).toMonoidHom,
    hH.trans (leftCoset_eq_rightCoset_map_conj g H)⟩,
   fun ⟨g, K, hK⟩ ↦ hK ▸ isMulCoset_rightCoset g K⟩

/-- Prüfer–Baer characterization: `S ⊆ G` is a coset if and only if it is nonempty and
ternary-closed. -/
@[to_additive] theorem isMulCoset_iff_nonempty_and_isMulTernaryClosed :
    IsMulCoset S ↔ S.Nonempty ∧ IsMulTernaryClosed S :=
  ⟨fun hS ↦ ⟨hS.nonempty, hS.isMulTernaryClosed⟩,
   fun ⟨⟨a, ha⟩, hS⟩ ↦ ⟨a, hS.rightDirectionSubgroup ha, hS.eq_smul_rightDirectionSubgroup ha⟩⟩

/-- `S ⊆ G` is a coset iff it is nonempty and every `a ∈ S` is a left-coset representative. -/
@[to_additive] theorem isMulCoset_iff_nonempty_and_forall_leftCoset :
    IsMulCoset S ↔ S.Nonempty ∧ ∀ a ∈ S, ∃ H : Subgroup G, S = a • (H : Set G) := by
  rw [isMulCoset_iff_nonempty_and_isMulTernaryClosed]
  exact ⟨fun ⟨hne, hS⟩ ↦ ⟨hne, fun a ha ↦
    ⟨hS.rightDirectionSubgroup ha, hS.eq_smul_rightDirectionSubgroup ha⟩⟩,
   fun ⟨⟨a, ha⟩, hall⟩ ↦ ⟨⟨a, ha⟩,
    let ⟨H, hH⟩ := hall a ha; (hH ▸ isMulCoset_leftCoset a H).isMulTernaryClosed⟩⟩

/-- `S ⊆ G` is a coset iff it is nonempty and every `a ∈ S` is a right-coset representative. -/
@[to_additive] theorem isMulCoset_iff_nonempty_and_forall_rightCoset :
    IsMulCoset S ↔ S.Nonempty ∧ ∀ a ∈ S, ∃ K : Subgroup G, S = op a • (K : Set G) := by
  rw [isMulCoset_iff_nonempty_and_isMulTernaryClosed]
  exact ⟨fun ⟨hne, hS⟩ ↦ ⟨hne, fun a ha ↦
    ⟨hS.leftDirectionSubgroup ha, hS.eq_op_smul_leftDirectionSubgroup ha⟩⟩,
   fun ⟨⟨a, ha⟩, hall⟩ ↦ ⟨⟨a, ha⟩,
    let ⟨K, hK⟩ := hall a ha; (hK ▸ isMulCoset_rightCoset a K).isMulTernaryClosed⟩⟩

/-- Prüfer–Baer five-way characterization of coset subsets of a group `G`:
(i) `S` is a left coset `g H`; (ii) `S` is a right coset `K g`;
(iii) `S` is nonempty and ternary-closed; (iv) `S` is nonempty and `S = a H` for every `a ∈ S`;
(v) `S` is nonempty and `S = K a` for every `a ∈ S`. -/
@[to_additive] theorem isMulCoset_tfae (S : Set G) :
    List.TFAE [IsMulCoset S, ∃ (g : G) (K : Subgroup G), S = op g • (K : Set G),
      S.Nonempty ∧ IsMulTernaryClosed S,
      S.Nonempty ∧ ∀ a ∈ S, ∃ H : Subgroup G, S = a • (H : Set G),
      S.Nonempty ∧ ∀ a ∈ S, ∃ K : Subgroup G, S = op a • (K : Set G)] := by
  have hall : ∀ p ∈ [IsMulCoset S, ∃ (g : G) (K : Subgroup G), S = op g • (K : Set G),
      S.Nonempty ∧ IsMulTernaryClosed S,
      S.Nonempty ∧ ∀ a ∈ S, ∃ H : Subgroup G, S = a • (H : Set G),
      S.Nonempty ∧ ∀ a ∈ S, ∃ K : Subgroup G, S = op a • (K : Set G)], p ↔ IsMulCoset S := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact Iff.rfl
    · exact isMulCoset_iff_exists_rightCoset.symm
    · exact isMulCoset_iff_nonempty_and_isMulTernaryClosed.symm
    · exact isMulCoset_iff_nonempty_and_forall_leftCoset.symm
    · exact isMulCoset_iff_nonempty_and_forall_rightCoset.symm
  exact fun p hp q hq ↦ (hall p hp).trans (hall q hq).symm

/-- An arbitrary subset `S ⊆ G` is ternary-closed if and only if `S = ∅` or `S` is a coset. -/
@[to_additive] theorem isMulTernaryClosed_iff_eq_empty_or_isMulCoset :
    IsMulTernaryClosed S ↔ S = ∅ ∨ IsMulCoset S := by
  rw [isMulCoset_iff_nonempty_and_isMulTernaryClosed]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [Set.not_nonempty_empty]
  · simp [hne, hne.ne_empty]

/-! ### Direction subgroup uniqueness, coset equality, and bilateral symmetry -/

/-- For any `g : G` and `H : Subgroup G`, the right direction set `(g H)⁻¹ (g H)` recovers `H`. -/
@[to_additive] theorem inv_leftCoset_mul_leftCoset (g : G) (H : Subgroup G) :
    (g • (H : Set G))⁻¹ * (g • (H : Set G)) = (H : Set G) := by
  have hT : IsMulTernaryClosed (g • (H : Set G)) := (isMulCoset_leftCoset g H).isMulTernaryClosed
  have hg : g ∈ g • (H : Set G) := mem_own_leftCoset H.toSubmonoid g
  rw [← hT.coe_rightDirectionSubgroup_eq_inv_mul hg, hT.coe_rightDirectionSubgroup, inv_smul_smul]

/-- For any `g : G` and `H : Subgroup G`, `(g H) (g H)⁻¹` equals `g H g⁻¹`. -/
@[to_additive] theorem leftCoset_mul_inv_leftCoset (g : G) (H : Subgroup G) :
    (g • (H : Set G)) * (g • (H : Set G))⁻¹ = (H.map (MulAut.conj g).toMonoidHom : Set G) := by
  have hT : IsMulTernaryClosed (g • (H : Set G)) := (isMulCoset_leftCoset g H).isMulTernaryClosed
  have hg : g ∈ g • (H : Set G) := mem_own_leftCoset H.toSubmonoid g
  have hdir : hT.rightDirectionSubgroup hg = H :=
    SetLike.coe_injective (by rw [hT.coe_rightDirectionSubgroup, inv_smul_smul])
  rw [← hT.coe_leftDirectionSubgroup_eq_mul_inv hg, hT.leftDirectionSubgroup_eq_map_conj, hdir]

/-- For any `g : G` and `H : Subgroup G`, the left direction set `(H g) (H g)⁻¹` recovers `H`. -/
@[to_additive] theorem rightCoset_mul_inv_rightCoset (g : G) (H : Subgroup G) :
    (op g • (H : Set G)) * (op g • (H : Set G))⁻¹ = (H : Set G) := by
  have hT : IsMulTernaryClosed (op g • (H : Set G)) :=
    (isMulCoset_rightCoset g H).isMulTernaryClosed
  have hg : g ∈ op g • (H : Set G) := mem_own_rightCoset H.toSubmonoid g
  rw [← hT.coe_leftDirectionSubgroup_eq_mul_inv hg, hT.coe_leftDirectionSubgroup, ← mul_smul,
    ← op_mul, mul_inv_cancel, op_one, one_smul]

/-- For any `g : G` and `H : Subgroup G`, `(H g)⁻¹ (H g)` equals `g⁻¹ H g`. -/
@[to_additive] theorem inv_rightCoset_mul_rightCoset (g : G) (H : Subgroup G) :
    (op g • (H : Set G))⁻¹ * (op g • (H : Set G)) = (H.map (MulAut.conj g⁻¹).toMonoidHom : Set G) :=
  by rw [rightCoset_eq_leftCoset_map_conj, inv_leftCoset_mul_leftCoset]

/-- Two left cosets `g₁ H₁` and `g₂ H₂` coincide iff `H₁ = H₂` and `g₁⁻¹ * g₂ ∈ H₁`. -/
@[to_additive] theorem leftCoset_eq_leftCoset_iff :
    g₁ • (H₁ : Set G) = g₂ • (H₂ : Set G) ↔ H₁ = H₂ ∧ g₁⁻¹ * g₂ ∈ H₁ := by
  refine ⟨fun h ↦ ?_, fun ⟨hH, hg⟩ ↦ hH ▸ (leftCoset_eq_iff H₁).mpr hg⟩
  have hH : H₁ = H₂ := SetLike.coe_injective <| by
    rw [← inv_leftCoset_mul_leftCoset g₁ H₁, h, inv_leftCoset_mul_leftCoset]
  subst hH; exact ⟨rfl, (leftCoset_eq_iff H₁).mp h⟩

/-- Two right cosets `H₁ g₁` and `H₂ g₂` coincide iff `H₁ = H₂` and `g₂ * g₁⁻¹ ∈ H₁`. -/
@[to_additive] theorem rightCoset_eq_rightCoset_iff :
    op g₁ • (H₁ : Set G) = op g₂ • (H₂ : Set G) ↔ H₁ = H₂ ∧ g₂ * g₁⁻¹ ∈ H₁ := by
  refine ⟨fun h ↦ ?_, fun ⟨hH, hg⟩ ↦ hH ▸ (rightCoset_eq_iff H₁).mpr hg⟩
  have hH : H₁ = H₂ := SetLike.coe_injective <| by
    rw [← rightCoset_mul_inv_rightCoset g₁ H₁, h, rightCoset_mul_inv_rightCoset]
  subst hH; exact ⟨rfl, (rightCoset_eq_iff H₁).mp h⟩

/-- For `g : G` and `H : Subgroup G`, `g H = H g` holds if and only if `g ∈ normalizer H`. -/
@[to_additive] theorem leftCoset_eq_rightCoset_iff_mem_normalizer :
    g • (H : Set G) = op g • (H : Set G) ↔ g ∈ normalizer (H : Set G) := by
  rw [leftCoset_eq_rightCoset_map_conj, rightCoset_eq_rightCoset_iff]
  simp [mem_normalizer_iff_map_conj_eq, eq_comm]

/-- A coset `S = g H` satisfies `S⁻¹ * S = S * S⁻¹` if and only if `g ∈ normalizer H`. -/
@[to_additive] theorem inv_leftCoset_mul_eq_mul_inv_iff_mem_normalizer :
    (g • (H : Set G))⁻¹ * (g • (H : Set G)) = (g • (H : Set G)) * (g • (H : Set G))⁻¹ ↔
      g ∈ normalizer (H : Set G) := by
  rw [inv_leftCoset_mul_leftCoset, leftCoset_mul_inv_leftCoset, SetLike.coe_set_eq, eq_comm]
  exact mem_normalizer_iff_map_conj_eq.symm

/-- A coset `g H` is simultaneously `x K` and `K x` for some `x : G` and `K : Subgroup G` if and
only if `g ∈ normalizer H`. -/
@[to_additive] theorem exists_leftCoset_and_rightCoset_iff_mem_normalizer :
    (∃ (x : G) (K : Subgroup G),
      g • (H : Set G) = x • (K : Set G) ∧ g • (H : Set G) = op x • (K : Set G)) ↔
      g ∈ normalizer (H : Set G) := by
  refine ⟨fun ⟨x, K, hleft, hright⟩ ↦ ?_,
    fun hg ↦ ⟨g, H, rfl, leftCoset_eq_rightCoset_iff_mem_normalizer.mpr hg⟩⟩
  rw [← inv_leftCoset_mul_eq_mul_inv_iff_mem_normalizer]
  calc (g • (H : Set G))⁻¹ * (g • (H : Set G))
      = (x • (K : Set G))⁻¹ * (x • (K : Set G)) := by rw [hleft]
    _ = (K : Set G) := inv_leftCoset_mul_leftCoset x K
    _ = (op x • (K : Set G)) * (op x • (K : Set G))⁻¹ := (rightCoset_mul_inv_rightCoset x K).symm
    _ = (g • (H : Set G)) * (g • (H : Set G))⁻¹ := by rw [← hright]

/-- Bilateral symmetry: `(g H)⁻¹ (g H) = (g H) (g H)⁻¹` holds iff `g H` is simultaneously `x K` and
`K x` for some `x : G` and `K : Subgroup G`. -/
@[to_additive] theorem inv_leftCoset_mul_eq_mul_inv_iff_exists_leftCoset_and_rightCoset :
    (g • (H : Set G))⁻¹ * (g • (H : Set G)) = (g • (H : Set G)) * (g • (H : Set G))⁻¹ ↔
      ∃ (x : G) (K : Subgroup G),
        g • (H : Set G) = x • (K : Set G) ∧ g • (H : Set G) = op x • (K : Set G) :=
  inv_leftCoset_mul_eq_mul_inv_iff_mem_normalizer.trans
    exists_leftCoset_and_rightCoset_iff_mem_normalizer.symm

/-! ### Stability under inversion, translation, and subgroup characterization -/

/-- Pointwise inversion preserves ternary closure. -/
@[to_additive] theorem IsMulTernaryClosed.inv (hS : IsMulTernaryClosed S) :
    IsMulTernaryClosed S⁻¹ := by
  intro u hu v hv w hw; rw [Set.mem_inv] at hu hv hw ⊢
  have hmem : w⁻¹ * (v⁻¹)⁻¹ * u⁻¹ ∈ S := hS hw hv hu
  rwa [show w⁻¹ * (v⁻¹)⁻¹ * u⁻¹ = (u * v⁻¹ * w)⁻¹ by simp [mul_assoc]] at hmem

@[to_additive (attr := simp)] lemma isMulTernaryClosed_inv :
    IsMulTernaryClosed S⁻¹ ↔ IsMulTernaryClosed S := ⟨fun h ↦ inv_inv S ▸ h.inv, .inv⟩

/-- Left translation `x • S` preserves ternary closure. -/
@[to_additive] theorem IsMulTernaryClosed.smul (hS : IsMulTernaryClosed S) (x : G) :
    IsMulTernaryClosed (x • S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
  exact ⟨a * b⁻¹ * c, hS ha hb hc, by simp [smul_eq_mul, mul_assoc]⟩

@[to_additive (attr := simp)] lemma isMulTernaryClosed_smul (x : G) :
    IsMulTernaryClosed (x • S) ↔ IsMulTernaryClosed S :=
  ⟨fun h ↦ inv_smul_smul x S ▸ h.smul x⁻¹, fun h ↦ h.smul x⟩

/-- Right translation `MulOpposite.op y • S` preserves ternary closure. -/
@[to_additive] theorem IsMulTernaryClosed.op_smul (hS : IsMulTernaryClosed S) (y : G) :
    IsMulTernaryClosed (op y • S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
  exact ⟨a * b⁻¹ * c, hS ha hb hc, by simp [mul_assoc]⟩

@[to_additive (attr := simp)] lemma isMulTernaryClosed_op_smul (y : G) :
    IsMulTernaryClosed (op y • S) ↔ IsMulTernaryClosed S :=
  ⟨fun h ↦ by
    have h' := h.op_smul y⁻¹
    rwa [← mul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul] at h', fun h ↦ h.op_smul y⟩

/-- Pointwise inversion preserves cosets. -/
@[to_additive] theorem IsMulCoset.inv (hS : IsMulCoset S) : IsMulCoset S⁻¹ :=
  isMulCoset_iff_nonempty_and_isMulTernaryClosed.mpr ⟨hS.nonempty.inv, hS.isMulTernaryClosed.inv⟩

/-- A subset `S⁻¹` is a coset if and only if `S` is a coset. -/
@[to_additive] lemma isMulCoset_inv : IsMulCoset S⁻¹ ↔ IsMulCoset S :=
  ⟨fun h ↦ inv_inv S ▸ h.inv, IsMulCoset.inv⟩

/-- Left translation `x • S` preserves cosets. -/
@[to_additive] theorem IsMulCoset.smul (hS : IsMulCoset S) (x : G) : IsMulCoset (x • S) := by
  rcases hS with ⟨g, H, rfl⟩; exact ⟨x * g, H, smul_smul x g (H : Set G)⟩

/-- A left translate `x • S` is a coset if and only if `S` is a coset. -/
@[to_additive] lemma isMulCoset_smul (x : G) : IsMulCoset (x • S) ↔ IsMulCoset S :=
  ⟨fun h ↦ inv_smul_smul x S ▸ h.smul x⁻¹, fun h ↦ h.smul x⟩

/-- Right translation `MulOpposite.op y • S` preserves cosets. -/
@[to_additive] theorem IsMulCoset.op_smul (hS : IsMulCoset S) (y : G) : IsMulCoset (op y • S) :=
  isMulCoset_iff_nonempty_and_isMulTernaryClosed.mpr
    ⟨hS.nonempty.smul_set, hS.isMulTernaryClosed.op_smul y⟩

/-- A right translate `MulOpposite.op y • S` is a coset if and only if `S` is a coset. -/
@[to_additive] lemma isMulCoset_op_smul (y : G) : IsMulCoset (op y • S) ↔ IsMulCoset S :=
  ⟨fun h ↦ by
    have h' := h.op_smul y⁻¹
    rwa [← mul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul] at h', fun h ↦ h.op_smul y⟩

/-- A ternary-closed subset `S ⊆ G` is the underlying set of a subgroup if and only if `1 ∈ S`. -/
@[to_additive] theorem IsMulTernaryClosed.exists_eq_coe_subgroup_iff (hS : IsMulTernaryClosed S) :
    (∃ H : Subgroup G, S = (H : Set G)) ↔ (1 : G) ∈ S :=
  ⟨by rintro ⟨H, rfl⟩; exact H.one_mem, fun h1 ↦
    ⟨hS.rightDirectionSubgroup h1, (hS.eq_smul_rightDirectionSubgroup h1).trans (one_smul G _)⟩⟩

/-- A coset `S ⊆ G` is the underlying set of a subgroup if and only if `1 ∈ S`. -/
@[to_additive] theorem IsMulCoset.exists_eq_coe_subgroup_iff (hS : IsMulCoset S) :
    (∃ H : Subgroup G, S = (H : Set G)) ↔ (1 : G) ∈ S :=
  hS.isMulTernaryClosed.exists_eq_coe_subgroup_iff

/-! ### Intersections of cosets and ternary-closed subsets -/

/-- If `x ∈ (g₁ H₁) ∩ (g₂ H₂)`, then `(g₁ H₁) ∩ (g₂ H₂) = x (H₁ ⊓ H₂)`. -/
@[to_additive] theorem leftCoset_inter_leftCoset_of_mem
    (hx : x ∈ (g₁ • (H₁ : Set G)) ∩ (g₂ • (H₂ : Set G))) :
    (g₁ • (H₁ : Set G)) ∩ (g₂ • (H₂ : Set G)) = x • ((H₁ ⊓ H₂ : Subgroup G) : Set G) := by
  rw [(leftCoset_eq_iff H₁).mpr ((mem_leftCoset_iff g₁).mp hx.1),
    (leftCoset_eq_iff H₂).mpr ((mem_leftCoset_iff g₂).mp hx.2), ← Set.smul_set_inter, coe_inf]

/-- Any intersection `(g₁ H₁) ∩ (g₂ H₂)` is either empty or a left coset of `H₁ ⊓ H₂`. -/
@[to_additive] theorem leftCoset_inter_leftCoset_eq_empty_or (g₁ g₂ : G) (H₁ H₂ : Subgroup G) :
    (g₁ • (H₁ : Set G)) ∩ (g₂ • (H₂ : Set G)) = ∅ ∨
      ∃ x : G, (g₁ • (H₁ : Set G)) ∩ (g₂ • (H₂ : Set G)) =
        x • ((H₁ ⊓ H₂ : Subgroup G) : Set G) := by
  rcases ((g₁ • (H₁ : Set G)) ∩ (g₂ • (H₂ : Set G))).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, leftCoset_inter_leftCoset_of_mem hx⟩

/-- Binary intersections of ternary-closed subsets are ternary-closed. -/
@[to_additive] theorem IsMulTernaryClosed.inter (hS : IsMulTernaryClosed S)
    (hT : IsMulTernaryClosed T) : IsMulTernaryClosed (S ∩ T) :=
  fun _ hx _ hy _ hz ↦ ⟨hS hx.1 hy.1 hz.1, hT hx.2 hy.2 hz.2⟩

/-- Arbitrary indexed intersections of ternary-closed subsets are ternary-closed. -/
@[to_additive] theorem isMulTernaryClosed_iInter {ι : Sort*} {f : ι → Set G}
    (hf : ∀ i, IsMulTernaryClosed (f i)) : IsMulTernaryClosed (⋂ i, f i) :=
  fun _ hx _ hy _ hz ↦ Set.mem_iInter.mpr fun i ↦
    hf i (Set.mem_iInter.mp hx i) (Set.mem_iInter.mp hy i) (Set.mem_iInter.mp hz i)

/-- Set intersections `⋂₀ 𝒜` of families of ternary-closed subsets are ternary-closed. -/
@[to_additive] theorem isMulTernaryClosed_sInter {𝒜 : Set (Set G)}
    (h𝒜 : ∀ S ∈ 𝒜, IsMulTernaryClosed S) : IsMulTernaryClosed (⋂₀ 𝒜) :=
  fun _ hx _ hy _ hz ↦ Set.mem_sInter.mpr fun S hS ↦
    h𝒜 S hS (Set.mem_sInter.mp hx S hS) (Set.mem_sInter.mp hy S hS) (Set.mem_sInter.mp hz S hS)

/-! ### The coset closure operator on `Set G` -/

/-- The coset closure operator on `Set G`, sending `s ⊆ G` to the intersection of all
ternary-closed subsets containing `s`. -/
@[to_additive /-- The additive coset closure operator on `Set G`, sending `s ⊆ G` to the
intersection of all additive ternary-closed subsets containing `s`. -/]
def mulCosetClosure : ClosureOperator (Set G) where
  toFun s := ⋂₀ {S : Set G | IsMulTernaryClosed S ∧ s ⊆ S}
  monotone' _ _ h₁₂ := Set.sInter_subset_sInter fun _ hS ↦ ⟨hS.1, h₁₂.trans hS.2⟩
  le_closure' _ _ hx := Set.mem_sInter.mpr fun _ hS ↦ hS.2 hx
  idempotent' _ := Set.Subset.antisymm
    (Set.sInter_subset_of_mem ⟨isMulTernaryClosed_sInter fun _ hS ↦ hS.1, Set.Subset.rfl⟩)
    (fun _ hx ↦ Set.mem_sInter.mpr fun _ hS ↦ hS.2 hx)
  IsClosed := IsMulTernaryClosed
  isClosed_iff :=
    ⟨fun hs ↦ Set.Subset.antisymm (Set.sInter_subset_of_mem ⟨hs, Set.Subset.rfl⟩)
      (fun _ hx ↦ Set.mem_sInter.mpr fun _ hS ↦ hS.2 hx),
     fun h ↦ h ▸ isMulTernaryClosed_sInter fun _ hS ↦ hS.1⟩

@[to_additive] lemma mulCosetClosure_def (s : Set G) :
    mulCosetClosure s = ⋂₀ {S : Set G | IsMulTernaryClosed S ∧ s ⊆ S} := rfl

/-- Every subset `s ⊆ G` is contained in its coset closure `mulCosetClosure s`. -/
@[to_additive] lemma subset_mulCosetClosure (s : Set G) : s ⊆ mulCosetClosure s :=
  mulCosetClosure.le_closure s

@[to_additive (attr := simp)] lemma isMulTernaryClosed_mulCosetClosure (s : Set G) :
    IsMulTernaryClosed (mulCosetClosure s) := mulCosetClosure.isClosed_closure s

/-- Minimality of `mulCosetClosure s` among ternary-closed supersets of `s`. -/
@[to_additive] theorem mulCosetClosure_min (hs : s ⊆ S) (hS : IsMulTernaryClosed S) :
    mulCosetClosure s ⊆ S := ClosureOperator.closure_min (c := mulCosetClosure) hs hS

/-- For a ternary-closed set `S`, `mulCosetClosure s ⊆ S` if and only if `s ⊆ S`. -/
@[to_additive] lemma mulCosetClosure_subset_iff (hS : IsMulTernaryClosed S) :
    mulCosetClosure s ⊆ S ↔ s ⊆ S :=
  ClosureOperator.IsClosed.closure_le_iff (c := mulCosetClosure) hS

/-- The coset closure of a ternary-closed subset `S` equals `S`. -/
@[to_additive] lemma IsMulTernaryClosed.mulCosetClosure_eq (hS : IsMulTernaryClosed S) :
    mulCosetClosure S = S := ClosureOperator.IsClosed.closure_eq (c := mulCosetClosure) hS

@[to_additive (attr := simp)] lemma mulCosetClosure_eq_self_iff :
    mulCosetClosure S = S ↔ IsMulTernaryClosed S := mulCosetClosure.isClosed_iff.symm

@[to_additive (attr := simp)] lemma mulCosetClosure_empty : mulCosetClosure (∅ : Set G) = ∅ :=
  isMulTernaryClosed_empty.mulCosetClosure_eq

@[to_additive (attr := simp)] lemma mulCosetClosure_univ :
    mulCosetClosure (Set.univ : Set G) = Set.univ := isMulTernaryClosed_univ.mulCosetClosure_eq

@[to_additive (attr := simp)] lemma mulCosetClosure_singleton (g : G) :
    mulCosetClosure ({g} : Set G) = {g} := (isMulTernaryClosed_singleton g).mulCosetClosure_eq

@[to_additive (attr := simp)] lemma mulCosetClosure_coe (H : Subgroup G) :
    mulCosetClosure (H : Set G) = H := (isMulTernaryClosed_coe H).mulCosetClosure_eq

@[to_additive (attr := simp)] lemma mulCosetClosure_leftCoset (g : G) (H : Subgroup G) :
    mulCosetClosure (g • (H : Set G)) = g • (H : Set G) :=
  (isMulCoset_leftCoset g H).isMulTernaryClosed.mulCosetClosure_eq

@[to_additive (attr := simp)] lemma mulCosetClosure_rightCoset (g : G) (H : Subgroup G) :
    mulCosetClosure (op g • (H : Set G)) = op g • (H : Set G) :=
  (isMulCoset_rightCoset g H).isMulTernaryClosed.mulCosetClosure_eq

@[to_additive (attr := simp)] lemma mulCosetClosure_eq_empty_iff : mulCosetClosure s = ∅ ↔ s = ∅ :=
  ⟨fun h ↦ Set.eq_empty_of_subset (subset_mulCosetClosure s) h,
   by rintro rfl; exact mulCosetClosure_empty⟩

@[to_additive (attr := simp)] lemma mulCosetClosure_nonempty_iff :
    (mulCosetClosure s).Nonempty ↔ s.Nonempty := by
  rw [← Set.ne_empty_iff_nonempty, ← Set.ne_empty_iff_nonempty, not_iff_not,
    mulCosetClosure_eq_empty_iff]

/-- The coset closure of any nonempty subset `s ⊆ G` is a coset. -/
@[to_additive] theorem isMulCoset_mulCosetClosure (hs : s.Nonempty) :
    IsMulCoset (mulCosetClosure s) :=
  isMulCoset_iff_nonempty_and_isMulTernaryClosed.mpr
    ⟨mulCosetClosure_nonempty_iff.mpr hs, isMulTernaryClosed_mulCosetClosure s⟩

/-- For any `a ∈ s`, `mulCosetClosure s = a • Subgroup.closure (a⁻¹ • s)`. -/
@[to_additive] theorem mulCosetClosure_eq_smul_closure (ha : a ∈ s) :
    mulCosetClosure s = a • (closure (a⁻¹ • s) : Set G) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine mulCosetClosure_min (fun y hy ↦ ?_) (isMulCoset_leftCoset _ _).isMulTernaryClosed
    rw [mem_leftCoset_iff, SetLike.mem_coe]; exact subset_closure ⟨y, hy, rfl⟩
  · have hT : IsMulTernaryClosed (mulCosetClosure s) := isMulTernaryClosed_mulCosetClosure s
    have haT : a ∈ mulCosetClosure s := subset_mulCosetClosure s ha
    have hle : closure (a⁻¹ • s) ≤ hT.rightDirectionSubgroup haT :=
      (closure_le _).mpr (Set.smul_set_mono (subset_mulCosetClosure s))
    exact (Set.smul_set_mono hle).trans_eq (hT.eq_smul_rightDirectionSubgroup haT).symm

/-- For any `a ∈ s`, `Subgroup.closure (a⁻¹ • s) = Subgroup.closure {x⁻¹ * y | x, y ∈ s}`. -/
@[to_additive] theorem closure_inv_smul_eq_closure_inv_mul (ha : a ∈ s) :
    closure (a⁻¹ • s) = closure {z : G | ∃ x ∈ s, ∃ y ∈ s, z = x⁻¹ * y} := by
  refine le_antisymm ((closure_le _).mpr ?_) ((closure_le _).mpr ?_)
  · rintro _ ⟨y, hy, rfl⟩; exact subset_closure ⟨a, ha, y, hy, rfl⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    have hmul := (closure (a⁻¹ • s)).mul_mem
      ((closure (a⁻¹ • s)).inv_mem (subset_closure ⟨x, hx, rfl⟩)) (subset_closure ⟨y, hy, rfl⟩)
    simpa [smul_eq_mul, mul_assoc] using hmul

/-- For any `a ∈ s`, `mulCosetClosure s = a • Subgroup.closure {x⁻¹ * y | x, y ∈ s}`. -/
@[to_additive] theorem mulCosetClosure_eq_smul_closure_inv_mul (ha : a ∈ s) :
    mulCosetClosure s = a • (closure {z : G | ∃ x ∈ s, ∃ y ∈ s, z = x⁻¹ * y} : Set G) := by
  rw [mulCosetClosure_eq_smul_closure ha, closure_inv_smul_eq_closure_inv_mul ha]

/-- For any `a ∈ s`, `mulCosetClosure s = MulOpposite.op a • Subgroup.closure (op a⁻¹ • s)`. -/
@[to_additive] theorem mulCosetClosure_eq_op_smul_closure (ha : a ∈ s) :
    mulCosetClosure s = op a • (closure (op a⁻¹ • s) : Set G) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine mulCosetClosure_min (fun y hy ↦ ?_) (isMulCoset_rightCoset _ _).isMulTernaryClosed
    rw [mem_rightCoset_iff, SetLike.mem_coe]; exact subset_closure ⟨y, hy, rfl⟩
  · have hT : IsMulTernaryClosed (mulCosetClosure s) := isMulTernaryClosed_mulCosetClosure s
    have haT : a ∈ mulCosetClosure s := subset_mulCosetClosure s ha
    have hle : closure (op a⁻¹ • s) ≤ hT.leftDirectionSubgroup haT :=
      (closure_le _).mpr (Set.smul_set_mono (subset_mulCosetClosure s))
    exact (Set.smul_set_mono hle).trans_eq (hT.eq_op_smul_leftDirectionSubgroup haT).symm

/-- For any `a ∈ s`, `Subgroup.closure (op a⁻¹ • s) = Subgroup.closure {x * y⁻¹ | x, y ∈ s}`. -/
@[to_additive] theorem closure_op_inv_smul_eq_closure_mul_inv (ha : a ∈ s) :
    closure (op a⁻¹ • s) = closure {z : G | ∃ x ∈ s, ∃ y ∈ s, z = x * y⁻¹} := by
  refine le_antisymm ((closure_le _).mpr ?_) ((closure_le _).mpr ?_)
  · rintro _ ⟨x, hx, rfl⟩; exact subset_closure ⟨x, hx, a, ha, rfl⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    have hmul := (closure (op a⁻¹ • s)).mul_mem (subset_closure ⟨x, hx, rfl⟩)
      ((closure (op a⁻¹ • s)).inv_mem (subset_closure ⟨y, hy, rfl⟩))
    simpa [op_smul_eq_mul, mul_assoc] using hmul

/-- For any `a ∈ s`, `mulCosetClosure s = op a • Subgroup.closure {x * y⁻¹ | x, y ∈ s}`. -/
@[to_additive] theorem mulCosetClosure_eq_op_smul_closure_mul_inv (ha : a ∈ s) :
    mulCosetClosure s = op a • (closure {z : G | ∃ x ∈ s, ∃ y ∈ s, z = x * y⁻¹} : Set G) :=
  (mulCosetClosure_eq_op_smul_closure ha).trans
    (congrArg (fun K : Subgroup G ↦ op a • (K : Set G)) (closure_op_inv_smul_eq_closure_mul_inv ha))

end HeapAndPruferBaer

section Homomorphism

variable {G G' F : Type*} [Group G] [Group G'] [FunLike F G G'] [MonoidHomClass F G G']

/-! ### Homomorphism images and preimages of affine cosets -/

/-- The image of a ternary-closed subset under a group homomorphism is ternary-closed. -/
@[to_additive] theorem IsMulTernaryClosed.image {S : Set G} (hS : IsMulTernaryClosed S) (f : F) :
    IsMulTernaryClosed (f '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  exact ⟨x * y⁻¹ * z, hS hx hy hz, by simp [map_mul, map_inv]⟩

/-- For `f : G →* G'`, the image of a left coset `g • H` is `f g • H.map f`. -/
@[to_additive] theorem image_leftCoset (f : G →* G') (g : G) (H : Subgroup G) :
    f '' (g • (H : Set G)) = f g • (H.map f : Set G') := by
  ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, SetLike.mem_coe, mem_map]
  exact ⟨by rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨f h, ⟨h, hh, rfl⟩, (map_mul f g h).symm⟩,
    by rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨g * h, ⟨h, hh, rfl⟩, map_mul f g h⟩⟩

/-- For `f : G →* G'`, the image of a right coset `H g` is `(H.map f) (f g)`. -/
@[to_additive] theorem image_rightCoset (f : G →* G') (g : G) (H : Subgroup G) :
    f '' (op g • (H : Set G)) = op (f g) • (H.map f : Set G') := by
  ext y; simp only [Set.mem_image, Set.mem_smul_set, op_smul_eq_mul, SetLike.mem_coe, mem_map]
  exact ⟨by rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨f h, ⟨h, hh, rfl⟩, (map_mul f h g).symm⟩,
    by rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨h * g, ⟨h, hh, rfl⟩, map_mul f h g⟩⟩

/-- The image of a coset under a group homomorphism is a coset. -/
@[to_additive] theorem IsMulCoset.image {S : Set G} (hS : IsMulCoset S) (f : F) :
    IsMulCoset (f '' S) :=
  isMulCoset_iff_nonempty_and_isMulTernaryClosed.mpr
    ⟨hS.nonempty.image f, hS.isMulTernaryClosed.image f⟩

/-- Preimages of ternary-closed subsets under group homomorphisms are ternary-closed. -/
@[to_additive] theorem IsMulTernaryClosed.preimage {T : Set G'} (hT : IsMulTernaryClosed T)
    (f : F) : IsMulTernaryClosed (f ⁻¹' T) := fun x hx y hy z hz ↦ by
  change f (x * y⁻¹ * z) ∈ T; rw [map_mul, map_mul, map_inv]; exact hT hx hy hz

/-- Group homomorphisms commute with coset closure:
`mulCosetClosure (f '' s) = f '' mulCosetClosure s`. -/
@[to_additive] theorem mulCosetClosure_image (f : F) (s : Set G) :
    mulCosetClosure (f '' s) = f '' mulCosetClosure s :=
  Set.Subset.antisymm
    (mulCosetClosure_min (Set.image_mono (subset_mulCosetClosure s))
      ((isMulTernaryClosed_mulCosetClosure s).image f))
    (Set.image_subset_iff.mpr <| mulCosetClosure_min
      (Set.image_subset_iff.mp (subset_mulCosetClosure (f '' s)))
      ((isMulTernaryClosed_mulCosetClosure (f '' s)).preimage f))

/-- `f ⁻¹' (g' • K)` is empty if and only if `g' • K` is disjoint from `f.range`. -/
@[to_additive] theorem preimage_leftCoset_eq_empty_iff (f : G →* G') (g' : G') (K : Subgroup G') :
    f ⁻¹' (g' • (K : Set G')) = ∅ ↔ Disjoint (g' • (K : Set G')) (f.range : Set G') := by
  rw [Set.eq_empty_iff_forall_notMem, Set.disjoint_left]
  exact ⟨by rintro h _ hy ⟨x, rfl⟩; exact h x hy, fun h x hx ↦ h hx ⟨x, rfl⟩⟩

/-- If `g' • K` is disjoint from `f.range`, then `f ⁻¹' (g' • K) = ∅`. -/
@[to_additive] theorem preimage_leftCoset_eq_empty_of_disjoint (f : G →* G') {g' : G'}
    {K : Subgroup G'} (h : Disjoint (g' • (K : Set G')) (f.range : Set G')) :
    f ⁻¹' (g' • (K : Set G')) = ∅ := (preimage_leftCoset_eq_empty_iff f g' K).mpr h

/-- Whenever `f x ∈ g' • K`, the preimage `f ⁻¹' (g' • K)` equals `x • K.comap f`. -/
@[to_additive] theorem preimage_leftCoset_of_mem (f : G →* G') {g' : G'} {K : Subgroup G'}
    {x : G} (hx : f x ∈ g' • (K : Set G')) :
    f ⁻¹' (g' • (K : Set G')) = x • (K.comap f : Set G) := by
  rw [(leftCoset_eq_iff K).mpr ((mem_leftCoset_iff g').mp hx)]
  ext y; simp [mem_leftCoset_iff, map_mul, map_inv]

/-- Explicit dichotomy for `f ⁻¹' (g' • K)` under `f : G →* G'`: either `g' • K` misses `f.range`
and the preimage is empty, or `f x ∈ g' • K` and `f ⁻¹' (g' • K) = x • K.comap f` for some `x`. -/
@[to_additive] theorem preimage_leftCoset_dichotomy (f : G →* G') (g' : G') (K : Subgroup G') :
    (f ⁻¹' (g' • (K : Set G')) = ∅ ∧ Disjoint (g' • (K : Set G')) (f.range : Set G')) ∨
      ∃ x : G, f x ∈ g' • (K : Set G') ∧
        f ⁻¹' (g' • (K : Set G')) = x • (K.comap f : Set G) := by
  rcases (f ⁻¹' (g' • (K : Set G'))).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
  · exact Or.inl ⟨hemp, (preimage_leftCoset_eq_empty_iff f g' K).mp hemp⟩
  · exact Or.inr ⟨x, hx, preimage_leftCoset_of_mem f hx⟩

end Homomorphism

end Subgroup

namespace AddSubgroup

/-- Subtraction-addition formulation of additive ternary closure (`x - y + z ∈ S`). -/
theorem isAddTernaryClosed_iff_sub_add {A : Type*} [AddGroup A] {S : Set A} :
    IsAddTernaryClosed S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → x - y + z ∈ S := by
  simp only [isAddTernaryClosed_iff, sub_eq_add_neg]

end AddSubgroup

/-! ### Bundled complete lattice of affine cosets -/

/-- A bundled affine coset (ternary-closed subset, possibly empty) of a group `G`, closed under
`(x, y, z) ↦ x * y⁻¹ * z`. -/
structure AffineMulCoset (G : Type*) [Group G] where
  /-- The underlying subset of `G`. -/
  carrier : Set G
  /-- Closure under `(x, y, z) ↦ x * y⁻¹ * z`. -/
  mul_inv_mul_mem' :
    ∀ ⦃x⦄, x ∈ carrier → ∀ ⦃y⦄, y ∈ carrier → ∀ ⦃z⦄, z ∈ carrier → x * y⁻¹ * z ∈ carrier

/-- A bundled affine coset (ternary-closed subset, possibly empty) of an additive group `G`, closed
under `(x, y, z) ↦ x + -y + z`. -/
structure AffineAddCoset (G : Type*) [AddGroup G] where
  /-- The underlying subset of `G`. -/
  carrier : Set G
  /-- Closure under `(x, y, z) ↦ x + -y + z`. -/
  add_neg_add_mem' :
    ∀ ⦃x⦄, x ∈ carrier → ∀ ⦃y⦄, y ∈ carrier → ∀ ⦃z⦄, z ∈ carrier → x + -y + z ∈ carrier

attribute [to_additive] AffineMulCoset

namespace AffineMulCoset

variable {G : Type*} [Group G]

/-- Coercion to `Set G` and membership on `AffineMulCoset G`. -/
@[to_additive /-- Coercion to `Set G` and membership on `AffineAddCoset G`. -/]
instance instSetLike : SetLike (AffineMulCoset G) G where
  coe A := A.carrier
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl⟩; rfl

/-- Partial order on `AffineMulCoset G` by subset inclusion. -/
@[to_additive /-- Partial order on `AffineAddCoset G` by subset inclusion. -/]
instance instPartialOrder : PartialOrder (AffineMulCoset G) := .ofSetLike (AffineMulCoset G)

/-- Two affine cosets with the same elements are equal. -/
@[to_additive (attr := ext)]
lemma ext {A B : AffineMulCoset G} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := SetLike.ext h

@[to_additive (attr := simp)] lemma coe_mk (S : Set G) (hS : Subgroup.IsMulTernaryClosed S) :
    ((⟨S, hS⟩ : AffineMulCoset G) : Set G) = S := rfl

@[to_additive (attr := simp)] lemma mem_mk {S : Set G} {hS : Subgroup.IsMulTernaryClosed S}
    {x : G} : x ∈ (⟨S, hS⟩ : AffineMulCoset G) ↔ x ∈ S := Iff.rfl

/-- Ternary closure of membership in `AffineMulCoset G`. -/
@[to_additive] theorem mul_inv_mul_mem (A : AffineMulCoset G) {x y z : G} (hx : x ∈ A)
    (hy : y ∈ A) (hz : z ∈ A) : x * y⁻¹ * z ∈ A := A.mul_inv_mul_mem' hx hy hz

@[to_additive (attr := simp)] lemma isMulTernaryClosed_coe (A : AffineMulCoset G) :
    Subgroup.IsMulTernaryClosed (A : Set G) := A.mul_inv_mul_mem'

/-- Bundled affine coset associated to a left coset `g • (H : Set G)`. -/
@[to_additive /-- Bundled additive affine coset associated to `g +ᵥ (H : Set G)`. -/]
def ofLeftCoset (g : G) (H : Subgroup G) : AffineMulCoset G where
  carrier := g • (H : Set G)
  mul_inv_mul_mem' := (Subgroup.isMulCoset_leftCoset g H).isMulTernaryClosed

@[to_additive] lemma ofLeftCoset_def (g : G) (H : Subgroup G) :
    (ofLeftCoset g H).carrier = g • (H : Set G) := rfl

@[to_additive (attr := simp, norm_cast)] lemma coe_ofLeftCoset (g : G) (H : Subgroup G) :
    (ofLeftCoset g H : Set G) = g • (H : Set G) := rfl

@[to_additive (attr := simp, grind =)] lemma mem_ofLeftCoset {g x : G} {H : Subgroup G} :
    x ∈ ofLeftCoset g H ↔ x ∈ g • (H : Set G) := Iff.rfl

/-- The empty affine coset `⊥`. -/
@[to_additive /-- The empty additive affine coset `⊥`. -/]
instance instBot : Bot (AffineMulCoset G) where bot := ⟨∅, Subgroup.isMulTernaryClosed_empty⟩

/-- The full group `Set.univ` as the top affine coset `⊤`. -/
@[to_additive /-- The full additive group `Set.univ` as the top additive affine coset `⊤`. -/]
instance instTop : Top (AffineMulCoset G) where top := ⟨Set.univ, Subgroup.isMulTernaryClosed_univ⟩

/-- Default `Inhabited` instance on `AffineMulCoset G` given by `⊥`. -/
@[to_additive /-- Default `Inhabited` instance on `AffineAddCoset G` given by `⊥`. -/]
instance instInhabited : Inhabited (AffineMulCoset G) where default := ⊥

/-- Binary infimum on `AffineMulCoset G` given by set intersection. -/
@[to_additive /-- Binary infimum on `AffineAddCoset G` given by set intersection. -/]
instance instMin : Min (AffineMulCoset G) where
  min A B := ⟨(A : Set G) ∩ B, A.isMulTernaryClosed_coe.inter B.isMulTernaryClosed_coe⟩

/-- Arbitrary infimum on `AffineMulCoset G` given by set intersection. -/
@[to_additive /-- Arbitrary infimum on `AffineAddCoset G` given by set intersection. -/]
instance instInfSet : InfSet (AffineMulCoset G) where
  sInf 𝒜 := ⟨⋂ A ∈ 𝒜, (A : Set G), Subgroup.isMulTernaryClosed_iInter fun A ↦
    Subgroup.isMulTernaryClosed_iInter fun _ ↦ A.isMulTernaryClosed_coe⟩

@[to_additive (attr := simp, norm_cast)] lemma coe_bot : ((⊥ : AffineMulCoset G) : Set G) = ∅ := rfl

@[to_additive (attr := simp)] lemma notMem_bot (x : G) : x ∉ (⊥ : AffineMulCoset G) := id

@[to_additive (attr := simp, norm_cast)] lemma coe_top :
    ((⊤ : AffineMulCoset G) : Set G) = Set.univ := rfl

@[to_additive (attr := simp)] lemma mem_top (x : G) : x ∈ (⊤ : AffineMulCoset G) := trivial

@[to_additive (attr := simp, norm_cast)] lemma coe_inf (A B : AffineMulCoset G) :
    ((A ⊓ B : AffineMulCoset G) : Set G) = (A : Set G) ∩ B := rfl

@[to_additive (attr := simp)] lemma mem_inf {A B : AffineMulCoset G} {x : G} :
    x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl

@[to_additive (attr := simp, norm_cast)] lemma coe_sInf (𝒜 : Set (AffineMulCoset G)) :
    ((sInf 𝒜 : AffineMulCoset G) : Set G) = ⋂ A ∈ 𝒜, (A : Set G) := rfl

@[to_additive (attr := simp)] lemma mem_sInf {𝒜 : Set (AffineMulCoset G)} {x : G} :
    x ∈ sInf 𝒜 ↔ ∀ A ∈ 𝒜, x ∈ A := Set.mem_iInter₂

/-- Complete lattice structure on `AffineMulCoset G` ordered by inclusion, with `⊥ = ∅`,
`⊤ = Set.univ`, and infima given by set-theoretic intersection. -/
@[to_additive /-- Complete lattice structure on `AffineAddCoset G` ordered by inclusion, with
`⊥ = ∅`, `⊤ = Set.univ`, and infima given by set-theoretic intersection. -/]
instance instCompleteLattice : CompleteLattice (AffineMulCoset G) where
  __ := completeLatticeOfInf (AffineMulCoset G) fun _ ↦
    IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf
  bot := ⊥
  bot_le := fun _ _ hx ↦ False.elim hx
  top := ⊤
  le_top := fun _ _ _ ↦ trivial
  inf := (· ⊓ ·)
  le_inf := fun _ _ _ ha hb _ hx ↦ ⟨ha hx, hb hx⟩
  inf_le_left := fun _ _ _ hx ↦ hx.1
  inf_le_right := fun _ _ _ hx ↦ hx.2

/-- Every group has at least two distinct affine cosets (`⊥ = ∅` and `⊤ = Set.univ`). -/
@[to_additive /-- Every additive group has at least two distinct affine cosets (`⊥ = ∅` and
`⊤ = Set.univ`). -/]
instance instNontrivial : Nontrivial (AffineMulCoset G) :=
  ⟨⟨⊥, ⊤, fun h ↦ notMem_bot (1 : G) (h ▸ mem_top 1)⟩⟩

@[to_additive (attr := simp, norm_cast)] lemma coe_iInf {ι : Sort*} (f : ι → AffineMulCoset G) :
    ((⨅ i, f i : AffineMulCoset G) : Set G) = ⋂ i, (f i : Set G) := by
  simp only [iInf, coe_sInf, Set.biInter_range]

@[to_additive (attr := simp)] lemma mem_iInf {ι : Sort*} {f : ι → AffineMulCoset G} {x : G} :
    x ∈ (⨅ i, f i) ↔ ∀ i, x ∈ f i := by simp only [iInf, mem_sInf, Set.forall_mem_range]

@[to_additive (attr := simp)] lemma coe_sSup (𝒜 : Set (AffineMulCoset G)) :
    ((sSup 𝒜 : AffineMulCoset G) : Set G) = Subgroup.mulCosetClosure (⋃ A ∈ 𝒜, (A : Set G)) := by
  let C : AffineMulCoset G :=
    ⟨Subgroup.mulCosetClosure (⋃ A ∈ 𝒜, (A : Set G)), Subgroup.isMulTernaryClosed_mulCosetClosure _⟩
  exact Set.Subset.antisymm
    (show sSup 𝒜 ≤ C from sSup_le fun A hA _ hx ↦
      Subgroup.subset_mulCosetClosure _ (Set.mem_biUnion hA hx))
    (Subgroup.mulCosetClosure_min (Set.iUnion₂_subset fun _ hA ↦ le_sSup hA)
      (sSup 𝒜).isMulTernaryClosed_coe)

end AffineMulCoset

/-! ### Concrete nontrivial positive and negative witnesses -/

namespace AddSubgroup

/-- The odd integers `1 +ᵥ 2ℤ` form an additive coset in `ℤ`. -/
theorem isAddCoset_odd_int : IsAddCoset ((1 : ℤ) +ᵥ (zmultiples (2 : ℤ) : Set ℤ)) :=
  isAddCoset_leftCoset 1 (zmultiples 2)

/-- The odd integers `1 +ᵥ 2ℤ` are ternary-closed under `(x, y, z) ↦ x - y + z`. -/
theorem isAddTernaryClosed_odd_int :
    IsAddTernaryClosed ((1 : ℤ) +ᵥ (zmultiples (2 : ℤ) : Set ℤ)) :=
  isAddCoset_odd_int.isAddTernaryClosed

/-- Zero does not belong to the odd coset `1 +ᵥ 2ℤ`. -/
theorem zero_notMem_odd_int : (0 : ℤ) ∉ (1 : ℤ) +ᵥ (zmultiples (2 : ℤ) : Set ℤ) := by
  rw [mem_leftAddCoset_iff, SetLike.mem_coe, mem_zmultiples_iff]
  rintro ⟨k, hk⟩; simp only [Int.zsmul_eq_mul] at hk; omega

/-- The odd coset `1 +ᵥ 2ℤ` is not the underlying set of any `AddSubgroup ℤ`. -/
theorem not_exists_coe_addSubgroup_odd_int :
    ¬ ∃ H : AddSubgroup ℤ, (1 : ℤ) +ᵥ (zmultiples (2 : ℤ) : Set ℤ) = (H : Set ℤ) :=
  isAddCoset_odd_int.exists_eq_coe_addSubgroup_iff.not.mpr zero_notMem_odd_int

/-- The subset `{0, 1, 3} ⊆ ℤ` is not ternary-closed (`0 - 1 + 3 = 2 ∉ {0, 1, 3}`). -/
theorem not_isAddTernaryClosed_zero_one_three_int : ¬ IsAddTernaryClosed ({0, 1, 3} : Set ℤ) := by
  intro h
  have hmem : (0 : ℤ) + -(1 : ℤ) + 3 ∈ ({0, 1, 3} : Set ℤ) := h (by simp) (by simp) (by simp)
  simp at hmem

/-- The nonempty subset `{0, 1, 3} ⊆ ℤ` is not an additive coset. -/
theorem not_isAddCoset_zero_one_three_int : ¬ IsAddCoset ({0, 1, 3} : Set ℤ) :=
  fun h ↦ not_isAddTernaryClosed_zero_one_three_int h.isAddTernaryClosed

/-- The additive coset closure of `{0, 1, 3} ⊆ ℤ` is all of `ℤ`. -/
theorem addCosetClosure_zero_one_three_int :
    addCosetClosure ({0, 1, 3} : Set ℤ) = Set.univ := by
  have h0 : (0 : ℤ) ∈ ({0, 1, 3} : Set ℤ) := by simp
  rw [addCosetClosure_eq_vadd_closure h0, neg_zero, zero_vadd, zero_vadd]
  refine Set.eq_univ_of_forall fun n ↦ ?_
  have h1 : (1 : ℤ) ∈ closure ({0, 1, 3} : Set ℤ) := subset_closure (by simp)
  simpa using zsmul_mem h1 n

end AddSubgroup

namespace Subgroup

private lemma permFinThree_zpowers_swap_fix_two {τ : Equiv.Perm (Fin 3)}
    (hτ : τ ∈ zpowers (Equiv.swap (0 : Fin 3) 1)) : τ 2 = 2 := by
  let fixTwo : Subgroup (Equiv.Perm (Fin 3)) :=
    { carrier := {π | π 2 = 2}
      one_mem' := rfl
      mul_mem' := fun {a b} (ha : a 2 = 2) (hb : b 2 = 2) ↦ by change a (b 2) = 2; rw [hb, ha]
      inv_mem' := fun {a} (ha : a 2 = 2) ↦ by
        change a.symm 2 = 2; nth_rw 1 [← ha]; exact a.symm_apply_apply 2 }
  exact (zpowers_le.mpr (show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide) : _ ≤ fixTwo) hτ

/-- In `Equiv.Perm (Fin 3)`, the 3-cycle `swap 0 1 * swap 1 2` does not normalize `⟨swap 0 1⟩`. -/
theorem permFinThreeCycle_notMem_normalizer :
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∉
      normalizer (zpowers (Equiv.swap (0 : Fin 3) 1) : Set (Equiv.Perm (Fin 3))) := by
  intro hnorm
  let τ01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ : Equiv.Perm (Fin 3) := τ01 * Equiv.swap 1 2
  have hconj : σ * τ01 * σ⁻¹ ∈ zpowers τ01 :=
    (mem_normalizer_iff.mp hnorm τ01).mp (mem_zpowers τ01)
  have hfix : (σ * τ01 * σ⁻¹ : Equiv.Perm (Fin 3)) 2 = 2 :=
    permFinThree_zpowers_swap_fix_two hconj
  revert hfix; decide

/-- In `Equiv.Perm (Fin 3)`, the left coset `S = (swap 0 1 * swap 1 2) • ⟨swap 0 1⟩` has distinct
right and left direction sets `S⁻¹ * S ≠ S * S⁻¹`. -/
theorem permFinThree_leftCoset_inv_mul_ne_mul_inv :
    let S : Set (Equiv.Perm (Fin 3)) :=
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) •
        (zpowers (Equiv.swap (0 : Fin 3) 1) : Set (Equiv.Perm (Fin 3)))
    S⁻¹ * S ≠ S * S⁻¹ :=
  inv_leftCoset_mul_eq_mul_inv_iff_mem_normalizer.not.mpr permFinThreeCycle_notMem_normalizer

/-- In `Equiv.Perm (Fin 3)`, `{1, swap 0 1, swap 1 2}` is neither ternary-closed nor a coset. -/
theorem not_isMulTernaryClosed_permFinThree_triple :
    ¬ IsMulTernaryClosed ({1, Equiv.swap 0 1, Equiv.swap 1 2} : Set (Equiv.Perm (Fin 3))) ∧
      ¬ IsMulCoset ({1, Equiv.swap 0 1, Equiv.swap 1 2} : Set (Equiv.Perm (Fin 3))) := by
  have hnot :
      ¬ IsMulTernaryClosed ({1, Equiv.swap 0 1, Equiv.swap 1 2} : Set (Equiv.Perm (Fin 3))) := by
    intro h
    have hmem :
        Equiv.swap (0 : Fin 3) 1 * (1 : Equiv.Perm (Fin 3))⁻¹ * Equiv.swap 1 2 ∈
          ({1, Equiv.swap 0 1, Equiv.swap 1 2} : Set (Equiv.Perm (Fin 3))) :=
      h (by simp) (by simp) (by simp)
    simp only [inv_one, mul_one, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h0 | h1 | h2
    · have := Equiv.Perm.ext_iff.mp h0 0; revert this; decide
    · have := Equiv.Perm.ext_iff.mp h1 1; revert this; decide
    · have := Equiv.Perm.ext_iff.mp h2 0; revert this; decide
  exact ⟨hnot, fun hcos ↦ hnot hcos.isMulTernaryClosed⟩

end Subgroup
