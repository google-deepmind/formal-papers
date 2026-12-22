module

public import PaperLib.Algebra.Nearring.Basic

/-!
# Normal Additive Subgroups and Nearring Ideals

Theory of normal additive subgroup subsets and left, right, and two-sided ideals in (right)
nearrings, formalized under standard Lean axioms:

1. Normal additive subgroup subsets (`PaperLib.Nearring.IsNormalAddSubgroup`) of a right nearring
   `N`, closed under `0`, addition, negation, and additive conjugation `n + s - n`, together with
   automatic normality under additive commutativity
   (`PaperLib.Nearring.isNormalAddSubgroup_of_addComm`), order isomorphism with bundled normal
   subgroups `{H : AddSubgroup N // H.Normal}` (`PaperLib.Nearring.normalAddSubgroupOrderIso`,
   `PaperLib.Nearring.IsAddSubgroupSet.isNormalAddSubgroup_iff_normal`,
   `PaperLib.Nearring.isNormalAddSubgroup_iff_exists_normal_addSubgroup`), and closure under binary,
   set-family, indexed, and bounded indexed intersections.
2. Left ideals (`PaperLib.Nearring.IsLeftIdeal`), right ideals (`PaperLib.Nearring.IsRightIdeal`),
   and two-sided ideals (`PaperLib.Nearring.IsIdeal`) of a right nearring `N` following the
   canonical Pilz–Meldrum–Clay definitions: left ideals require normal additive subgroup closure
   and the left-multiplier difference condition `n₁ * (n₂ + s) - n₁ * n₂ ∈ S` (without assuming
   `Set.univ * S ⊆ S` unless `N` is zero-symmetric, i.e. `∀ n : N, n * 0 = 0`), right ideals
   require normal additive subgroup closure and `S * Set.univ ⊆ S` (which automatically implies the
   right-multiplier difference law `(n₂ + s) * n₁ - n₂ * n₁ ∈ S` by right distributivity,
   `PaperLib.Nearring.IsRightIdeal.mul_add_right_sub_mul_mem`), and two-sided ideals combine both.
   Includes `{0}` and `Set.univ` ideal status, one-sided `N`-subgroup characterizations under
   zero-symmetry, two-sided decomposition equivalences, and closure under all four intersection
   forms.
3. Concrete non-examples and separating witnesses across `ℤ`, general left-constant nearrings
   `Nearring.LeftConst G` (where `{0}` is a two-sided ideal yet not a left `N`-subgroup for
   nontrivial `G`), `Nearring.LeftConst (ℤ × ℤ)` (`Nearring.leftConstFstZeroSet`, a proper nonzero
   two-sided ideal that is not a left `N`-subgroup), `ℤ × Nearring.LeftConst ℤ`
   (`Nearring.prodFstZeroSet`), and nontrivial non-distributive separating witnesses for right vs.
   left ideals and normal additive subgroups.

## Main definitions
- `PaperLib.Nearring.IsNormalAddSubgroup`, `PaperLib.Nearring.normalAddSubgroupOrderIso`: normal
  additive subgroup subsets of a right nearring and their order isomorphism with
  `AddSubgroup.Normal`.
- `PaperLib.Nearring.IsIdeal`, `PaperLib.Nearring.IsLeftIdeal`, `PaperLib.Nearring.IsRightIdeal`:
  two-sided, left, and right ideals of a right nearring.

## Main results
- `PaperLib.Nearring.isNormalAddSubgroup_of_addComm`,
  `PaperLib.Nearring.IsAddSubgroupSet.isNormalAddSubgroup_iff_normal`,
  `PaperLib.Nearring.isNormalAddSubgroup_iff_exists_normal_addSubgroup`: commutativity and
  bundled-normal-subgroup characterizations.
- `PaperLib.Nearring.IsRightIdeal.mul_add_right_sub_mul_mem`: automatic right-multiplier difference
  closure for right ideals in a right nearring.
- `PaperLib.Nearring.IsLeftIdeal.isLeftNSubgroup`, `PaperLib.Nearring.IsIdeal.isLeftNSubgroup`,
  `PaperLib.Nearring.isIdeal_iff_isLeftIdeal_and_isRightIdeal`,
  `PaperLib.Nearring.isLeftIdeal_iff_isNormalAddSubgroup_and_isLeftNSubgroup_and_mul_add_sub`,
  `PaperLib.Nearring.isRightIdeal_iff_isNormalAddSubgroup_and_isRightNSubgroup`: structural
  characterizations of two-sided, left, and right nearring ideals and zero-symmetric absorption.
- `PaperLib.Nearring.isIdeal_singleton_zero`, `PaperLib.Nearring.isLeftIdeal_singleton_zero`,
  `PaperLib.Nearring.isRightIdeal_singleton_zero`: `{0}` is a left, right, and two-sided ideal in
  every right nearring.
- `PaperLib.Nearring.isIdeal_and_not_isLeftNSubgroup_singleton_zero_leftConst`,
  `PaperLib.Nearring.isIdeal_and_not_isLeftNSubgroup_leftConstFstZeroSet`,
  `PaperLib.Nearring.exists_isIdeal_not_isLeftNSubgroup`,
  `PaperLib.Nearring.exists_isRightIdeal_not_isLeftIdeal`,
  `PaperLib.Nearring.exists_isLeftIdeal_not_isRightIdeal`,
  `PaperLib.Nearring.exists_isNormalAddSubgroup_not_isLeftIdeal_not_isRightIdeal`: concrete
  separating witnesses on nontrivial non-distributive right nearrings.

## References
- G. Pilz, *Near-Rings: The Theory and its Applications*, North-Holland, 1977.
- J. D. P. Meldrum, *Near-rings and their links with groups*, Pitman, 1985.
- J. R. Clay, *Nearrings: Geneses and Applications*, Oxford University Press, 1992.
-/

public section

section NormalSubgroupsAndIdeals

open scoped Pointwise
open _root_.Nearring

namespace PaperLib.Nearring

section GeneralNearring

variable {N : Type*} [Nearring N]

/-- A subset `S` of a right nearring `N` is a normal additive subgroup subset if `S` is an additive
subgroup subset of `N` and `n + s - n ∈ S` for all `n : N` and `s ∈ S`. -/
@[expose] def IsNormalAddSubgroup (S : Set N) : Prop :=
  IsAddSubgroupSet S ∧ ∀ n : N, ∀ s ∈ S, n + s - n ∈ S

/-- Characterization of `PaperLib.Nearring.IsNormalAddSubgroup S` via additive subgroup closure and
additive conjugation invariance. -/
@[grind =]
theorem isNormalAddSubgroup_iff {S : Set N} :
    IsNormalAddSubgroup S ↔ IsAddSubgroupSet S ∧ ∀ n : N, ∀ s ∈ S, n + s - n ∈ S :=
  Iff.rfl

/-- Every normal additive subgroup subset of a right nearring is an additive subgroup subset. -/
theorem IsNormalAddSubgroup.isAddSubgroupSet {S : Set N} (hS : IsNormalAddSubgroup S) :
    IsAddSubgroupSet S :=
  hS.1

/-- Every normal additive subgroup subset of a right nearring contains `0`. -/
theorem IsNormalAddSubgroup.zero_mem {S : Set N} (hS : IsNormalAddSubgroup S) : (0 : N) ∈ S :=
  hS.isAddSubgroupSet.zero_mem

/-- Every normal additive subgroup subset of a right nearring is closed under addition. -/
theorem IsNormalAddSubgroup.add_mem {S : Set N} (hS : IsNormalAddSubgroup S) {a b : N}
    (ha : a ∈ S) (hb : b ∈ S) : a + b ∈ S :=
  hS.isAddSubgroupSet.add_mem ha hb

/-- Every normal additive subgroup subset of a right nearring is closed under negation. -/
theorem IsNormalAddSubgroup.neg_mem {S : Set N} (hS : IsNormalAddSubgroup S) {a : N}
    (ha : a ∈ S) : -a ∈ S :=
  hS.isAddSubgroupSet.neg_mem ha

/-- Every normal additive subgroup subset of a right nearring is closed under subtraction. -/
theorem IsNormalAddSubgroup.sub_mem {S : Set N} (hS : IsNormalAddSubgroup S) {a b : N}
    (ha : a ∈ S) (hb : b ∈ S) : a - b ∈ S :=
  hS.isAddSubgroupSet.sub_mem ha hb

/-- Every normal additive subgroup subset of a right nearring is closed under additive conjugation
`n + s - n`. -/
theorem IsNormalAddSubgroup.conj_mem {S : Set N} (hS : IsNormalAddSubgroup S)
    (n : N) {s : N} (hs : s ∈ S) : n + s - n ∈ S :=
  hS.2 n s hs

/-- Whenever addition in a right nearring `N` is commutative, every additive subgroup subset of `N`
is automatically a normal additive subgroup subset. -/
theorem isNormalAddSubgroup_of_addComm (hcomm : ∀ a b : N, a + b = b + a) {S : Set N}
    (hS : IsAddSubgroupSet S) : IsNormalAddSubgroup S := by
  refine ⟨hS, fun n s hs ↦ ?_⟩
  rw [hcomm n s, add_sub_cancel_right]
  exact hs

/-- An additive subgroup subset `S ⊆ N` is a normal additive subgroup subset if and only if its
bundled subgroup `hS.toAddSubgroup` satisfies `AddSubgroup.Normal`. -/
theorem IsAddSubgroupSet.isNormalAddSubgroup_iff_normal {S : Set N} (hS : IsAddSubgroupSet S) :
    IsNormalAddSubgroup S ↔ hS.toAddSubgroup.Normal := by
  refine ⟨fun h ↦ ⟨fun s hs n ↦ ?_⟩, fun h ↦ ⟨hS, fun n s hs ↦ ?_⟩⟩
  · rw [hS.mem_toAddSubgroup_iff] at hs ⊢
    rw [← sub_eq_add_neg]
    exact h.conj_mem n hs
  · rw [sub_eq_add_neg, ← hS.mem_toAddSubgroup_iff]
    exact h.conj_mem s (hS.mem_toAddSubgroup_iff.mpr hs) n

/-- The bundled additive subgroup `hS.isAddSubgroupSet.toAddSubgroup` associated to a normal
additive subgroup subset `S ⊆ N` satisfies `AddSubgroup.Normal`. -/
theorem IsNormalAddSubgroup.normal {S : Set N} (hS : IsNormalAddSubgroup S) :
    hS.isAddSubgroupSet.toAddSubgroup.Normal :=
  (IsAddSubgroupSet.isNormalAddSubgroup_iff_normal hS.isAddSubgroupSet).mp hS

/-- The underlying carrier of any normal `AddSubgroup N` satisfies
`PaperLib.Nearring.IsNormalAddSubgroup`. -/
theorem isNormalAddSubgroup_carrier (H : AddSubgroup N) [H.Normal] :
    IsNormalAddSubgroup (H : Set N) := by
  refine ⟨isAddSubgroupSet_carrier H, fun n s hs ↦ ?_⟩
  rw [sub_eq_add_neg]
  exact AddSubgroup.Normal.conj_mem s hs n

end GeneralNearring

/-- Inclusion-preserving bijection between normal additive subgroup subsets of a right nearring `N`
and bundled normal subgroups `{H : AddSubgroup N // H.Normal}`. -/
@[expose] def normalAddSubgroupOrderIso (N : Type*) [Nearring N] :
    {S : Set N // IsNormalAddSubgroup S} ≃o {H : AddSubgroup N // H.Normal} where
  toFun S := ⟨S.property.isAddSubgroupSet.toAddSubgroup, S.property.normal⟩
  invFun H := ⟨(H.val : Set N), @isNormalAddSubgroup_carrier N _ H.val H.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

section GeneralNearring

variable {N : Type*} [Nearring N]

/-- Applying `normalAddSubgroupOrderIso N` bundles `S` as a normal `AddSubgroup N`. -/
@[simp, grind =]
theorem normalAddSubgroupOrderIso_apply (S : {S : Set N // IsNormalAddSubgroup S}) :
    normalAddSubgroupOrderIso N S =
        ⟨S.property.isAddSubgroupSet.toAddSubgroup, S.property.normal⟩ := rfl

/-- The underlying `AddSubgroup N` of `normalAddSubgroupOrderIso N S` is
`S.2.isAddSubgroupSet.toAddSubgroup`. -/
@[grind =]
theorem coe_normalAddSubgroupOrderIso_apply (S : {S : Set N // IsNormalAddSubgroup S}) :
    (normalAddSubgroupOrderIso N S).val = S.property.isAddSubgroupSet.toAddSubgroup := rfl

/-- Applying `(normalAddSubgroupOrderIso N).symm` wraps a normal subgroup `H` as a normal additive
subgroup subset. -/
@[simp, grind =]
theorem normalAddSubgroupOrderIso_symm_apply (H : {H : AddSubgroup N // H.Normal}) :
    (normalAddSubgroupOrderIso N).symm H =
      ⟨(H.val : Set N), @isNormalAddSubgroup_carrier N _ H.val H.property⟩ := rfl

/-- The underlying set of `(normalAddSubgroupOrderIso N).symm H` is `(H.1 : Set N)`. -/
@[grind =]
theorem coe_normalAddSubgroupOrderIso_symm_apply (H : {H : AddSubgroup N // H.Normal}) :
    ((normalAddSubgroupOrderIso N).symm H : Set N) = (H.val : Set N) := rfl

/-- A subset `S ⊆ N` satisfies `PaperLib.Nearring.IsNormalAddSubgroup` if and only if it is the
underlying carrier of some normal `H : AddSubgroup N`. -/
theorem isNormalAddSubgroup_iff_exists_normal_addSubgroup {S : Set N} :
    IsNormalAddSubgroup S ↔ ∃ (H : AddSubgroup N) (_ : H.Normal), (H : Set N) = S :=
  ⟨fun hS ↦ ⟨hS.isAddSubgroupSet.toAddSubgroup, hS.normal, hS.isAddSubgroupSet.coe_toAddSubgroup⟩,
    fun ⟨H, hNorm, hH⟩ ↦ hH ▸ @isNormalAddSubgroup_carrier N _ H hNorm⟩

/-- The zero singleton `{0}` of a right nearring is a normal additive subgroup subset. -/
theorem isNormalAddSubgroup_singleton_zero : IsNormalAddSubgroup ({0} : Set N) := by
  refine ⟨isAddSubgroupSet_singleton_zero, ?_⟩
  rintro n s rfl
  simp

/-- The whole nearring `Set.univ` is a normal additive subgroup subset. -/
theorem isNormalAddSubgroup_univ : IsNormalAddSubgroup (Set.univ : Set N) :=
  ⟨isAddSubgroupSet_univ, fun _ _ _ ↦ Set.mem_univ _⟩

/-- The binary intersection of two normal additive subgroup subsets of a right nearring is a normal
additive subgroup subset. -/
theorem IsNormalAddSubgroup.inter {S₁ S₂ : Set N}
    (h₁ : IsNormalAddSubgroup S₁) (h₂ : IsNormalAddSubgroup S₂) :
    IsNormalAddSubgroup (S₁ ∩ S₂) :=
  ⟨h₁.isAddSubgroupSet.inter h₂.isAddSubgroupSet,
    fun n _ hs ↦ ⟨h₁.conj_mem n hs.1, h₂.conj_mem n hs.2⟩⟩

/-- Any set-family intersection `⋂₀ ℬ` of normal additive subgroup subsets of a right nearring is a
normal additive subgroup subset. -/
theorem isNormalAddSubgroup_sInter {ℬ : Set (Set N)}
    (hℬ : ∀ S ∈ ℬ, IsNormalAddSubgroup S) :
    IsNormalAddSubgroup (⋂₀ ℬ) :=
  ⟨isAddSubgroupSet_sInter fun S hS ↦ (hℬ S hS).isAddSubgroupSet,
    fun n _ hs S hS ↦ (hℬ S hS).conj_mem n (hs S hS)⟩

/-- Any indexed intersection `⋂ i, S i` of normal additive subgroup subsets of a right nearring is a
normal additive subgroup subset. -/
theorem isNormalAddSubgroup_iInter {ι : Sort*} {S : ι → Set N}
    (hS : ∀ i, IsNormalAddSubgroup (S i)) :
    IsNormalAddSubgroup (⋂ i, S i) :=
  Set.sInter_range S ▸ isNormalAddSubgroup_sInter (Set.forall_mem_range.mpr hS)

/-- Any bounded indexed intersection `⋂ i ∈ I, S i` of normal additive subgroup subsets of a right
nearring is a normal additive subgroup subset. -/
theorem isNormalAddSubgroup_biInter {ι : Type*} {I : Set ι} {S : ι → Set N}
    (hS : ∀ i ∈ I, IsNormalAddSubgroup (S i)) :
    IsNormalAddSubgroup (⋂ i ∈ I, S i) :=
  isNormalAddSubgroup_iInter fun i ↦ isNormalAddSubgroup_iInter (hS i)

/-- The empty subset of a right nearring is never a normal additive subgroup subset. -/
theorem not_isNormalAddSubgroup_empty : ¬ IsNormalAddSubgroup (∅ : Set N) :=
  fun h ↦ not_isAddSubgroupSet_empty h.isAddSubgroupSet

/-- A subset `S` of a right nearring `N` is a (two-sided) ideal of `N` if `S` is a normal additive
subgroup subset of `N`, `S * Set.univ ⊆ S`, and `n₁ * (n₂ + s) - n₁ * n₂ ∈ S` for all `s ∈ S`
and `n₁, n₂ : N`. -/
@[expose] def IsIdeal (S : Set N) : Prop :=
  IsNormalAddSubgroup S ∧
    S * Set.univ ⊆ S ∧
    ∀ s ∈ S, ∀ n₁ n₂ : N, n₁ * (n₂ + s) - n₁ * n₂ ∈ S

/-- Characterization of `PaperLib.Nearring.IsIdeal S` by its three defining conditions. -/
@[grind =]
theorem isIdeal_iff {S : Set N} :
    IsIdeal S ↔
      IsNormalAddSubgroup S ∧
        S * Set.univ ⊆ S ∧
        ∀ s ∈ S, ∀ n₁ n₂ : N, n₁ * (n₂ + s) - n₁ * n₂ ∈ S :=
  Iff.rfl

/-- A subset `S` of a right nearring `N` is a left ideal of `N` if `S` is a normal additive subgroup
subset of `N` and `n₁ * (n₂ + s) - n₁ * n₂ ∈ S` for all `s ∈ S` and `n₁, n₂ : N`. -/
@[expose] def IsLeftIdeal (S : Set N) : Prop :=
  IsNormalAddSubgroup S ∧
    ∀ s ∈ S, ∀ n₁ n₂ : N, n₁ * (n₂ + s) - n₁ * n₂ ∈ S

/-- Characterization of `PaperLib.Nearring.IsLeftIdeal S` by its two defining conditions. -/
@[grind =]
theorem isLeftIdeal_iff {S : Set N} :
    IsLeftIdeal S ↔
      IsNormalAddSubgroup S ∧
        ∀ s ∈ S, ∀ n₁ n₂ : N, n₁ * (n₂ + s) - n₁ * n₂ ∈ S :=
  Iff.rfl

/-- A subset `S` of a right nearring `N` is a right ideal of `N` if `S` is a normal additive
subgroup subset of `N` and `S * Set.univ ⊆ S`. -/
@[expose] def IsRightIdeal (S : Set N) : Prop :=
  IsNormalAddSubgroup S ∧ S * Set.univ ⊆ S

/-- Characterization of `PaperLib.Nearring.IsRightIdeal S` via normal additive subgroup closure and
`S * Set.univ ⊆ S`. -/
@[grind =]
theorem isRightIdeal_iff {S : Set N} :
    IsRightIdeal S ↔ IsNormalAddSubgroup S ∧ S * Set.univ ⊆ S :=
  Iff.rfl

/-- Every left ideal of a right nearring is a normal additive subgroup subset. -/
theorem IsLeftIdeal.isNormalAddSubgroup {S : Set N} (hS : IsLeftIdeal S) :
    IsNormalAddSubgroup S :=
  hS.1

/-- Every left ideal of a right nearring is an additive subgroup subset. -/
theorem IsLeftIdeal.isAddSubgroupSet {S : Set N} (hS : IsLeftIdeal S) :
    IsAddSubgroupSet S :=
  hS.isNormalAddSubgroup.isAddSubgroupSet

/-- In a zero-symmetric right nearring (`∀ n : N, n * 0 = 0`), every left ideal `S` satisfies
`Set.univ * S ⊆ S`. -/
theorem IsLeftIdeal.univ_mul_subset {S : Set N} (hS : IsLeftIdeal S) (hz : ∀ n : N, n * 0 = 0) :
    Set.univ * S ⊆ S := by
  rintro _ ⟨n, _, s, hs, rfl⟩
  have h := hS.2 s hs n 0
  rwa [zero_add, hz n, sub_zero] at h

/-- In a zero-symmetric right nearring (`∀ n : N, n * 0 = 0`), every left ideal of `N` is a left
`N`-subgroup. -/
theorem IsLeftIdeal.isLeftNSubgroup {S : Set N} (hS : IsLeftIdeal S) (hz : ∀ n : N, n * 0 = 0) :
    IsLeftNSubgroup S :=
  isLeftNSubgroup_iff.mpr ⟨hS.isAddSubgroupSet, hS.univ_mul_subset hz⟩

/-- Every left ideal of a right nearring contains `0`. -/
theorem IsLeftIdeal.zero_mem {S : Set N} (hS : IsLeftIdeal S) : (0 : N) ∈ S :=
  hS.isNormalAddSubgroup.zero_mem

/-- Every left ideal of a right nearring is closed under addition. -/
theorem IsLeftIdeal.add_mem {S : Set N} (hS : IsLeftIdeal S) {a b : N}
    (ha : a ∈ S) (hb : b ∈ S) : a + b ∈ S :=
  hS.isNormalAddSubgroup.add_mem ha hb

/-- Every left ideal of a right nearring is closed under negation. -/
theorem IsLeftIdeal.neg_mem {S : Set N} (hS : IsLeftIdeal S) {a : N}
    (ha : a ∈ S) : -a ∈ S :=
  hS.isNormalAddSubgroup.neg_mem ha

/-- Every left ideal of a right nearring is closed under subtraction. -/
theorem IsLeftIdeal.sub_mem {S : Set N} (hS : IsLeftIdeal S) {a b : N}
    (ha : a ∈ S) (hb : b ∈ S) : a - b ∈ S :=
  hS.isNormalAddSubgroup.sub_mem ha hb

/-- Every left ideal of a right nearring is closed under additive conjugation `n + s - n`. -/
theorem IsLeftIdeal.conj_mem {S : Set N} (hS : IsLeftIdeal S)
    (n : N) {s : N} (hs : s ∈ S) : n + s - n ∈ S :=
  hS.isNormalAddSubgroup.conj_mem n hs

/-- In a zero-symmetric right nearring (`∀ n : N, n * 0 = 0`), every left ideal is closed under
left multiplication by elements of `N`. -/
theorem IsLeftIdeal.mul_left_mem {S : Set N} (hS : IsLeftIdeal S) (hz : ∀ n : N, n * 0 = 0)
    (n : N) {s : N} (hs : s ∈ S) : n * s ∈ S :=
  (hS.isLeftNSubgroup hz).mul_mem_of_mem_right n hs

/-- Every left ideal `S` of a right nearring `N` satisfies `n₁ * (n₂ + s) - n₁ * n₂ ∈ S` for
`s ∈ S`. -/
theorem IsLeftIdeal.mul_add_sub_mul_mem {S : Set N} (hS : IsLeftIdeal S)
    {s : N} (hs : s ∈ S) (n₁ n₂ : N) : n₁ * (n₂ + s) - n₁ * n₂ ∈ S :=
  hS.2 s hs n₁ n₂

/-- Every right ideal of a right nearring is a normal additive subgroup subset. -/
theorem IsRightIdeal.isNormalAddSubgroup {S : Set N} (hS : IsRightIdeal S) :
    IsNormalAddSubgroup S :=
  hS.1

/-- Every right ideal of a right nearring is an additive subgroup subset. -/
theorem IsRightIdeal.isAddSubgroupSet {S : Set N} (hS : IsRightIdeal S) :
    IsAddSubgroupSet S :=
  hS.isNormalAddSubgroup.isAddSubgroupSet

/-- Every right ideal `S` of a right nearring satisfies `S * Set.univ ⊆ S`. -/
theorem IsRightIdeal.mul_univ_subset {S : Set N} (hS : IsRightIdeal S) :
    S * Set.univ ⊆ S :=
  hS.2

/-- Every right ideal of a right nearring `N` is a right `N`-subgroup. -/
theorem IsRightIdeal.isRightNSubgroup {S : Set N} (hS : IsRightIdeal S) :
    IsRightNSubgroup S :=
  isRightNSubgroup_iff.mpr ⟨hS.isAddSubgroupSet, hS.mul_univ_subset⟩

/-- Every right ideal of a right nearring contains `0`. -/
theorem IsRightIdeal.zero_mem {S : Set N} (hS : IsRightIdeal S) : (0 : N) ∈ S :=
  hS.isNormalAddSubgroup.zero_mem

/-- Every right ideal of a right nearring is closed under addition. -/
theorem IsRightIdeal.add_mem {S : Set N} (hS : IsRightIdeal S) {a b : N}
    (ha : a ∈ S) (hb : b ∈ S) : a + b ∈ S :=
  hS.isNormalAddSubgroup.add_mem ha hb

/-- Every right ideal of a right nearring is closed under negation. -/
theorem IsRightIdeal.neg_mem {S : Set N} (hS : IsRightIdeal S) {a : N}
    (ha : a ∈ S) : -a ∈ S :=
  hS.isNormalAddSubgroup.neg_mem ha

/-- Every right ideal of a right nearring is closed under subtraction. -/
theorem IsRightIdeal.sub_mem {S : Set N} (hS : IsRightIdeal S) {a b : N}
    (ha : a ∈ S) (hb : b ∈ S) : a - b ∈ S :=
  hS.isNormalAddSubgroup.sub_mem ha hb

/-- Every right ideal of a right nearring is closed under additive conjugation `n + s - n`. -/
theorem IsRightIdeal.conj_mem {S : Set N} (hS : IsRightIdeal S)
    (n : N) {s : N} (hs : s ∈ S) : n + s - n ∈ S :=
  hS.isNormalAddSubgroup.conj_mem n hs

/-- Every right ideal of a right nearring `N` is closed under right multiplication by elements of
`N`. -/
theorem IsRightIdeal.mul_right_mem {S : Set N} (hS : IsRightIdeal S)
    {s : N} (hs : s ∈ S) (n : N) : s * n ∈ S :=
  hS.isRightNSubgroup.mul_mem_of_mem_left hs n

/-- In a right nearring, right distributivity implies that every right ideal `S` automatically
satisfies the right-multiplier difference law `(n₂ + s) * n₁ - n₂ * n₁ ∈ S` for `s ∈ S`. -/
theorem IsRightIdeal.mul_add_right_sub_mul_mem {S : Set N} (hS : IsRightIdeal S)
    {s : N} (hs : s ∈ S) (n₁ n₂ : N) : (n₂ + s) * n₁ - n₂ * n₁ ∈ S := by
  rw [_root_.Nearring.add_mul]
  exact hS.conj_mem (n₂ * n₁) (hS.mul_right_mem hs n₁)

/-- Every two-sided ideal of a right nearring is a normal additive subgroup subset. -/
theorem IsIdeal.isNormalAddSubgroup {S : Set N} (hS : IsIdeal S) :
    IsNormalAddSubgroup S :=
  hS.1

/-- Every two-sided ideal of a right nearring is an additive subgroup subset. -/
theorem IsIdeal.isAddSubgroupSet {S : Set N} (hS : IsIdeal S) :
    IsAddSubgroupSet S :=
  hS.isNormalAddSubgroup.isAddSubgroupSet

/-- Every two-sided ideal `S` of a right nearring satisfies `S * Set.univ ⊆ S`. -/
theorem IsIdeal.mul_univ_subset {S : Set N} (hS : IsIdeal S) :
    S * Set.univ ⊆ S :=
  hS.2.1

/-- In a zero-symmetric right nearring (`∀ n : N, n * 0 = 0`), every two-sided ideal `S`
satisfies `Set.univ * S ⊆ S`. -/
theorem IsIdeal.univ_mul_subset {S : Set N} (hS : IsIdeal S) (hz : ∀ n : N, n * 0 = 0) :
    Set.univ * S ⊆ S :=
  ⟨hS.1, hS.2.2⟩ |> fun hL : IsLeftIdeal S ↦ hL.univ_mul_subset hz

/-- Every two-sided ideal of a right nearring is a left ideal. -/
theorem IsIdeal.isLeftIdeal {S : Set N} (hS : IsIdeal S) : IsLeftIdeal S :=
  ⟨hS.1, hS.2.2⟩

/-- Every two-sided ideal of a right nearring is a right ideal. -/
theorem IsIdeal.isRightIdeal {S : Set N} (hS : IsIdeal S) : IsRightIdeal S :=
  ⟨hS.1, hS.2.1⟩

/-- In a zero-symmetric right nearring (`∀ n : N, n * 0 = 0`), every two-sided ideal of `N` is a
left `N`-subgroup. -/
theorem IsIdeal.isLeftNSubgroup {S : Set N} (hS : IsIdeal S) (hz : ∀ n : N, n * 0 = 0) :
    IsLeftNSubgroup S :=
  hS.isLeftIdeal.isLeftNSubgroup hz

/-- Every two-sided ideal of a right nearring `N` is a right `N`-subgroup. -/
theorem IsIdeal.isRightNSubgroup {S : Set N} (hS : IsIdeal S) : IsRightNSubgroup S :=
  hS.isRightIdeal.isRightNSubgroup

/-- Every two-sided ideal of a right nearring contains `0`. -/
theorem IsIdeal.zero_mem {S : Set N} (hS : IsIdeal S) : (0 : N) ∈ S :=
  hS.isNormalAddSubgroup.zero_mem

/-- Every two-sided ideal of a right nearring is closed under addition. -/
theorem IsIdeal.add_mem {S : Set N} (hS : IsIdeal S) {a b : N}
    (ha : a ∈ S) (hb : b ∈ S) : a + b ∈ S :=
  hS.isNormalAddSubgroup.add_mem ha hb

/-- Every two-sided ideal of a right nearring is closed under negation. -/
theorem IsIdeal.neg_mem {S : Set N} (hS : IsIdeal S) {a : N}
    (ha : a ∈ S) : -a ∈ S :=
  hS.isNormalAddSubgroup.neg_mem ha

/-- Every two-sided ideal of a right nearring is closed under subtraction. -/
theorem IsIdeal.sub_mem {S : Set N} (hS : IsIdeal S) {a b : N}
    (ha : a ∈ S) (hb : b ∈ S) : a - b ∈ S :=
  hS.isNormalAddSubgroup.sub_mem ha hb

/-- Every two-sided ideal of a right nearring is closed under additive conjugation `n + s - n`. -/
theorem IsIdeal.conj_mem {S : Set N} (hS : IsIdeal S)
    (n : N) {s : N} (hs : s ∈ S) : n + s - n ∈ S :=
  hS.isNormalAddSubgroup.conj_mem n hs

/-- Every two-sided ideal of a right nearring `N` is closed under right multiplication by elements
of `N`. -/
theorem IsIdeal.mul_right_mem {S : Set N} (hS : IsIdeal S)
    {s : N} (hs : s ∈ S) (n : N) : s * n ∈ S :=
  hS.isRightIdeal.mul_right_mem hs n

/-- In a zero-symmetric right nearring (`∀ n : N, n * 0 = 0`), every two-sided ideal is closed
under left multiplication by elements of `N`. -/
theorem IsIdeal.mul_left_mem {S : Set N} (hS : IsIdeal S) (hz : ∀ n : N, n * 0 = 0)
    (n : N) {s : N} (hs : s ∈ S) : n * s ∈ S :=
  hS.isLeftIdeal.mul_left_mem hz n hs

/-- Every two-sided ideal `S` of a right nearring `N` satisfies `n₁ * (n₂ + s) - n₁ * n₂ ∈ S` for
`s ∈ S`. -/
theorem IsIdeal.mul_add_sub_mul_mem {S : Set N} (hS : IsIdeal S)
    {s : N} (hs : s ∈ S) (n₁ n₂ : N) : n₁ * (n₂ + s) - n₁ * n₂ ∈ S :=
  hS.2.2 s hs n₁ n₂

/-- Every two-sided ideal `S` of a right nearring `N` satisfies `(n₂ + s) * n₁ - n₂ * n₁ ∈ S` for
`s ∈ S`. -/
theorem IsIdeal.mul_add_right_sub_mul_mem {S : Set N} (hS : IsIdeal S)
    {s : N} (hs : s ∈ S) (n₁ n₂ : N) : (n₂ + s) * n₁ - n₂ * n₁ ∈ S :=
  hS.isRightIdeal.mul_add_right_sub_mul_mem hs n₁ n₂

/-- A subset `S` of a right nearring `N` is a two-sided ideal if and only if it is both a left ideal
and a right ideal of `N`. -/
theorem isIdeal_iff_isLeftIdeal_and_isRightIdeal {S : Set N} :
    IsIdeal S ↔ IsLeftIdeal S ∧ IsRightIdeal S :=
  ⟨fun h ↦ ⟨h.isLeftIdeal, h.isRightIdeal⟩,
    fun ⟨⟨h1, h3⟩, ⟨_, h2⟩⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- In a zero-symmetric right nearring (`∀ n : N, n * 0 = 0`), a subset `S` is a left ideal of `N`
if and only if `S` is a normal additive subgroup subset of `N`, `S` is a left `N`-subgroup of `N`,
and `n₁ * (n₂ + s) - n₁ * n₂ ∈ S` for all `s ∈ S` and `n₁, n₂ : N`. -/
theorem isLeftIdeal_iff_isNormalAddSubgroup_and_isLeftNSubgroup_and_mul_add_sub {S : Set N}
    (hz : ∀ n : N, n * 0 = 0) :
    IsLeftIdeal S ↔
      IsNormalAddSubgroup S ∧
        IsLeftNSubgroup S ∧
        ∀ s ∈ S, ∀ n₁ n₂ : N, n₁ * (n₂ + s) - n₁ * n₂ ∈ S :=
  ⟨fun h ↦ ⟨h.isNormalAddSubgroup, h.isLeftNSubgroup hz, h.2⟩,
    fun ⟨hNorm, _, hMulAdd⟩ ↦ ⟨hNorm, hMulAdd⟩⟩

/-- A subset `S` of a right nearring `N` is a right ideal of `N` if and only if `S` is both a
normal additive subgroup subset and a right `N`-subgroup of `N`. -/
theorem isRightIdeal_iff_isNormalAddSubgroup_and_isRightNSubgroup {S : Set N} :
    IsRightIdeal S ↔ IsNormalAddSubgroup S ∧ IsRightNSubgroup S :=
  ⟨fun h ↦ ⟨h.isNormalAddSubgroup, h.isRightNSubgroup⟩,
    fun ⟨hNorm, hRight⟩ ↦ ⟨hNorm, hRight.mul_univ_subset⟩⟩

/-- Elementwise characterization of left ideals of a right nearring `N`. -/
theorem isLeftIdeal_iff_forall {S : Set N} :
    IsLeftIdeal S ↔
      IsNormalAddSubgroup S ∧
        (∀ s ∈ S, ∀ n₁ n₂ : N, n₁ * (n₂ + s) - n₁ * n₂ ∈ S) :=
  Iff.rfl

/-- Elementwise characterization of right ideals of a right nearring `N`. -/
theorem isRightIdeal_iff_forall {S : Set N} :
    IsRightIdeal S ↔
      IsNormalAddSubgroup S ∧ ∀ s ∈ S, ∀ n : N, s * n ∈ S := by
  rw [isRightIdeal_iff_isNormalAddSubgroup_and_isRightNSubgroup, isRightNSubgroup_iff_forall]
  exact ⟨fun ⟨h1, ⟨_, h2⟩⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨h1.isAddSubgroupSet, h2⟩⟩⟩

/-- Elementwise characterization of two-sided ideals of a right nearring `N`. -/
theorem isIdeal_iff_forall {S : Set N} :
    IsIdeal S ↔
      IsNormalAddSubgroup S ∧
        (∀ s ∈ S, ∀ n : N, s * n ∈ S) ∧
        (∀ s ∈ S, ∀ n₁ n₂ : N, n₁ * (n₂ + s) - n₁ * n₂ ∈ S) := by
  rw [isIdeal_iff_isLeftIdeal_and_isRightIdeal, isLeftIdeal_iff_forall, isRightIdeal_iff_forall]
  exact ⟨fun ⟨⟨h1, h3⟩, ⟨_, h2⟩⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, ⟨h1, h2⟩⟩⟩

/-- The whole nearring `Set.univ` is a two-sided ideal. -/
theorem isIdeal_univ : IsIdeal (Set.univ : Set N) :=
  ⟨isNormalAddSubgroup_univ, Set.subset_univ _, fun _ _ _ _ ↦ Set.mem_univ _⟩

/-- The whole nearring `Set.univ` is a left ideal. -/
theorem isLeftIdeal_univ : IsLeftIdeal (Set.univ : Set N) :=
  isIdeal_univ.isLeftIdeal

/-- The whole nearring `Set.univ` is a right ideal. -/
theorem isRightIdeal_univ : IsRightIdeal (Set.univ : Set N) :=
  isIdeal_univ.isRightIdeal

/-- In every right nearring `N`, the zero singleton `{0}` is a left ideal. -/
theorem isLeftIdeal_singleton_zero : IsLeftIdeal ({0} : Set N) := by
  refine ⟨isNormalAddSubgroup_singleton_zero, ?_⟩
  rintro s hs n₁ n₂
  rw [Set.mem_singleton_iff.mp hs, add_zero, sub_self]
  exact Set.mem_singleton 0

/-- In every right nearring `N`, the zero singleton `{0}` is a right ideal. -/
theorem isRightIdeal_singleton_zero : IsRightIdeal ({0} : Set N) :=
  ⟨isNormalAddSubgroup_singleton_zero, isRightNSubgroup_singleton_zero.mul_univ_subset⟩

/-- In every right nearring `N`, the zero singleton `{0}` is a two-sided ideal. -/
theorem isIdeal_singleton_zero : IsIdeal ({0} : Set N) :=
  isIdeal_iff_isLeftIdeal_and_isRightIdeal.mpr
    ⟨isLeftIdeal_singleton_zero, isRightIdeal_singleton_zero⟩

/-- The binary intersection of two left ideals of a right nearring `N` is a left ideal. -/
theorem IsLeftIdeal.inter {S₁ S₂ : Set N} (h₁ : IsLeftIdeal S₁) (h₂ : IsLeftIdeal S₂) :
    IsLeftIdeal (S₁ ∩ S₂) :=
  ⟨h₁.isNormalAddSubgroup.inter h₂.isNormalAddSubgroup,
    fun _ hs n₁ n₂ ↦ ⟨h₁.mul_add_sub_mul_mem hs.1 n₁ n₂, h₂.mul_add_sub_mul_mem hs.2 n₁ n₂⟩⟩

/-- Any set-family intersection `⋂₀ ℬ` of left ideals of a right nearring `N` is a left ideal. -/
theorem isLeftIdeal_sInter {ℬ : Set (Set N)} (hℬ : ∀ S ∈ ℬ, IsLeftIdeal S) :
    IsLeftIdeal (⋂₀ ℬ) :=
  ⟨isNormalAddSubgroup_sInter fun S hS ↦ (hℬ S hS).isNormalAddSubgroup,
    fun _ hs n₁ n₂ S hS ↦ (hℬ S hS).mul_add_sub_mul_mem (hs S hS) n₁ n₂⟩

/-- Any indexed intersection `⋂ i, S i` of left ideals of a right nearring `N` is a left ideal. -/
theorem isLeftIdeal_iInter {ι : Sort*} {S : ι → Set N} (hS : ∀ i, IsLeftIdeal (S i)) :
    IsLeftIdeal (⋂ i, S i) :=
  Set.sInter_range S ▸ isLeftIdeal_sInter (Set.forall_mem_range.mpr hS)

/-- Any bounded indexed intersection `⋂ i ∈ I, S i` of left ideals of a right nearring `N` is a
left ideal. -/
theorem isLeftIdeal_biInter {ι : Type*} {I : Set ι} {S : ι → Set N}
    (hS : ∀ i ∈ I, IsLeftIdeal (S i)) :
    IsLeftIdeal (⋂ i ∈ I, S i) :=
  isLeftIdeal_iInter fun i ↦ isLeftIdeal_iInter (hS i)

/-- The binary intersection of two right ideals of a right nearring `N` is a right ideal. -/
theorem IsRightIdeal.inter {S₁ S₂ : Set N} (h₁ : IsRightIdeal S₁) (h₂ : IsRightIdeal S₂) :
    IsRightIdeal (S₁ ∩ S₂) :=
  ⟨h₁.isNormalAddSubgroup.inter h₂.isNormalAddSubgroup,
    (h₁.isRightNSubgroup.inter h₂.isRightNSubgroup).mul_univ_subset⟩

/-- Any set-family intersection `⋂₀ ℬ` of right ideals of a right nearring `N` is a right ideal. -/
theorem isRightIdeal_sInter {ℬ : Set (Set N)} (hℬ : ∀ S ∈ ℬ, IsRightIdeal S) :
    IsRightIdeal (⋂₀ ℬ) :=
  ⟨isNormalAddSubgroup_sInter fun S hS ↦ (hℬ S hS).isNormalAddSubgroup,
    (isRightNSubgroup_sInter fun S hS ↦ (hℬ S hS).isRightNSubgroup).mul_univ_subset⟩

/-- Any indexed intersection `⋂ i, S i` of right ideals of a right nearring `N` is a right ideal. -/
theorem isRightIdeal_iInter {ι : Sort*} {S : ι → Set N} (hS : ∀ i, IsRightIdeal (S i)) :
    IsRightIdeal (⋂ i, S i) :=
  Set.sInter_range S ▸ isRightIdeal_sInter (Set.forall_mem_range.mpr hS)

/-- Any bounded indexed intersection `⋂ i ∈ I, S i` of right ideals of a right nearring `N` is a
right ideal. -/
theorem isRightIdeal_biInter {ι : Type*} {I : Set ι} {S : ι → Set N}
    (hS : ∀ i ∈ I, IsRightIdeal (S i)) :
    IsRightIdeal (⋂ i ∈ I, S i) :=
  isRightIdeal_iInter fun i ↦ isRightIdeal_iInter (hS i)

/-- The binary intersection of two two-sided ideals of a right nearring `N` is a two-sided ideal. -/
theorem IsIdeal.inter {S₁ S₂ : Set N} (h₁ : IsIdeal S₁) (h₂ : IsIdeal S₂) :
    IsIdeal (S₁ ∩ S₂) :=
  isIdeal_iff_isLeftIdeal_and_isRightIdeal.mpr
    ⟨h₁.isLeftIdeal.inter h₂.isLeftIdeal, h₁.isRightIdeal.inter h₂.isRightIdeal⟩

/-- Any set-family intersection `⋂₀ ℬ` of two-sided ideals of a right nearring `N` is a two-sided
ideal. -/
theorem isIdeal_sInter {ℬ : Set (Set N)} (hℬ : ∀ S ∈ ℬ, IsIdeal S) :
    IsIdeal (⋂₀ ℬ) :=
  isIdeal_iff_isLeftIdeal_and_isRightIdeal.mpr
    ⟨isLeftIdeal_sInter fun S hS ↦ (hℬ S hS).isLeftIdeal,
      isRightIdeal_sInter fun S hS ↦ (hℬ S hS).isRightIdeal⟩

/-- Any indexed intersection `⋂ i, S i` of two-sided ideals of a right nearring `N` is a two-sided
ideal. -/
theorem isIdeal_iInter {ι : Sort*} {S : ι → Set N} (hS : ∀ i, IsIdeal (S i)) :
    IsIdeal (⋂ i, S i) :=
  Set.sInter_range S ▸ isIdeal_sInter (Set.forall_mem_range.mpr hS)

/-- Any bounded indexed intersection `⋂ i ∈ I, S i` of two-sided ideals of a right nearring `N` is a
two-sided ideal. -/
theorem isIdeal_biInter {ι : Type*} {I : Set ι} {S : ι → Set N}
    (hS : ∀ i ∈ I, IsIdeal (S i)) :
    IsIdeal (⋂ i ∈ I, S i) :=
  isIdeal_iInter fun i ↦ isIdeal_iInter (hS i)

/-- The empty subset of a right nearring `N` is never a two-sided ideal. -/
theorem not_isIdeal_empty : ¬ IsIdeal (∅ : Set N) :=
  fun h ↦ not_isNormalAddSubgroup_empty h.isNormalAddSubgroup

/-- The empty subset of a right nearring `N` is never a left ideal. -/
theorem not_isLeftIdeal_empty : ¬ IsLeftIdeal (∅ : Set N) :=
  fun h ↦ not_isNormalAddSubgroup_empty h.isNormalAddSubgroup

/-- The empty subset of a right nearring `N` is never a right ideal. -/
theorem not_isRightIdeal_empty : ¬ IsRightIdeal (∅ : Set N) :=
  fun h ↦ not_isNormalAddSubgroup_empty h.isNormalAddSubgroup

end GeneralNearring

section ConcreteIdealWitnesses

/-- The nonempty subset `{0, 1} ⊆ ℤ` contains `0` but is not a normal additive subgroup subset. -/
theorem not_isNormalAddSubgroup_pair_zero_one_int :
    ¬ IsNormalAddSubgroup ({0, 1} : Set ℤ) :=
  fun h ↦ not_isAddSubgroupSet_pair_zero_one_int h.isAddSubgroupSet

/-- The nonempty subset `{0, 1} ⊆ ℤ` contains `0` but is not a right ideal. -/
theorem not_isRightIdeal_pair_zero_one_int :
    ¬ IsRightIdeal ({0, 1} : Set ℤ) :=
  fun h ↦ not_isRightNSubgroup_pair_zero_one_int h.isRightNSubgroup

/-- The nonempty subset `{0, 1} ⊆ ℤ` contains `0` but is not a left ideal. -/
theorem not_isLeftIdeal_pair_zero_one_int :
    ¬ IsLeftIdeal ({0, 1} : Set ℤ) :=
  fun h ↦ not_isNormalAddSubgroup_pair_zero_one_int h.isNormalAddSubgroup

/-- The nonempty subset `{0, 1} ⊆ ℤ` contains `0` but is not a two-sided ideal. -/
theorem not_isIdeal_pair_zero_one_int :
    ¬ IsIdeal ({0, 1} : Set ℤ) :=
  fun h ↦ not_isLeftIdeal_pair_zero_one_int h.isLeftIdeal

/-- In the left-constant nearring `LeftConst G` over any additive group `G`, the zero singleton
`{0}` is a left ideal. -/
theorem isLeftIdeal_singleton_zero_leftConst {G : Type*} [AddGroup G] :
    IsLeftIdeal ({0} : Set (LeftConst G)) :=
  isLeftIdeal_singleton_zero

/-- In the left-constant nearring `LeftConst G` over any additive group `G`, the zero singleton
`{0}` is a two-sided ideal. -/
theorem isIdeal_singleton_zero_leftConst {G : Type*} [AddGroup G] :
    IsIdeal ({0} : Set (LeftConst G)) :=
  isIdeal_singleton_zero

/-- In the left-constant nearring `LeftConst G` over any nontrivial additive group `G`, the zero
singleton `{0}` is a two-sided ideal that is not a left `N`-subgroup. -/
theorem isIdeal_and_not_isLeftNSubgroup_singleton_zero_leftConst
    {G : Type*} [AddGroup G] [Nontrivial G] :
    IsIdeal ({0} : Set (LeftConst G)) ∧ ¬ IsLeftNSubgroup ({0} : Set (LeftConst G)) :=
  ⟨isIdeal_singleton_zero_leftConst, not_isLeftNSubgroup_singleton_zero_leftConst⟩

/-- For every integer `d : ℤ`, the cyclic subgroup `AddSubgroup.zmultiples d` is a normal additive
subgroup subset of `ℤ`. -/
theorem isNormalAddSubgroup_zmultiples_int (d : ℤ) :
    IsNormalAddSubgroup (AddSubgroup.zmultiples d : Set ℤ) :=
  isNormalAddSubgroup_of_addComm add_comm (isAddSubgroupSet_zmultiples d)

/-- For every integer `d : ℤ`, the cyclic subgroup `AddSubgroup.zmultiples d` is a left ideal of
`ℤ`. -/
theorem isLeftIdeal_zmultiples_int (d : ℤ) :
    IsLeftIdeal (AddSubgroup.zmultiples d : Set ℤ) := by
  refine isLeftIdeal_iff.mpr ⟨isNormalAddSubgroup_zmultiples_int d, fun s hs n₁ n₂ ↦ ?_⟩
  rw [mul_add, add_sub_cancel_left]
  exact (isLeftNSubgroup_zmultiples_int d).mul_mem_of_mem_right n₁ hs

/-- For every integer `d : ℤ`, the cyclic subgroup `AddSubgroup.zmultiples d` is a right ideal of
`ℤ`. -/
theorem isRightIdeal_zmultiples_int (d : ℤ) :
    IsRightIdeal (AddSubgroup.zmultiples d : Set ℤ) :=
  isRightIdeal_iff_isNormalAddSubgroup_and_isRightNSubgroup.mpr
    ⟨isNormalAddSubgroup_zmultiples_int d, isRightNSubgroup_zmultiples_int d⟩

/-- For every integer `d : ℤ`, the cyclic subgroup `AddSubgroup.zmultiples d` is a two-sided ideal
of `ℤ`. -/
theorem isIdeal_zmultiples_int (d : ℤ) :
    IsIdeal (AddSubgroup.zmultiples d : Set ℤ) :=
  isIdeal_iff_isLeftIdeal_and_isRightIdeal.mpr
    ⟨isLeftIdeal_zmultiples_int d, isRightIdeal_zmultiples_int d⟩

/-- The proper, nonzero subset `leftConstFstZeroSet` is a normal additive subgroup subset of the
non-distributive nearring `LeftConst (ℤ × ℤ)`. -/
theorem isNormalAddSubgroup_leftConstFstZeroSet :
    IsNormalAddSubgroup leftConstFstZeroSet :=
  isNormalAddSubgroup_of_addComm add_comm isAddSubgroupSet_leftConstFstZeroSet

/-- The proper, nonzero subset `leftConstFstZeroSet` is a left ideal of `LeftConst (ℤ × ℤ)`. -/
theorem isLeftIdeal_leftConstFstZeroSet :
    IsLeftIdeal leftConstFstZeroSet := by
  refine isLeftIdeal_iff.mpr ⟨isNormalAddSubgroup_leftConstFstZeroSet, fun _ _ n₁ n₂ ↦ ?_⟩
  rw [LeftConst.mul_apply, LeftConst.mul_apply, sub_self]
  exact isNormalAddSubgroup_leftConstFstZeroSet.zero_mem

/-- The proper, nonzero subset `leftConstFstZeroSet` is a right ideal of `LeftConst (ℤ × ℤ)`. -/
theorem isRightIdeal_leftConstFstZeroSet :
    IsRightIdeal leftConstFstZeroSet :=
  isRightIdeal_iff_isNormalAddSubgroup_and_isRightNSubgroup.mpr
    ⟨isNormalAddSubgroup_leftConstFstZeroSet, isRightNSubgroup_leftConstFstZeroSet⟩

/-- The proper, nonzero subset `leftConstFstZeroSet` is a two-sided ideal of
`LeftConst (ℤ × ℤ)`. -/
theorem isIdeal_leftConstFstZeroSet :
    IsIdeal leftConstFstZeroSet :=
  isIdeal_iff_isLeftIdeal_and_isRightIdeal.mpr
    ⟨isLeftIdeal_leftConstFstZeroSet, isRightIdeal_leftConstFstZeroSet⟩

/-- The proper, nonzero two-sided ideal `leftConstFstZeroSet` of `LeftConst (ℤ × ℤ)` is not a
left `N`-subgroup. -/
theorem isIdeal_and_not_isLeftNSubgroup_leftConstFstZeroSet :
    IsIdeal leftConstFstZeroSet ∧ ¬ IsLeftNSubgroup leftConstFstZeroSet :=
  ⟨isIdeal_leftConstFstZeroSet, not_isLeftNSubgroup_leftConstFstZeroSet⟩

/-- The proper, nonzero subset `prodFstZeroSet` is a normal additive subgroup subset of the
non-distributive product nearring `ℤ × LeftConst ℤ`. -/
theorem isNormalAddSubgroup_prodFstZeroSet :
    IsNormalAddSubgroup prodFstZeroSet :=
  isNormalAddSubgroup_of_addComm add_comm isAddSubgroupSet_prodFstZeroSet

/-- The proper, nonzero subset `prodFstZeroSet` is a left ideal of the non-distributive product
nearring `ℤ × LeftConst ℤ`. -/
theorem isLeftIdeal_prodFstZeroSet :
    IsLeftIdeal prodFstZeroSet := by
  refine isLeftIdeal_iff.mpr ⟨isNormalAddSubgroup_prodFstZeroSet, fun s hs n₁ n₂ ↦ ?_⟩
  rw [mem_prodFstZeroSet_iff] at hs ⊢
  rw [Prod.fst_sub, Prod.fst_mul, Prod.fst_add, Prod.fst_mul, hs, add_zero, sub_self]

/-- The proper, nonzero subset `prodFstZeroSet` is a right ideal of the non-distributive product
nearring `ℤ × LeftConst ℤ`. -/
theorem isRightIdeal_prodFstZeroSet :
    IsRightIdeal prodFstZeroSet :=
  isRightIdeal_iff_isNormalAddSubgroup_and_isRightNSubgroup.mpr
    ⟨isNormalAddSubgroup_prodFstZeroSet, isRightNSubgroup_prodFstZeroSet⟩

/-- The proper, nonzero subset `prodFstZeroSet` is a two-sided ideal of the non-distributive product
nearring `ℤ × LeftConst ℤ`. -/
theorem isIdeal_prodFstZeroSet :
    IsIdeal prodFstZeroSet :=
  isIdeal_iff_isLeftIdeal_and_isRightIdeal.mpr
    ⟨isLeftIdeal_prodFstZeroSet, isRightIdeal_prodFstZeroSet⟩

/-- There exists a nontrivial, non-distributive right nearring admitting a proper, nonzero normal
additive subgroup subset. -/
theorem exists_nontrivial_isNormalAddSubgroup :
    ∃ (N : Type) (_ : Nearring N) (_ : Nontrivial N) (S : Set N),
      ¬ LeftDistribClass N ∧ S ≠ {0} ∧ S ≠ Set.univ ∧ IsNormalAddSubgroup S :=
  ⟨LeftConst (ℤ × ℤ), inferInstance, inferInstance, leftConstFstZeroSet,
    not_leftDistribClass_leftConst_int_prod, leftConstFstZeroSet_ne_singleton_zero,
    leftConstFstZeroSet_ne_univ, isNormalAddSubgroup_leftConstFstZeroSet⟩

/-- There exists a nontrivial, non-distributive right nearring admitting a proper, nonzero two-sided
ideal. -/
theorem exists_nontrivial_isIdeal :
    ∃ (N : Type) (_ : Nearring N) (_ : Nontrivial N) (S : Set N),
      ¬ LeftDistribClass N ∧ S ≠ {0} ∧ S ≠ Set.univ ∧ IsIdeal S :=
  ⟨ℤ × LeftConst ℤ, inferInstance, inferInstance, prodFstZeroSet,
    not_leftDistribClass_int_prod_leftConst, prodFstZeroSet_ne_singleton_zero,
    prodFstZeroSet_ne_univ, isIdeal_prodFstZeroSet⟩

/-- There exists a nontrivial, non-distributive right nearring admitting a proper, nonzero left
ideal. -/
theorem exists_nontrivial_isLeftIdeal :
    ∃ (N : Type) (_ : Nearring N) (_ : Nontrivial N) (S : Set N),
      ¬ LeftDistribClass N ∧ S ≠ {0} ∧ S ≠ Set.univ ∧ IsLeftIdeal S :=
  ⟨ℤ × LeftConst ℤ, inferInstance, inferInstance, prodFstZeroSet,
    not_leftDistribClass_int_prod_leftConst, prodFstZeroSet_ne_singleton_zero,
    prodFstZeroSet_ne_univ, isLeftIdeal_prodFstZeroSet⟩

/-- There exists a nontrivial, non-distributive right nearring admitting a proper, nonzero right
ideal. -/
theorem exists_nontrivial_isRightIdeal :
    ∃ (N : Type) (_ : Nearring N) (_ : Nontrivial N) (S : Set N),
      ¬ LeftDistribClass N ∧ S ≠ {0} ∧ S ≠ Set.univ ∧ IsRightIdeal S :=
  ⟨LeftConst (ℤ × ℤ), inferInstance, inferInstance, leftConstFstZeroSet,
    not_leftDistribClass_leftConst_int_prod, leftConstFstZeroSet_ne_singleton_zero,
    leftConstFstZeroSet_ne_univ, isRightIdeal_leftConstFstZeroSet⟩

/-- There exists a nontrivial, non-distributive right nearring admitting a proper, nonzero two-sided
ideal that is not a left `N`-subgroup. -/
theorem exists_isIdeal_not_isLeftNSubgroup :
    ∃ (N : Type) (_ : Nearring N) (_ : Nontrivial N) (S : Set N),
      ¬ LeftDistribClass N ∧ S ≠ {0} ∧ S ≠ Set.univ ∧ IsIdeal S ∧ ¬ IsLeftNSubgroup S :=
  ⟨LeftConst (ℤ × ℤ), inferInstance, inferInstance, leftConstFstZeroSet,
    not_leftDistribClass_leftConst_int_prod, leftConstFstZeroSet_ne_singleton_zero,
    leftConstFstZeroSet_ne_univ, isIdeal_leftConstFstZeroSet,
    not_isLeftNSubgroup_leftConstFstZeroSet⟩

private structure RightSkewInt where
  fst : ℤ
  snd : ℤ
  trd : ℤ

private theorem rightSkewInt_ext {x y : RightSkewInt}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) (h₃ : x.trd = y.trd) : x = y := by
  cases x
  cases y
  simp_all

private instance instNontrivialRightSkewInt : Nontrivial RightSkewInt :=
  ⟨⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, fun h ↦ by cases h⟩⟩

private instance instZeroRightSkewInt : Zero RightSkewInt where
  zero := ⟨0, 0, 0⟩

private instance instAddRightSkewInt : Add RightSkewInt where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd, x.trd + y.trd⟩

private instance instNegRightSkewInt : Neg RightSkewInt where
  neg x := ⟨-x.fst, -x.snd, -x.trd⟩

private instance instSubRightSkewInt : Sub RightSkewInt where
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd, x.trd - y.trd⟩

private instance instMulRightSkewInt : Mul RightSkewInt where
  mul x y := ⟨x.fst * y.fst, x.snd * y.fst, x.trd⟩

private instance instAddMonoidRightSkewInt : AddMonoid RightSkewInt where
  add_assoc a b c :=
    rightSkewInt_ext (add_assoc a.fst b.fst c.fst) (add_assoc a.snd b.snd c.snd)
      (add_assoc a.trd b.trd c.trd)
  zero_add a := rightSkewInt_ext (zero_add a.fst) (zero_add a.snd) (zero_add a.trd)
  add_zero a := rightSkewInt_ext (add_zero a.fst) (add_zero a.snd) (add_zero a.trd)
  nsmul n a := ⟨n • a.fst, n • a.snd, n • a.trd⟩
  nsmul_zero a := rightSkewInt_ext (zero_nsmul a.fst) (zero_nsmul a.snd) (zero_nsmul a.trd)
  nsmul_succ n a :=
    rightSkewInt_ext (succ_nsmul a.fst n) (succ_nsmul a.snd n) (succ_nsmul a.trd n)

private instance instAddCommGroupRightSkewInt : AddCommGroup RightSkewInt where
  toAddMonoid := instAddMonoidRightSkewInt
  neg_add_cancel a :=
    rightSkewInt_ext (neg_add_cancel a.fst) (neg_add_cancel a.snd) (neg_add_cancel a.trd)
  sub_eq_add_neg a b :=
    rightSkewInt_ext (sub_eq_add_neg a.fst b.fst) (sub_eq_add_neg a.snd b.snd)
      (sub_eq_add_neg a.trd b.trd)
  zsmul k a := ⟨k • a.fst, k • a.snd, k • a.trd⟩
  zsmul_zero' a := rightSkewInt_ext (zero_zsmul a.fst) (zero_zsmul a.snd) (zero_zsmul a.trd)
  zsmul_succ' n a :=
    rightSkewInt_ext (SubNegMonoid.zsmul_succ' n a.fst)
      (SubNegMonoid.zsmul_succ' n a.snd) (SubNegMonoid.zsmul_succ' n a.trd)
  zsmul_neg' n a :=
    rightSkewInt_ext (SubNegMonoid.zsmul_neg' n a.fst)
      (SubNegMonoid.zsmul_neg' n a.snd) (SubNegMonoid.zsmul_neg' n a.trd)
  add_comm a b :=
    rightSkewInt_ext (add_comm a.fst b.fst) (add_comm a.snd b.snd) (add_comm a.trd b.trd)

private instance instNearringRightSkewInt : Nearring RightSkewInt where
  mul_assoc a b c :=
    rightSkewInt_ext (Int.mul_assoc a.fst b.fst c.fst) (Int.mul_assoc a.snd b.fst c.fst) rfl
  right_distrib a b c :=
    rightSkewInt_ext (Int.add_mul a.fst b.fst c.fst) (Int.add_mul a.snd b.snd c.fst) rfl

private theorem not_leftDistribClass_rightSkewInt : ¬ LeftDistribClass RightSkewInt := fun h ↦ by
  have htrd := congr_arg RightSkewInt.trd (h.left_distrib ⟨0, 0, 1⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩)
  change (1 : ℤ) = 1 + 1 at htrd
  omega

private def rightSkewRightIdealSet : Set RightSkewInt :=
  {x : RightSkewInt | x.snd = 0 ∧ x.trd = 0}

private theorem isRightIdeal_rightSkewRightIdealSet : IsRightIdeal rightSkewRightIdealSet := by
  have hAdd : IsAddSubgroupSet rightSkewRightIdealSet := by
    refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
    · intro a b ha hb
      exact ⟨by change a.snd + b.snd = 0; rw [ha.1, hb.1, add_zero],
        by change a.trd + b.trd = 0; rw [ha.2, hb.2, add_zero]⟩
    · intro a ha
      exact ⟨by change -a.snd = 0; rw [ha.1, neg_zero],
        by change -a.trd = 0; rw [ha.2, neg_zero]⟩
  refine isRightIdeal_iff_forall.mpr ⟨isNormalAddSubgroup_of_addComm add_comm hAdd, ?_⟩
  intro s hs n
  exact ⟨by change s.snd * n.fst = 0; rw [hs.1, Int.zero_mul], hs.2⟩

private theorem not_isLeftIdeal_rightSkewRightIdealSet : ¬ IsLeftIdeal rightSkewRightIdealSet := by
  intro h
  have hmem := h.mul_add_sub_mul_mem (s := ⟨1, 0, 0⟩) ⟨rfl, rfl⟩ ⟨0, 1, 0⟩ ⟨0, 0, 0⟩
  have hsnd : (1 : ℤ) * (0 + 1) - 1 * 0 = 0 := hmem.1
  omega

private def rightSkewNormalOnlySet : Set RightSkewInt :=
  {x : RightSkewInt | x.snd = 0 ∧ x.trd = x.fst}

private theorem isNormalAddSubgroup_rightSkewNormalOnlySet :
    IsNormalAddSubgroup rightSkewNormalOnlySet := by
  have hAdd : IsAddSubgroupSet rightSkewNormalOnlySet := by
    refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
    · intro a b ha hb
      exact ⟨by change a.snd + b.snd = 0; rw [ha.1, hb.1, add_zero],
        by change a.trd + b.trd = a.fst + b.fst; rw [ha.2, hb.2]⟩
    · intro a ha
      exact ⟨by change -a.snd = 0; rw [ha.1, neg_zero],
        by change -a.trd = -a.fst; rw [ha.2]⟩
  exact isNormalAddSubgroup_of_addComm add_comm hAdd

private theorem not_isRightIdeal_rightSkewNormalOnlySet :
    ¬ IsRightIdeal rightSkewNormalOnlySet := by
  intro h
  have hmem := h.mul_right_mem (s := ⟨1, 0, 1⟩) ⟨rfl, rfl⟩ ⟨0, 0, 0⟩
  have htrd : (1 : ℤ) = 1 * 0 := hmem.2
  omega

private theorem not_isLeftIdeal_rightSkewNormalOnlySet :
    ¬ IsLeftIdeal rightSkewNormalOnlySet := by
  intro h
  have hmem := h.mul_add_sub_mul_mem (s := ⟨1, 0, 1⟩) ⟨rfl, rfl⟩ ⟨0, 1, 0⟩ ⟨0, 0, 0⟩
  have hsnd : (1 : ℤ) * (0 + 1) - 1 * 0 = 0 := hmem.1
  omega

private structure AffineInt where
  fst : ℤ
  snd : ℤ

private theorem affineInt_ext {x y : AffineInt}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x
  cases y
  simp_all

private instance instNontrivialAffineInt : Nontrivial AffineInt :=
  ⟨⟨⟨0, 0⟩, ⟨1, 0⟩, fun h ↦ by cases h⟩⟩

private instance instZeroAffineInt : Zero AffineInt where
  zero := ⟨0, 0⟩

private instance instAddAffineInt : Add AffineInt where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩

private instance instNegAffineInt : Neg AffineInt where
  neg x := ⟨-x.fst, -x.snd⟩

private instance instSubAffineInt : Sub AffineInt where
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩

private instance instMulAffineInt : Mul AffineInt where
  mul x y := ⟨x.fst * y.fst, x.fst * y.snd + x.snd⟩

private instance instAddMonoidAffineInt : AddMonoid AffineInt where
  add_assoc a b c := affineInt_ext (add_assoc a.fst b.fst c.fst) (add_assoc a.snd b.snd c.snd)
  zero_add a := affineInt_ext (zero_add a.fst) (zero_add a.snd)
  add_zero a := affineInt_ext (add_zero a.fst) (add_zero a.snd)
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  nsmul_zero a := affineInt_ext (zero_nsmul a.fst) (zero_nsmul a.snd)
  nsmul_succ n a := affineInt_ext (succ_nsmul a.fst n) (succ_nsmul a.snd n)

private instance instAddCommGroupAffineInt : AddCommGroup AffineInt where
  toAddMonoid := instAddMonoidAffineInt
  neg_add_cancel a := affineInt_ext (neg_add_cancel a.fst) (neg_add_cancel a.snd)
  sub_eq_add_neg a b := affineInt_ext (sub_eq_add_neg a.fst b.fst) (sub_eq_add_neg a.snd b.snd)
  zsmul k a := ⟨k • a.fst, k • a.snd⟩
  zsmul_zero' a := affineInt_ext (zero_zsmul a.fst) (zero_zsmul a.snd)
  zsmul_succ' n a :=
    affineInt_ext (SubNegMonoid.zsmul_succ' n a.fst) (SubNegMonoid.zsmul_succ' n a.snd)
  zsmul_neg' n a :=
    affineInt_ext (SubNegMonoid.zsmul_neg' n a.fst) (SubNegMonoid.zsmul_neg' n a.snd)
  add_comm a b := affineInt_ext (add_comm a.fst b.fst) (add_comm a.snd b.snd)

private instance instNearringAffineInt : Nearring AffineInt where
  mul_assoc a b c := by
    refine affineInt_ext (Int.mul_assoc a.fst b.fst c.fst) ?_
    change a.fst * b.fst * c.snd + (a.fst * b.snd + a.snd) =
      a.fst * (b.fst * c.snd + b.snd) + a.snd
    rw [Int.mul_add, Int.mul_assoc, Int.add_assoc]
  right_distrib a b c := by
    refine affineInt_ext (Int.add_mul a.fst b.fst c.fst) ?_
    change (a.fst + b.fst) * c.snd + (a.snd + b.snd) =
      (a.fst * c.snd + a.snd) + (b.fst * c.snd + b.snd)
    rw [Int.add_mul]
    exact add_add_add_comm (a.fst * c.snd) (b.fst * c.snd) a.snd b.snd

private theorem not_leftDistribClass_affineInt : ¬ LeftDistribClass AffineInt := fun h ↦ by
  have hsnd := congr_arg AffineInt.snd (h.left_distrib ⟨0, 1⟩ ⟨0, 0⟩ ⟨0, 0⟩)
  change (0 : ℤ) * (0 + 0) + 1 = (0 * 0 + 1) + (0 * 0 + 1) at hsnd
  omega

private def affineLeftIdealSet : Set AffineInt :=
  {x : AffineInt | x.snd = 0}

private theorem isLeftIdeal_affineLeftIdealSet : IsLeftIdeal affineLeftIdealSet := by
  have hAdd : IsAddSubgroupSet affineLeftIdealSet := by
    refine ⟨rfl, ?_, ?_⟩
    · intro a b ha hb
      change a.snd + b.snd = 0
      have ha0 : a.snd = 0 := ha
      have hb0 : b.snd = 0 := hb
      rw [ha0, hb0, add_zero]
    · intro a ha
      change -a.snd = 0
      have ha0 : a.snd = 0 := ha
      rw [ha0, neg_zero]
  refine isLeftIdeal_iff.mpr ⟨isNormalAddSubgroup_of_addComm add_comm hAdd, fun s hs n₁ n₂ ↦ ?_⟩
  change (n₁.fst * (n₂.snd + s.snd) + n₁.snd) - (n₁.fst * n₂.snd + n₁.snd) = 0
  have hs0 : s.snd = 0 := hs
  rw [hs0, add_zero, sub_self]

private theorem not_isRightIdeal_affineLeftIdealSet : ¬ IsRightIdeal affineLeftIdealSet := by
  intro h
  have hmem := h.mul_right_mem (s := ⟨1, 0⟩) rfl ⟨0, 1⟩
  have hsnd : (1 : ℤ) * 1 + 0 = 0 := hmem
  omega

/-- There exists a nontrivial, non-distributive right nearring admitting a proper, nonzero right
ideal that is not a left ideal. -/
theorem exists_isRightIdeal_not_isLeftIdeal :
    ∃ (N : Type) (_ : Nearring N) (_ : Nontrivial N) (S : Set N),
      ¬ LeftDistribClass N ∧ S ≠ {0} ∧ S ≠ Set.univ ∧ IsRightIdeal S ∧ ¬ IsLeftIdeal S := by
  refine ⟨RightSkewInt, inferInstance, inferInstance, rightSkewRightIdealSet,
    not_leftDistribClass_rightSkewInt, ?_, ?_,
    isRightIdeal_rightSkewRightIdealSet, not_isLeftIdeal_rightSkewRightIdealSet⟩
  · intro h
    have hmem : (⟨1, 0, 0⟩ : RightSkewInt) ∈ ({0} : Set RightSkewInt) :=
      h ▸ (⟨rfl, rfl⟩ : (⟨1, 0, 0⟩ : RightSkewInt) ∈ rightSkewRightIdealSet)
    have hfst := congr_arg RightSkewInt.fst (Set.mem_singleton_iff.mp hmem)
    change (1 : ℤ) = 0 at hfst
    omega
  · intro h
    have hmem : (⟨0, 1, 0⟩ : RightSkewInt) ∈ rightSkewRightIdealSet :=
      h.symm ▸ Set.mem_univ _
    have hsnd : (1 : ℤ) = 0 := hmem.1
    omega

/-- There exists a nontrivial, non-distributive right nearring admitting a proper, nonzero left
ideal that is not a right ideal. -/
theorem exists_isLeftIdeal_not_isRightIdeal :
    ∃ (N : Type) (_ : Nearring N) (_ : Nontrivial N) (S : Set N),
      ¬ LeftDistribClass N ∧ S ≠ {0} ∧ S ≠ Set.univ ∧ IsLeftIdeal S ∧ ¬ IsRightIdeal S := by
  refine ⟨AffineInt, inferInstance, inferInstance, affineLeftIdealSet,
    not_leftDistribClass_affineInt, ?_, ?_,
    isLeftIdeal_affineLeftIdealSet, not_isRightIdeal_affineLeftIdealSet⟩
  · intro h
    have hmem : (⟨1, 0⟩ : AffineInt) ∈ ({0} : Set AffineInt) :=
      h ▸ (rfl : (⟨1, 0⟩ : AffineInt) ∈ affineLeftIdealSet)
    have hfst := congr_arg AffineInt.fst (Set.mem_singleton_iff.mp hmem)
    change (1 : ℤ) = 0 at hfst
    omega
  · intro h
    have hmem : (⟨0, 1⟩ : AffineInt) ∈ affineLeftIdealSet := h.symm ▸ Set.mem_univ _
    have hsnd : (1 : ℤ) = 0 := hmem
    omega

/-- There exists a nontrivial, non-distributive right nearring admitting a proper, nonzero normal
additive subgroup subset that is neither a left ideal nor a right ideal. -/
theorem exists_isNormalAddSubgroup_not_isLeftIdeal_not_isRightIdeal :
    ∃ (N : Type) (_ : Nearring N) (_ : Nontrivial N) (S : Set N),
      ¬ LeftDistribClass N ∧ S ≠ {0} ∧ S ≠ Set.univ ∧
        IsNormalAddSubgroup S ∧ ¬ IsLeftIdeal S ∧ ¬ IsRightIdeal S := by
  refine ⟨RightSkewInt, inferInstance, inferInstance, rightSkewNormalOnlySet,
    not_leftDistribClass_rightSkewInt, ?_, ?_,
    isNormalAddSubgroup_rightSkewNormalOnlySet,
    not_isLeftIdeal_rightSkewNormalOnlySet, not_isRightIdeal_rightSkewNormalOnlySet⟩
  · intro h
    have hmem : (⟨1, 0, 1⟩ : RightSkewInt) ∈ ({0} : Set RightSkewInt) :=
      h ▸ (⟨rfl, rfl⟩ : (⟨1, 0, 1⟩ : RightSkewInt) ∈ rightSkewNormalOnlySet)
    have hfst := congr_arg RightSkewInt.fst (Set.mem_singleton_iff.mp hmem)
    change (1 : ℤ) = 0 at hfst
    omega
  · intro h
    have hmem : (⟨0, 0, 1⟩ : RightSkewInt) ∈ rightSkewNormalOnlySet :=
      h.symm ▸ Set.mem_univ _
    have htrd : (1 : ℤ) = 0 := hmem.2
    omega

end ConcreteIdealWitnesses

end PaperLib.Nearring

end NormalSubgroupsAndIdeals
