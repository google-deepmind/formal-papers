module

public import PaperLib.Algebra.AffineMonoid.Basic
public import PaperLib.Algebra.AffineMonoid.HilbertBasis
public import Mathlib.Algebra.Group.Submonoid.Saturation


/-!
# Faces of Commutative and Affine Additive Monoids

This module develops the intrinsic face theory of additive commutative monoids and affine additive
monoids on Mathlib's canonical `AddSubmonoid.AddSaturated` predicate and bundled complete lattice
`SaturatedAddSubmonoid M` (extending `Mathlib.Algebra.Group.Submonoid.Saturation`).

We identify the bottom face `(⊥ : SaturatedAddSubmonoid M)` with the unit submonoid
`AddMonoid.unitAddSubmonoid M`, characterize when the zero submonoid is a face, prove restriction
of additive units, additive irreducibles, and the Hilbert basis `AffineAddMonoid.hilbertBasis` to
faces, construct exposed kernel faces cut out by nonnegative integral linear forms, establish
generator restriction (`closure (S ∩ F) = F`), permanence of finite generation and the affine
monoid property, finiteness of the face lattice `SaturatedAddSubmonoid M`, generation of every
finitely generated face as the face saturation of a single interior element, Grothendieck subgroup
separation, and strict dimension drop `dim F < dim G` along proper face inclusions. Finally, we
exhibit the four distinct faces of `ℕ × ℕ` of dimensions `0, 1, 1, 2` alongside nontrivial
non-face witnesses `2ℕ ⊆ ℕ` and `{0} ⊆ ℤ`.

## Main declarations

- `AddSubmonoid.instAddCancelCommMonoid`, `AddSubmonoid.instHasUniqueDiv`,
  `SaturatedAddSubmonoid.instAddCancelCommMonoid`, `SaturatedAddSubmonoid.instHasUniqueDiv`,
  `SaturatedAddSubmonoid.instSubsingletonAddUnits`, `SaturatedAddSubmonoid.instAddMonoidFG`,
  `SaturatedAddSubmonoid.instAddMonoidFGToAddSubmonoid`: inherited cancellativity, torsion-freeness,
  pointedness, and finite generation on additive submonoids and faces.
- `AddSubmonoid.mem_saturation_bot_iff`, `SaturatedAddSubmonoid.toAddSubmonoid_bot`,
  `AddSubmonoid.toAddSubmonoid_saturation_bot`,
  `AddSubmonoid.addSaturated_bot_iff_subsingleton_addUnits`,
  `SaturatedAddSubmonoid.toAddSubmonoid_bot_eq_bot_iff`: identification of the bottom face with
  `AddMonoid.unitAddSubmonoid M` and pointedness criterion for `{0}` to be a face.
- `AddSubmonoid.AddSaturated.isAddUnit_coe_iff`, `SaturatedAddSubmonoid.isAddUnit_coe_iff`,
  `AddSubmonoid.AddSaturated.subsingleton_addUnits_iff`,
  `AddSubmonoid.AddSaturated.addIrreducible_coe_iff`,
  `SaturatedAddSubmonoid.addIrreducible_coe_iff`,
  `AddSubmonoid.AddSaturated.setOf_addIrreducible_eq`: restriction of additive units and additive
  irreducibles to faces.
- `AddSubmonoid.AddSaturated.closure_inter_eq`, `AddSubmonoid.AddSaturated.fg_of_fg`,
  `AddSubmonoid.AddSaturated.addMonoidFG`, `AddSubmonoid.AddSaturated.isAffineAddMonoid`,
  `SaturatedAddSubmonoid.isAffineAddMonoid`: generator restriction and permanence of finite
  generation and `IsAffineAddMonoid` on faces.
- `AddSubmonoid.AddSaturated.mem_hilbertBasis_iff`,
  `AddSubmonoid.AddSaturated.hilbertBasis_eq_preimage`,
  `AddSubmonoid.AddSaturated.map_subtype_hilbertBasis`,
  `SaturatedAddSubmonoid.mem_hilbertBasis_iff`,
  `SaturatedAddSubmonoid.hilbertBasis_eq_preimage`,
  `SaturatedAddSubmonoid.map_subtype_hilbertBasis`,
  `SaturatedAddSubmonoid.closure_hilbertBasis_eq`: Hilbert basis of a face as the intersection of
  the ambient Hilbert basis with the face.
- `AddMonoidHom.addSaturated_mker_of_nonneg`, `AddMonoidHom.kerFace`, `AddMonoidHom.kerFace_def`,
  `AddMonoidHom.mem_kerFace_iff`, `AddMonoidHom.toAddSubmonoid_kerFace`,
  `AddMonoidHom.coe_kerFace`: exposed kernel faces of nonnegative homomorphisms `φ : M →+ ℤ`.
- `SaturatedAddSubmonoid.instFinite`,
  `AddSubmonoid.AddSaturated.mem_iff_exists_add_eq_nsmul_sum`,
  `AddSubmonoid.AddSaturated.saturation_closure_singleton_sum`,
  `SaturatedAddSubmonoid.saturation_closure_singleton_sum`,
  `SaturatedAddSubmonoid.exists_saturation_closure_singleton`: finiteness of the face lattice and
  single-interior-element face saturation.
- `AddSubmonoid.AddSaturated.of_mem_closure_image_iff`,
  `SaturatedAddSubmonoid.of_mem_closure_image_iff`, `AddSubmonoid.dim_le_of_le`,
  `AddSubmonoid.AddSaturated.dim_lt_of_lt`, `AddSubmonoid.AddSaturated.dim_lt_dim_of_ne_top`,
  `SaturatedAddSubmonoid.dim_le_of_le`, `SaturatedAddSubmonoid.dim_lt_of_lt`,
  `SaturatedAddSubmonoid.dim_lt_dim_of_ne_top`: Grothendieck subgroup separation and strict
  dimension drop along proper face inclusions.
- `SaturatedAddSubmonoid.natProdBotFace`, `SaturatedAddSubmonoid.natProdFstFace`,
  `SaturatedAddSubmonoid.natProdSndFace`, `SaturatedAddSubmonoid.natProdTopFace`,
  `SaturatedAddSubmonoid.nodup_natProdFaces`, `AddSubmonoid.fg_closure_two_nat`,
  `AddSubmonoid.not_addSaturated_closure_two_nat`, `AddSubmonoid.dim_closure_two_nat`,
  `AddSubmonoid.not_addSaturated_bot_int`: concrete face and non-face witnesses on `ℕ × ℕ`, `ℕ`,
  and `ℤ`.
-/

@[expose] public section

open Algebra Function

/-! ### Inherited Algebraic Instances on Submonoids and Bundled Faces -/

namespace AddSubmonoid

/-- Every additive submonoid of a cancellative additive commutative monoid is an
`AddCancelCommMonoid`. -/
instance instAddCancelCommMonoid {M : Type*} [AddCommMonoid M] [IsCancelAdd M]
    (S : AddSubmonoid M) : AddCancelCommMonoid S :=
  { S.toAddCommMonoid with add_left_cancel := fun _ _ _ ↦ add_left_cancel }

/-- Every additive submonoid of a torsion-free additive commutative monoid inherits
`HasUniqueDiv`. -/
instance instHasUniqueDiv {M : Type*} [AddCommMonoid M] [HasUniqueDiv M]
    (S : AddSubmonoid M) : HasUniqueDiv S :=
  Function.Injective.hasUniqueDiv S.subtype S.subtype_injective

end AddSubmonoid

namespace SaturatedAddSubmonoid

/-- Every bundled face (`SaturatedAddSubmonoid`) of a cancellative additive commutative monoid is
an `AddCancelCommMonoid`. -/
instance instAddCancelCommMonoid {M : Type*} [AddCommMonoid M] [IsCancelAdd M]
    (F : SaturatedAddSubmonoid M) : AddCancelCommMonoid F :=
  { AddSubmonoidClass.toAddCommMonoid F with add_left_cancel := fun _ _ _ ↦ add_left_cancel }

/-- Every bundled face (`SaturatedAddSubmonoid`) of a torsion-free additive commutative monoid
inherits `HasUniqueDiv`. -/
instance instHasUniqueDiv {M : Type*} [AddCommMonoid M] [HasUniqueDiv M]
    (F : SaturatedAddSubmonoid M) : HasUniqueDiv F :=
  Function.Injective.hasUniqueDiv F.toAddSubmonoid.subtype F.toAddSubmonoid.subtype_injective

/-- Every bundled face of a pointed additive commutative monoid is pointed. -/
instance instSubsingletonAddUnits {M : Type*} [AddCommMonoid M] [Subsingleton (AddUnits M)]
    (F : SaturatedAddSubmonoid M) : Subsingleton (AddUnits F) :=
  inferInstanceAs (Subsingleton (AddUnits F.toAddSubmonoid))

end SaturatedAddSubmonoid

/-! ### Bottom Face, Unit Restriction, Generator Restriction, and Hilbert Basis Restriction -/

namespace SaturatedAddSubmonoid

section BottomFace

variable {M : Type*} [AddCommMonoid M]

/-- The underlying additive submonoid of the bottom face `(⊥ : SaturatedAddSubmonoid M)` equals
the unit submonoid `AddMonoid.unitAddSubmonoid M`. -/
@[simp]
theorem toAddSubmonoid_bot :
    (⊥ : SaturatedAddSubmonoid M).toAddSubmonoid = AddMonoid.unitAddSubmonoid M := by
  ext x
  rw [mem_toAddSubmonoid, mem_bot_iff, AddMonoid.mem_unitAddSubmonoid_iff]

/-- The bottom face of an additive commutative monoid `M` is the zero submonoid `⊥` if and only if
`M` is pointed (`Subsingleton (AddUnits M)`). -/
theorem toAddSubmonoid_bot_eq_bot_iff :
    (⊥ : SaturatedAddSubmonoid M).toAddSubmonoid = ⊥ ↔ Subsingleton (AddUnits M) := by
  rw [toAddSubmonoid_bot, SetLike.ext_iff]
  refine ⟨fun h ↦ Subsingleton.addUnits_of_isAddUnit fun x hx ↦ ?_, fun h x ↦ ?_⟩
  · exact AddSubmonoid.mem_bot.mp ((h x).mp (AddMonoid.mem_unitAddSubmonoid_iff.mpr hx))
  · rw [AddMonoid.mem_unitAddSubmonoid_iff, AddSubmonoid.mem_bot, isAddUnit_iff_eq_zero]

end BottomFace

end SaturatedAddSubmonoid

namespace AddSubmonoid

section AddCommMonoid

variable {M : Type*} [AddCommMonoid M]

/-- An element of an additive commutative monoid belongs to the face saturation of `⊥` if and only
if it is an additive unit. -/
theorem mem_saturation_bot_iff {x : M} :
    x ∈ (⊥ : AddSubmonoid M).saturation ↔ IsAddUnit x := by
  rw [saturation_bot, SaturatedAddSubmonoid.mem_bot_iff]

/-- The face saturation of `(⊥ : AddSubmonoid M)` has underlying additive submonoid equal to the
unit submonoid `AddMonoid.unitAddSubmonoid M`. -/
theorem toAddSubmonoid_saturation_bot :
    (⊥ : AddSubmonoid M).saturation.toAddSubmonoid = AddMonoid.unitAddSubmonoid M := by
  rw [saturation_bot, SaturatedAddSubmonoid.toAddSubmonoid_bot]

/-- The zero submonoid `⊥` of an additive commutative monoid `M` is a face if and only if `M` is
pointed (`Subsingleton (AddUnits M)`). -/
theorem addSaturated_bot_iff_subsingleton_addUnits :
    (⊥ : AddSubmonoid M).AddSaturated ↔ Subsingleton (AddUnits M) := by
  constructor
  · intro hbot
    refine Subsingleton.addUnits_of_isAddUnit fun a ha ↦ ?_
    obtain ⟨b, hab⟩ := ha.exists_neg
    exact mem_bot.mp (hbot (mem_bot.mpr hab)).1
  · intro _ x y hxy
    have hx : IsAddUnit x := isAddUnit_iff_exists_neg.mpr ⟨y, mem_bot.mp hxy⟩
    have hy : IsAddUnit y := isAddUnit_iff_exists_neg'.mpr ⟨x, mem_bot.mp hxy⟩
    exact ⟨mem_bot.mpr hx.eq_zero, mem_bot.mpr hy.eq_zero⟩

namespace AddSaturated

variable {F : AddSubmonoid M} (hF : F.AddSaturated)

include hF in
/-- An element of a face `F` of an additive commutative monoid `M` is an additive unit in `M` if
and only if it is an additive unit in `F`. -/
@[simp]
theorem isAddUnit_coe_iff (x : F) : IsAddUnit (x : M) ↔ IsAddUnit x := by
  constructor
  · intro hx
    obtain ⟨y, hxy⟩ := hx.exists_neg
    have hyF : y ∈ F := (hF (hxy.symm ▸ F.zero_mem)).2
    exact isAddUnit_iff_exists_neg.mpr ⟨⟨y, hyF⟩, Subtype.ext hxy⟩
  · intro hx
    obtain ⟨y, hxy⟩ := hx.exists_neg
    exact isAddUnit_iff_exists_neg.mpr ⟨y, congrArg Subtype.val hxy⟩

include hF in
/-- A face `F` of an additive commutative monoid `M` is pointed if and only if `M` is pointed. -/
theorem subsingleton_addUnits_iff : Subsingleton (AddUnits F) ↔ Subsingleton (AddUnits M) := by
  refine ⟨fun h ↦ Subsingleton.addUnits_of_isAddUnit fun a ha ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨b, hab⟩ := ha.exists_neg
  have haF : a ∈ F := (hF (hab.symm ▸ F.zero_mem)).1
  have huF : IsAddUnit (⟨a, haF⟩ : F) := (hF.isAddUnit_coe_iff ⟨a, haF⟩).mp ha
  exact congrArg Subtype.val huF.eq_zero

include hF in
/-- An element of a face `F` of an additive commutative monoid `M` is additively irreducible in `M`
if and only if it is additively irreducible in `F`. -/
@[simp]
theorem addIrreducible_coe_iff (x : F) : AddIrreducible (x : M) ↔ AddIrreducible x := by
  simp only [addIrreducible_iff, hF.isAddUnit_coe_iff]
  refine and_congr_right fun _ ↦ ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · simpa only [hF.isAddUnit_coe_iff] using h (congrArg Subtype.val hab)
  · have haF : a ∈ F := (hF (hab ▸ x.property)).1
    have hbF : b ∈ F := (hF (hab ▸ x.property)).2
    simpa only [← hF.isAddUnit_coe_iff] using h (a := ⟨a, haF⟩) (b := ⟨b, hbF⟩) (Subtype.ext hab)

include hF in
/-- The set of additively irreducible elements of a face `F` is the preimage under subtype coercion
of the set of additively irreducible elements of the ambient monoid `M`. -/
theorem setOf_addIrreducible_eq :
    {x : F | AddIrreducible x} = Subtype.val ⁻¹' {p : M | AddIrreducible p} :=
  Set.ext fun x ↦ (hF.addIrreducible_coe_iff x).symm

include hF in
/-- If a subset `S` generates an additive commutative monoid `M`, then `S ∩ F` generates any face
`F` of `M` as an additive submonoid. -/
theorem closure_inter_eq {S : Set M} (hS : AddSubmonoid.closure S = ⊤) :
    AddSubmonoid.closure (S ∩ F) = F := by
  refine le_antisymm (closure_le.mpr Set.inter_subset_right) fun x hxF ↦ ?_
  have hxtop : x ∈ AddSubmonoid.closure S := hS ▸ mem_top x
  induction hxtop using AddSubmonoid.closure_induction with
  | mem a haS => exact subset_closure ⟨haS, hxF⟩
  | zero => exact zero_mem _
  | add a b _ _ iha ihb =>
    obtain ⟨haF, hbF⟩ := hF hxF
    exact add_mem (iha haF) (ihb hbF)

include hF in
/-- Every face of a finitely generated additive commutative monoid is finitely generated as an
additive submonoid. -/
theorem fg_of_fg [AddMonoid.FG M] : F.FG := by
  classical
  obtain ⟨S, hS⟩ := AddMonoid.exists_of_isAddFG M
  refine AddSubmonoid.isAddFG_iff.mpr ⟨S.filter (· ∈ F), ?_⟩
  have hset : ((S.filter (· ∈ F) : Finset M) : Set M) = (S : Set M) ∩ F := by
    ext x
    simp
  rw [hset]
  exact hF.closure_inter_eq hS

include hF in
/-- Every face `F` of a finitely generated additive commutative monoid `M` is finitely generated
as a standalone additive monoid (`AddMonoid.FG F`). -/
theorem addMonoidFG [AddMonoid.FG M] : AddMonoid.FG F :=
  (AddMonoid.fg_iff_addSubmonoid_fg F).mpr hF.fg_of_fg

include hF in
/-- A face of a pointed finitely generated additive commutative monoid has only finitely many
additively irreducible elements. -/
theorem finite_addIrreducible [Subsingleton (AddUnits M)] [AddMonoid.FG M] :
    {x : F | AddIrreducible x}.Finite := by
  let _ : AddMonoid.FG F := hF.addMonoidFG
  exact _root_.finite_addIrreducible

include hF in
/-- An element `x : F` of a face `F` of a pointed finitely generated additive commutative monoid
`M` belongs to the Hilbert basis of `F` if and only if `(x : M)` belongs to `hilbertBasis M`. -/
theorem mem_hilbertBasis_iff [Subsingleton (AddUnits M)] [AddMonoid.FG M] {x : F} :
    x ∈ @AffineAddMonoid.hilbertBasis F _ _ hF.addMonoidFG ↔
      (x : M) ∈ AffineAddMonoid.hilbertBasis M := by
  let _ : AddMonoid.FG F := hF.addMonoidFG
  rw [AffineAddMonoid.mem_hilbertBasis_iff, AffineAddMonoid.mem_hilbertBasis_iff,
    hF.addIrreducible_coe_iff]

include hF in
/-- The Hilbert basis of a face `F` of a pointed finitely generated additive commutative monoid `M`
is the `Finset.preimage` of `AffineAddMonoid.hilbertBasis M` under `Subtype.val : F → M`. -/
theorem hilbertBasis_eq_preimage [Subsingleton (AddUnits M)] [AddMonoid.FG M] :
    @AffineAddMonoid.hilbertBasis F _ _ hF.addMonoidFG =
      (AffineAddMonoid.hilbertBasis M).preimage Subtype.val Subtype.val_injective.injOn := by
  ext x
  rw [hF.mem_hilbertBasis_iff, Finset.mem_preimage]

include hF in
/-- Mapping the Hilbert basis of a face `F` into the ambient pointed finitely generated monoid `M`
recovers `{p ∈ hilbertBasis M | p ∈ F}`. -/
theorem map_subtype_hilbertBasis [Subsingleton (AddUnits M)] [AddMonoid.FG M]
    [DecidablePred (· ∈ F)] :
    (@AffineAddMonoid.hilbertBasis F _ _ hF.addMonoidFG).map (Embedding.subtype (· ∈ F)) =
      (AffineAddMonoid.hilbertBasis M).filter (· ∈ F) := by
  ext p
  rw [Finset.mem_map, Finset.mem_filter]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(hF.mem_hilbertBasis_iff).mp hx, x.property⟩
  · rintro ⟨hpM, hpF⟩
    exact ⟨⟨p, hpF⟩, (hF.mem_hilbertBasis_iff).mpr hpM, rfl⟩

include hF in
/-- Every face of an affine additive monoid is an affine additive monoid. -/
theorem isAffineAddMonoid [IsAffineAddMonoid M] : IsAffineAddMonoid F := by
  let _ : AddMonoid.FG F := hF.addMonoidFG
  infer_instance

include hF in
/-- Given a face `F` generated as an additive submonoid by a finite set `s`, an element `x : M`
belongs to `F` if and only if `x + y = n • ∑ a ∈ s, a` for some `n : ℕ` and `y : M`. -/
theorem mem_iff_exists_add_eq_nsmul_sum {s : Finset M}
    (hs : AddSubmonoid.closure (s : Set M) = F) (x : M) :
    x ∈ F ↔ ∃ (n : ℕ) (y : M), x + y = n • (∑ a ∈ s, a) := by
  have huF : (∑ a ∈ s, a) ∈ F :=
    hs ▸ _root_.sum_mem fun a ha ↦ subset_closure (Finset.mem_coe.mpr ha)
  constructor
  · intro hxF
    rw [← hs, AddSubmonoid.mem_closure_finset] at hxF
    obtain ⟨c, -, rfl⟩ := hxF
    let n : ℕ := ∑ a ∈ s, c a
    refine ⟨n, ∑ a ∈ s, (n - c a) • a, ?_⟩
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hca : c a ≤ n := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha
    rw [← add_nsmul, Nat.add_sub_of_le hca]
  · rintro ⟨n, y, hxy⟩
    exact (hF (hxy.symm ▸ nsmul_mem huF n)).1

include hF in
/-- Every face `F` generated by a finite set `s` is the face saturation of the additive submonoid
generated by the single interior element `∑ a ∈ s, a`. -/
theorem saturation_closure_singleton_sum {s : Finset M}
    (hs : AddSubmonoid.closure (s : Set M) = F) :
    (AddSubmonoid.closure ({∑ a ∈ s, a} : Set M)).saturation.toAddSubmonoid = F := by
  ext x
  rw [SaturatedAddSubmonoid.mem_toAddSubmonoid, mem_saturation_iff,
    hF.mem_iff_exists_add_eq_nsmul_sum hs]
  constructor
  · rintro ⟨y, hxy⟩
    obtain ⟨n, hn⟩ := mem_closure_singleton.mp hxy
    exact ⟨n, y, hn.symm⟩
  · rintro ⟨n, y, hxy⟩
    exact ⟨y, mem_closure_singleton.mpr ⟨n, hxy.symm⟩⟩

end AddSaturated

end AddCommMonoid

end AddSubmonoid

/-! ### Bundled Face APIs: Units, Irreducibles, Hilbert Basis, Finiteness, and Interior Elements -/

namespace SaturatedAddSubmonoid

section Restriction

variable {M : Type*} [AddCommMonoid M]

/-- An element of a bundled face `F : SaturatedAddSubmonoid M` is an additive unit in `M` if and
only if it is an additive unit in `F`. -/
@[grind =]
theorem isAddUnit_coe_iff {F : SaturatedAddSubmonoid M} {x : F} :
    IsAddUnit (x : M) ↔ IsAddUnit x :=
  F.addSaturated.isAddUnit_coe_iff x

/-- An element of a bundled face `F : SaturatedAddSubmonoid M` is additively irreducible in `M` if
and only if it is additively irreducible in `F`. -/
@[grind =]
theorem addIrreducible_coe_iff {F : SaturatedAddSubmonoid M} {x : F} :
    AddIrreducible (x : M) ↔ AddIrreducible x :=
  F.addSaturated.addIrreducible_coe_iff x

/-- Every bundled face generated as an additive submonoid by a finite set `s` equals the face
saturation of the submonoid generated by `∑ a ∈ s, a`. -/
theorem saturation_closure_singleton_sum {F : SaturatedAddSubmonoid M} {s : Finset M}
    (hs : AddSubmonoid.closure (s : Set M) = F.toAddSubmonoid) :
    (AddSubmonoid.closure ({∑ a ∈ s, a} : Set M)).saturation = F :=
  ext (F.addSaturated.saturation_closure_singleton_sum hs)

end Restriction

section FinitelyGenerated

variable {M : Type*} [AddCommMonoid M] [AddMonoid.FG M]

/-- Every bundled face of a finitely generated additive commutative monoid is finitely generated. -/
instance instAddMonoidFG (F : SaturatedAddSubmonoid M) : AddMonoid.FG F :=
  F.addSaturated.addMonoidFG

/-- The underlying additive submonoid of any bundled face of a finitely generated additive
commutative monoid is finitely generated. -/
instance instAddMonoidFGToAddSubmonoid (F : SaturatedAddSubmonoid M) :
    AddMonoid.FG F.toAddSubmonoid :=
  F.addSaturated.addMonoidFG

/-- A finitely generated additive commutative monoid has only finitely many faces. -/
instance instFinite : Finite (SaturatedAddSubmonoid M) := by
  obtain ⟨S, hS⟩ := AddMonoid.exists_of_isAddFG M
  refine Finite.of_injective (fun F : SaturatedAddSubmonoid M ↦ {x : S | (x : M) ∈ F}) ?_
  intro F₁ F₂ h
  apply toAddSubmonoid_injective
  have hinter : (S : Set M) ∩ F₁.toAddSubmonoid = (S : Set M) ∩ F₂.toAddSubmonoid := by
    ext a
    refine ⟨fun ⟨haS, haF⟩ ↦ ⟨haS, ?_⟩, fun ⟨haS, haF⟩ ↦ ⟨haS, ?_⟩⟩
    · exact (Set.ext_iff.mp h ⟨a, haS⟩).mp haF
    · exact (Set.ext_iff.mp h ⟨a, haS⟩).mpr haF
  rw [← F₁.addSaturated.closure_inter_eq hS, ← F₂.addSaturated.closure_inter_eq hS, hinter]

/-- Every face of a finitely generated additive commutative monoid is the face saturation of the
submonoid generated by a single interior element. -/
theorem exists_saturation_closure_singleton (F : SaturatedAddSubmonoid M) :
    ∃ u ∈ F, (AddSubmonoid.closure ({u} : Set M)).saturation = F := by
  obtain ⟨s, hs⟩ := AddSubmonoid.isAddFG_iff.mp F.addSaturated.fg_of_fg
  refine ⟨∑ a ∈ s, a, ?_, saturation_closure_singleton_sum hs⟩
  rw [← mem_toAddSubmonoid, ← hs]
  exact sum_mem fun a ha ↦ AddSubmonoid.subset_closure (Finset.mem_coe.mpr ha)

end FinitelyGenerated

section HilbertBasis

variable {M : Type*} [AddCommMonoid M] [Subsingleton (AddUnits M)] [AddMonoid.FG M]

/-- For a bundled face `F` of a pointed finitely generated additive commutative monoid `M`, an
element `x : F` belongs to `hilbertBasis F` if and only if `(x : M) ∈ hilbertBasis M`. -/
@[grind =]
theorem mem_hilbertBasis_iff {F : SaturatedAddSubmonoid M} {x : F} :
    x ∈ AffineAddMonoid.hilbertBasis F ↔ (x : M) ∈ AffineAddMonoid.hilbertBasis M :=
  F.addSaturated.mem_hilbertBasis_iff

/-- For a bundled face `F` of a pointed finitely generated additive commutative monoid `M`,
`hilbertBasis F` is the `Finset.preimage` of `hilbertBasis M` under `Subtype.val : F → M`. -/
theorem hilbertBasis_eq_preimage (F : SaturatedAddSubmonoid M) :
    AffineAddMonoid.hilbertBasis F =
      (AffineAddMonoid.hilbertBasis M).preimage Subtype.val Subtype.val_injective.injOn :=
  F.addSaturated.hilbertBasis_eq_preimage

/-- Mapping `hilbertBasis F` into the ambient pointed finitely generated monoid `M` yields
`(hilbertBasis M).filter (· ∈ F)`. -/
theorem map_subtype_hilbertBasis (F : SaturatedAddSubmonoid M) [DecidablePred (· ∈ F)] :
    (AffineAddMonoid.hilbertBasis F).map (Embedding.subtype (· ∈ F)) =
      (AffineAddMonoid.hilbertBasis M).filter (· ∈ F) :=
  F.addSaturated.map_subtype_hilbertBasis

/-- On a pointed finitely generated cancellative additive commutative monoid `M`, every face `F` is
generated as an additive submonoid of `M` by `{p ∈ hilbertBasis M | p ∈ F}`. -/
theorem closure_hilbertBasis_eq [IsCancelAdd M] (F : SaturatedAddSubmonoid M) :
    AddSubmonoid.closure {p : M | p ∈ AffineAddMonoid.hilbertBasis M ∧ p ∈ F} =
      F.toAddSubmonoid := by
  have hset : {p : M | p ∈ AffineAddMonoid.hilbertBasis M ∧ p ∈ F} =
      (AffineAddMonoid.hilbertBasis M : Set M) ∩ F.toAddSubmonoid := by
    ext p
    simp
  rw [hset]
  exact F.addSaturated.closure_inter_eq (AffineAddMonoid.closure_hilbertBasis M)

end HilbertBasis

/-- Every bundled face of an affine additive monoid is an affine additive monoid. -/
theorem isAffineAddMonoid {M : Type*} [AddCommMonoid M] [IsAffineAddMonoid M]
    (F : SaturatedAddSubmonoid M) : IsAffineAddMonoid F :=
  inferInstance

end SaturatedAddSubmonoid

/-! ### Exposed Kernel Faces -/

namespace AddMonoidHom

variable {M : Type*} [AddCommMonoid M]

/-- For an additive homomorphism `φ : M →+ ℤ` taking nonnegative values on `M`, the additive kernel
`AddMonoidHom.mker φ = {x : M | φ x = 0}` is a face (`AddSaturated`) of `M`. -/
theorem addSaturated_mker_of_nonneg {φ : M →+ ℤ} (hφ : ∀ x : M, 0 ≤ φ x) :
    (AddMonoidHom.mker φ).AddSaturated := by
  intro x y hxy
  rw [mem_mker, map_add] at hxy
  have hx := hφ x
  have hy := hφ y
  exact ⟨mem_mker.mpr (by omega), mem_mker.mpr (by omega)⟩

/-- The exposed kernel face `{x : M | φ x = 0}` cut out by an additive homomorphism `φ : M →+ ℤ`
that takes nonnegative values on `M`. -/
def kerFace (φ : M →+ ℤ) (hφ : ∀ x : M, 0 ≤ φ x) : SaturatedAddSubmonoid M where
  toAddSubmonoid := AddMonoidHom.mker φ
  addSaturated := φ.addSaturated_mker_of_nonneg hφ

/-- Definitional unfolding of `AddMonoidHom.kerFace`. -/
theorem kerFace_def (φ : M →+ ℤ) (hφ : ∀ x : M, 0 ≤ φ x) :
    φ.kerFace hφ = ⟨AddMonoidHom.mker φ, φ.addSaturated_mker_of_nonneg hφ⟩ :=
  rfl

/-- Membership in `φ.kerFace hφ` holds if and only if `φ x = 0`. -/
@[simp, grind =]
theorem mem_kerFace_iff {φ : M →+ ℤ} {hφ : ∀ x : M, 0 ≤ φ x} {x : M} :
    x ∈ φ.kerFace hφ ↔ φ x = 0 := by
  rw [← SaturatedAddSubmonoid.mem_toAddSubmonoid]
  exact mem_mker

/-- The underlying additive submonoid of `φ.kerFace hφ` is `AddMonoidHom.mker φ`. -/
@[simp]
theorem toAddSubmonoid_kerFace (φ : M →+ ℤ) (hφ : ∀ x : M, 0 ≤ φ x) :
    (φ.kerFace hφ).toAddSubmonoid = AddMonoidHom.mker φ :=
  rfl

/-- Carrier set of the exposed kernel face `φ.kerFace hφ`. -/
@[simp]
theorem coe_kerFace (φ : M →+ ℤ) (hφ : ∀ x : M, 0 ≤ φ x) :
    (φ.kerFace hφ : Set M) = {x : M | φ x = 0} :=
  rfl

end AddMonoidHom

/-! ### Grothendieck Subgroup Separation and Strict Dimension Drop -/

namespace AddSubmonoid

section AddCancelCommMonoid

variable {M : Type*} [AddCancelCommMonoid M]

/-- For a face `F` of a cancellative additive commutative monoid `M`, the canonical image of
`x : M` in `GrothendieckAddGroup M` belongs to the additive subgroup generated by the image of `F`
if and only if `x ∈ F`. -/
theorem AddSaturated.of_mem_closure_image_iff {F : AddSubmonoid M} (hF : F.AddSaturated) (x : M) :
    GrothendieckAddGroup.of x ∈
      AddSubgroup.closure (GrothendieckAddGroup.of '' (F : Set M)) ↔ x ∈ F := by
  let ι := GrothendieckAddGroup.of (M := M)
  constructor
  · intro hx
    let H : AddSubgroup (GrothendieckAddGroup M) :=
      { carrier := {z | ∃ a ∈ F, ∃ b ∈ F, z = ι a - ι b}
        zero_mem' := ⟨0, F.zero_mem, 0, F.zero_mem, (sub_self _).symm⟩
        add_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          refine ⟨a₁ + a₂, F.add_mem ha₁ ha₂, b₁ + b₂, F.add_mem hb₁ hb₂, ?_⟩
          simp only [map_add]
          abel
        neg_mem' := by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          exact ⟨b, hb, a, ha, neg_sub (ι a) (ι b)⟩ }
    have hle : AddSubgroup.closure (ι '' (F : Set M)) ≤ H := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, ha, 0, F.zero_mem, by simp⟩
    obtain ⟨a, haF, b, hbF, hxeq⟩ := hle hx
    have hinj : ι (x + b) = ι a := by
      rw [map_add, hxeq, sub_add_cancel]
    have hxba : x + b = a := GrothendieckAddGroup.of_injective hinj
    exact (hF (hxba.symm ▸ haF)).1
  · intro hxF
    exact AddSubgroup.subset_closure ⟨x, hxF, rfl⟩

private noncomputable def grothendieckInclusionLinearMap {F G : AddSubmonoid M} (hle : F ≤ G) :
    GrothendieckAddGroup F →ₗ[ℤ] GrothendieckAddGroup G :=
  (GrothendieckAddGroup.lift
    (GrothendieckAddGroup.of.comp (AddSubmonoid.inclusion hle))).toIntLinearMap

private lemma grothendieckInclusionLinearMap_of {F G : AddSubmonoid M} (hle : F ≤ G) (a : F) :
    grothendieckInclusionLinearMap hle (GrothendieckAddGroup.of a) =
      GrothendieckAddGroup.of (AddSubmonoid.inclusion hle a) :=
  DFunLike.congr_fun (GrothendieckAddGroup.lift.left_inv _) a

private lemma grothendieckInclusionLinearMap_injective {F G : AddSubmonoid M} (hle : F ≤ G) :
    Injective (grothendieckInclusionLinearMap hle) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_of_sub_of z
  rw [map_sub, grothendieckInclusionLinearMap_of, grothendieckInclusionLinearMap_of,
    sub_eq_zero] at hz
  rw [AddSubmonoid.inclusion_injective hle (GrothendieckAddGroup.of_injective hz), sub_self]

private noncomputable def grothendieckAmbientLinearMap (S : AddSubmonoid M) :
    GrothendieckAddGroup S →ₗ[ℤ] GrothendieckAddGroup M :=
  (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp S.subtype)).toIntLinearMap

private lemma grothendieckAmbientLinearMap_injective (S : AddSubmonoid M) :
    Injective (grothendieckAmbientLinearMap S) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_of_sub_of z
  have ha : grothendieckAmbientLinearMap S (GrothendieckAddGroup.of a) =
      GrothendieckAddGroup.of (a : M) :=
    DFunLike.congr_fun (GrothendieckAddGroup.lift.left_inv _) a
  have hb : grothendieckAmbientLinearMap S (GrothendieckAddGroup.of b) =
      GrothendieckAddGroup.of (b : M) :=
    DFunLike.congr_fun (GrothendieckAddGroup.lift.left_inv _) b
  rw [map_sub, ha, hb, sub_eq_zero] at hz
  rw [S.subtype_injective (GrothendieckAddGroup.of_injective hz), sub_self]

end AddCancelCommMonoid

section FGSubmonoidGrothendieck

variable {M : Type*} [AddCancelCommMonoid M] [AddMonoid.FG M]

private lemma moduleFinite_grothendieck (S : AddSubmonoid M) :
    Module.Finite ℤ (GrothendieckAddGroup S) :=
  Module.Finite.equiv
    (LinearEquiv.ofInjective (grothendieckAmbientLinearMap S)
      (grothendieckAmbientLinearMap_injective S)).symm

end FGSubmonoidGrothendieck

section AffineDim

variable {M : Type*} [AddCancelCommMonoid M] [AddMonoid.FG M] [HasUniqueDiv M]

private lemma moduleFree_grothendieck (S : AddSubmonoid M) :
    Module.Free ℤ (GrothendieckAddGroup S) :=
  Module.Free.of_equiv
    (LinearEquiv.ofInjective (grothendieckAmbientLinearMap S)
      (grothendieckAmbientLinearMap_injective S)).symm

/-- Inclusion `F ≤ G` of additive submonoids of an affine additive monoid induces a weak inequality
`dim F ≤ dim G` on their Grothendieck dimensions. -/
theorem dim_le_of_le {F G : AddSubmonoid M} (hle : F ≤ G) :
    AffineAddMonoid.dim F ≤ AffineAddMonoid.dim G := by
  let _ := moduleFinite_grothendieck F
  let _ := moduleFree_grothendieck F
  let _ := moduleFinite_grothendieck G
  let _ := moduleFree_grothendieck G
  exact finrank_le_iff_exists_linearMap.mpr
    ⟨grothendieckInclusionLinearMap hle, grothendieckInclusionLinearMap_injective hle⟩

namespace AddSaturated

/-- Along any strict inclusion `F < G` inside an affine additive monoid where `F` is a face, the
Grothendieck dimension drops strictly: `dim F < dim G`. -/
theorem dim_lt_of_lt {F G : AddSubmonoid M} (hF : F.AddSaturated) (hlt : F < G) :
    AffineAddMonoid.dim F < AffineAddMonoid.dim G := by
  refine lt_of_le_of_ne (dim_le_of_le hlt.le) fun hdim ↦ hlt.not_ge ?_
  let _ := moduleFinite_grothendieck F
  let _ := moduleFree_grothendieck F
  let _ := moduleFinite_grothendieck G
  let _ := moduleFree_grothendieck G
  let ψ := grothendieckInclusionLinearMap hlt.le
  have hψ_inj : Injective ψ := grothendieckInclusionLinearMap_injective hlt.le
  let N : Submodule ℤ (GrothendieckAddGroup G) := LinearMap.range ψ
  have hN_rank : Module.finrank ℤ N = Module.finrank ℤ (GrothendieckAddGroup G) := by
    rw [LinearMap.finrank_range_of_inj hψ_inj]
    exact hdim
  let bG := Module.finBasis ℤ (GrothendieckAddGroup G)
  let bTop := Submodule.smithNormalFormTopBasis bG hN_rank
  let bBot := Submodule.smithNormalFormBotBasis bG hN_rank
  let coeffs := Submodule.smithNormalFormCoeffs bG hN_rank
  let K : ℤ := ∏ i, coeffs i
  have hK_ne : K ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Submodule.smithNormalFormCoeffs_ne_zero bG hN_rank i
  have hK_mem : ∀ z : GrothendieckAddGroup G, K • z ∈ N := by
    intro z
    rw [← bTop.sum_repr z, Finset.smul_sum]
    refine N.sum_mem fun i _ ↦ ?_
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem coeffs (Finset.mem_univ i)
    have hK_eq : K = q * coeffs i := by
      dsimp only [K]
      rw [hq, mul_comm]
    have hbi : coeffs i • bTop i ∈ N := by
      rw [← Submodule.smithNormalFormBotBasis_def bG hN_rank i]
      exact (bBot i).property
    rw [smul_comm, hK_eq, mul_smul]
    exact N.smul_mem (bTop.repr z i) (N.smul_mem q hbi)
  let k : ℕ := K.natAbs
  have hk_pos : 0 < k := Int.natAbs_pos.mpr hK_ne
  have hk_mem : ∀ z : GrothendieckAddGroup G, k • z ∈ N := by
    intro z
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq K with hK | hK
    · exact hK ▸ hK_mem z
    · have hneg : (k : ℤ) = -K := by omega
      rw [hneg, neg_smul]
      exact N.neg_mem (hK_mem z)
  intro g hgG
  obtain ⟨u, hu⟩ := hk_mem (GrothendieckAddGroup.of ⟨g, hgG⟩)
  obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_of_sub_of u
  rw [map_sub, grothendieckInclusionLinearMap_of, grothendieckInclusionLinearMap_of,
    ← map_nsmul] at hu
  have h_eqG : k • (⟨g, hgG⟩ : G) + AddSubmonoid.inclusion hlt.le b =
      AddSubmonoid.inclusion hlt.le a := by
    apply GrothendieckAddGroup.of_injective
    rw [map_add, ← hu, sub_add_cancel]
  have h_eqM : k • g + (b : M) = (a : M) := congrArg Subtype.val h_eqG
  have hkgF : k • g ∈ F := (hF (h_eqM.symm ▸ a.property)).1
  have hk_split : g + (k - 1) • g = k • g := by
    rw [← succ_nsmul', Nat.sub_add_cancel hk_pos]
  exact (hF (hk_split.symm ▸ hkgF)).1

/-- Every proper face `F ≠ ⊤` of an affine additive monoid `M` has strictly smaller dimension than
`M`. -/
theorem dim_lt_dim_of_ne_top {F : AddSubmonoid M} (hF : F.AddSaturated) (hne : F ≠ ⊤) :
    AffineAddMonoid.dim F < AffineAddMonoid.dim M := by
  rw [← AffineAddMonoid.dim_congr (AddSubmonoid.topEquiv (M := M))]
  exact hF.dim_lt_of_lt (lt_top_iff_ne_top.mpr hne)

end AddSaturated

end AffineDim

end AddSubmonoid

namespace SaturatedAddSubmonoid

section GrothendieckSeparation

variable {M : Type*} [AddCancelCommMonoid M]

/-- For a bundled face `F : SaturatedAddSubmonoid M` of a cancellative additive commutative monoid
`M`, `GrothendieckAddGroup.of x` lies in the subgroup generated by the image of `F` if and only if
`x ∈ F`. -/
theorem of_mem_closure_image_iff (F : SaturatedAddSubmonoid M) (x : M) :
    GrothendieckAddGroup.of x ∈
      AddSubgroup.closure (GrothendieckAddGroup.of '' (F : Set M)) ↔ x ∈ F :=
  F.addSaturated.of_mem_closure_image_iff x

end GrothendieckSeparation

section AffineDim

variable {M : Type*} [AddCancelCommMonoid M] [AddMonoid.FG M] [HasUniqueDiv M]

/-- Inclusion `F ≤ G` of bundled faces of an affine additive monoid induces `dim F ≤ dim G`. -/
theorem dim_le_of_le {F G : SaturatedAddSubmonoid M} (hle : F ≤ G) :
    AffineAddMonoid.dim F ≤ AffineAddMonoid.dim G :=
  AddSubmonoid.dim_le_of_le hle

/-- Strict inclusion `F < G` of bundled faces of an affine additive monoid induces a strict
dimension drop `dim F < dim G`. -/
theorem dim_lt_of_lt {F G : SaturatedAddSubmonoid M} (hlt : F < G) :
    AffineAddMonoid.dim F < AffineAddMonoid.dim G :=
  F.addSaturated.dim_lt_of_lt hlt

/-- Every proper bundled face `F ≠ ⊤` of an affine additive monoid `M` satisfies
`dim F < dim M`. -/
theorem dim_lt_dim_of_ne_top {F : SaturatedAddSubmonoid M} (hne : F ≠ ⊤) :
    AffineAddMonoid.dim F < AffineAddMonoid.dim M :=
  F.addSaturated.dim_lt_dim_of_ne_top fun htop ↦ hne (ext htop)

end AffineDim

/-! ### Concrete Witnesses on `ℕ × ℕ`, `ℕ`, and `ℤ` -/

/-- The zero face `{(0, 0)}` of `ℕ × ℕ`, realized as the exposed kernel face of
`(x, y) ↦ x + y`. -/
def natProdBotFace : SaturatedAddSubmonoid (ℕ × ℕ) :=
  AddMonoidHom.kerFace
    { toFun := fun p ↦ (p.1 : ℤ) + (p.2 : ℤ)
      map_zero' := rfl
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add]; abel }
    (fun p ↦ add_nonneg (Nat.cast_nonneg p.1) (Nat.cast_nonneg p.2))

/-- Definitional unfolding of `SaturatedAddSubmonoid.natProdBotFace`. -/
theorem natProdBotFace_def :
    natProdBotFace =
      AddMonoidHom.kerFace
        { toFun := fun p ↦ (p.1 : ℤ) + (p.2 : ℤ)
          map_zero' := rfl
          map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add]; abel }
        (fun p ↦ add_nonneg (Nat.cast_nonneg p.1) (Nat.cast_nonneg p.2)) :=
  rfl

/-- Membership in `natProdBotFace` holds if and only if `p = (0, 0)`. -/
@[simp, grind =]
theorem mem_natProdBotFace_iff {p : ℕ × ℕ} : p ∈ natProdBotFace ↔ p = (0, 0) := by
  simp only [natProdBotFace_def, AddMonoidHom.mem_kerFace_iff, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Prod.ext_iff]
  omega

/-- The exposed face `natProdBotFace` equals `(⊥ : SaturatedAddSubmonoid (ℕ × ℕ))`. -/
theorem natProdBotFace_eq_bot : natProdBotFace = ⊥ := by
  ext p
  rw [mem_toAddSubmonoid, mem_toAddSubmonoid, mem_natProdBotFace_iff, mem_bot_iff,
    isAddUnit_iff_eq_zero]
  rfl

/-- The first-coordinate ray face `ℕ × {0}` of `ℕ × ℕ`, realized as the exposed kernel face of
`(x, y) ↦ y`. -/
def natProdFstFace : SaturatedAddSubmonoid (ℕ × ℕ) :=
  AddMonoidHom.kerFace
    { toFun := fun p ↦ (p.2 : ℤ)
      map_zero' := rfl
      map_add' := fun p q ↦ by simp }
    (fun p ↦ Nat.cast_nonneg p.2)

/-- Definitional unfolding of `SaturatedAddSubmonoid.natProdFstFace`. -/
theorem natProdFstFace_def :
    natProdFstFace =
      AddMonoidHom.kerFace
        { toFun := fun p ↦ (p.2 : ℤ)
          map_zero' := rfl
          map_add' := fun p q ↦ by simp }
        (fun p ↦ Nat.cast_nonneg p.2) :=
  rfl

/-- Membership in `natProdFstFace` holds if and only if the second coordinate vanishes. -/
@[simp, grind =]
theorem mem_natProdFstFace_iff {p : ℕ × ℕ} : p ∈ natProdFstFace ↔ p.2 = 0 := by
  simp [natProdFstFace_def]

/-- The second-coordinate ray face `{0} × ℕ` of `ℕ × ℕ`, realized as the exposed kernel face of
`(x, y) ↦ x`. -/
def natProdSndFace : SaturatedAddSubmonoid (ℕ × ℕ) :=
  AddMonoidHom.kerFace
    { toFun := fun p ↦ (p.1 : ℤ)
      map_zero' := rfl
      map_add' := fun p q ↦ by simp }
    (fun p ↦ Nat.cast_nonneg p.1)

/-- Definitional unfolding of `SaturatedAddSubmonoid.natProdSndFace`. -/
theorem natProdSndFace_def :
    natProdSndFace =
      AddMonoidHom.kerFace
        { toFun := fun p ↦ (p.1 : ℤ)
          map_zero' := rfl
          map_add' := fun p q ↦ by simp }
        (fun p ↦ Nat.cast_nonneg p.1) :=
  rfl

/-- Membership in `natProdSndFace` holds if and only if the first coordinate vanishes. -/
@[simp, grind =]
theorem mem_natProdSndFace_iff {p : ℕ × ℕ} : p ∈ natProdSndFace ↔ p.1 = 0 := by
  simp [natProdSndFace_def]

/-- The top face `ℕ × ℕ` of `ℕ × ℕ`, realized as the exposed kernel face of `0`. -/
def natProdTopFace : SaturatedAddSubmonoid (ℕ × ℕ) :=
  AddMonoidHom.kerFace 0 (fun _ ↦ le_rfl)

/-- Definitional unfolding of `SaturatedAddSubmonoid.natProdTopFace`. -/
theorem natProdTopFace_def :
    natProdTopFace = AddMonoidHom.kerFace (0 : (ℕ × ℕ) →+ ℤ) (fun _ ↦ le_rfl) :=
  rfl

/-- Every element of `ℕ × ℕ` belongs to `natProdTopFace`. -/
theorem mem_natProdTopFace (p : ℕ × ℕ) : p ∈ natProdTopFace := by
  simp [natProdTopFace_def]

/-- The exposed face `natProdTopFace` equals `(⊤ : SaturatedAddSubmonoid (ℕ × ℕ))`. -/
@[simp]
theorem natProdTopFace_eq_top : natProdTopFace = ⊤ := by
  ext p
  exact ⟨fun _ ↦ trivial, fun _ ↦ mem_natProdTopFace p⟩

/-- The four canonical faces `{(0, 0)}`, `ℕ × {0}`, `{0} × ℕ`, `ℕ × ℕ` of `ℕ × ℕ` are pairwise
distinct. -/
theorem nodup_natProdFaces :
    [natProdBotFace, natProdFstFace, natProdSndFace, natProdTopFace].Nodup := by
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, ?_, List.nodup_singleton _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have := SetLike.ext_iff.mp h (1, 0); simp at this
    · have := SetLike.ext_iff.mp h (0, 1); simp at this
    · have := SetLike.ext_iff.mp h (1, 1); simp at this
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := SetLike.ext_iff.mp h (1, 0); simp at this
    · have := SetLike.ext_iff.mp h (0, 1); simp at this
  · simp only [List.mem_singleton]
    intro h
    have := SetLike.ext_iff.mp h (1, 0)
    simp at this

/-- The zero face `natProdBotFace` of `ℕ × ℕ` has Grothendieck dimension `0`. -/
theorem dim_natProdBotFace : AffineAddMonoid.dim natProdBotFace = 0 := by
  rw [AffineAddMonoid.dim_eq_zero_iff_subsingleton]
  exact ⟨fun x y ↦ Subtype.ext <|
    (mem_natProdBotFace_iff.mp x.property).trans (mem_natProdBotFace_iff.mp y.property).symm⟩

/-- The top face `natProdTopFace` of `ℕ × ℕ` has Grothendieck dimension `2`. -/
theorem dim_natProdTopFace : AffineAddMonoid.dim natProdTopFace = 2 := by
  change AffineAddMonoid.dim natProdTopFace.toAddSubmonoid = 2
  have htop : natProdTopFace.toAddSubmonoid = ⊤ := congrArg toAddSubmonoid natProdTopFace_eq_top
  rw [htop, AffineAddMonoid.dim_congr AddSubmonoid.topEquiv, AffineAddMonoid.dim_prod,
    AffineAddMonoid.dim_nat]

/-- The first-coordinate ray face `ℕ × {0}` of `ℕ × ℕ` has Grothendieck dimension `1`. -/
theorem dim_natProdFstFace : AffineAddMonoid.dim natProdFstFace = 1 := by
  have h01 : AffineAddMonoid.dim natProdBotFace < AffineAddMonoid.dim natProdFstFace := by
    refine dim_lt_of_lt (lt_of_le_of_ne ?_ fun h ↦ ?_)
    · intro p hp
      rw [mem_natProdBotFace_iff] at hp
      simp [hp]
    · have := SetLike.ext_iff.mp h (1, 0)
      simp at this
  have h12 : AffineAddMonoid.dim natProdFstFace < AffineAddMonoid.dim natProdTopFace := by
    refine dim_lt_of_lt (lt_of_le_of_ne (fun p _ ↦ mem_natProdTopFace p) fun h ↦ ?_)
    have := SetLike.ext_iff.mp h (0, 1)
    simp at this
  rw [dim_natProdBotFace] at h01
  rw [dim_natProdTopFace] at h12
  omega

/-- The second-coordinate ray face `{0} × ℕ` of `ℕ × ℕ` has Grothendieck dimension `1`. -/
theorem dim_natProdSndFace : AffineAddMonoid.dim natProdSndFace = 1 := by
  have h01 : AffineAddMonoid.dim natProdBotFace < AffineAddMonoid.dim natProdSndFace := by
    refine dim_lt_of_lt (lt_of_le_of_ne ?_ fun h ↦ ?_)
    · intro p hp
      rw [mem_natProdBotFace_iff] at hp
      simp [hp]
    · have := SetLike.ext_iff.mp h (0, 1)
      simp at this
  have h12 : AffineAddMonoid.dim natProdSndFace < AffineAddMonoid.dim natProdTopFace := by
    refine dim_lt_of_lt (lt_of_le_of_ne (fun p _ ↦ mem_natProdTopFace p) fun h ↦ ?_)
    have := SetLike.ext_iff.mp h (1, 0)
    simp at this
  rw [dim_natProdBotFace] at h01
  rw [dim_natProdTopFace] at h12
  omega

end SaturatedAddSubmonoid

namespace AddSubmonoid

/-- The additive submonoid `2ℕ = closure {2}` of `ℕ` is finitely generated. -/
theorem fg_closure_two_nat : (AddSubmonoid.closure ({2} : Set ℕ)).FG :=
  AddSubmonoid.isAddFG_iff.mpr ⟨{2}, by simp⟩

/-- The finitely generated submonoid `2ℕ` of `ℕ` is not a face of `ℕ` since `1 + 1 = 2 ∈ 2ℕ`
whereas `1 ∉ 2ℕ`. -/
theorem not_addSaturated_closure_two_nat :
    ¬ (AddSubmonoid.closure ({2} : Set ℕ)).AddSaturated := by
  intro hsat
  have h2 : (1 : ℕ) + 1 ∈ AddSubmonoid.closure ({2} : Set ℕ) := subset_closure rfl
  have h1 : (1 : ℕ) ∈ AddSubmonoid.closure ({2} : Set ℕ) := (hsat h2).1
  obtain ⟨n, hn⟩ := mem_closure_singleton.mp h1
  rw [smul_eq_mul] at hn
  omega

/-- The proper non-face submonoid `2ℕ < ℕ` has Grothendieck dimension `1 = dim ℕ`, witnessing
sharpness of the face hypothesis in `AddSubmonoid.AddSaturated.dim_lt_of_lt`. -/
theorem dim_closure_two_nat :
    AffineAddMonoid.dim (AddSubmonoid.closure ({2} : Set ℕ)) = 1 := by
  let e : ℕ ≃+ AddSubmonoid.closure ({2} : Set ℕ) :=
    { toFun := fun n ↦ ⟨2 * n, by
        rw [mem_closure_singleton]
        exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩⟩
      invFun := fun x ↦ x.val / 2
      left_inv := fun n ↦ Nat.mul_div_right n (by decide)
      right_inv := fun x ↦ Subtype.ext <| by
        obtain ⟨n, hn⟩ := mem_closure_singleton.mp x.property
        dsimp only
        rw [← hn, smul_eq_mul]
        omega
      map_add' := fun a b ↦ Subtype.ext (Nat.mul_add 2 a b) }
  rw [← AffineAddMonoid.dim_congr e, AffineAddMonoid.dim_nat]

/-- The zero submonoid `⊥` of `ℤ` is not a face of `ℤ` because `1 + (-1) = 0 ∈ ⊥` while `1 ≠ 0`. -/
theorem not_addSaturated_bot_int : ¬ (⊥ : AddSubmonoid ℤ).AddSaturated := by
  rw [addSaturated_bot_iff_subsingleton_addUnits, AddCommMonoid.subsingleton_addUnits_iff]
  push Not
  exact ⟨1, -1, by simp, one_ne_zero⟩

end AddSubmonoid
