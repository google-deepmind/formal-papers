module

public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Operations
public import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Isotropic

import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Index

/-!
# Nikulin's Partial Discriminant Gluing: Construction and Invariants

For nondegenerate integral lattices `L₁` and `L₂` and an additive equivalence `γ : H₁ ≃+ H₂`
between discriminant subgroups `H₁ ≤ A_{L₁}` and `H₂ ≤ A_{L₂}`, the glue graph subgroup
`partialGlueSubgroup L₁ L₂ γ ≤ A_{L₁ ⊥ L₂}` has order `|H₁|` and is isotropic if and only if `γ`
reverses the discriminant pairing (`IsBilinearAntiIsometry`) or quadratic form
(`IsQuadraticAntiIsometry`).

This file defines bilinear and quadratic anti-isometries, the glue graph subgroup `Γ_γ`, the
partially glued integral lattice `partialGlue L₁ L₂ γ hγ`, its canonical primitive factor
embeddings `partialGlueLeft` and `partialGlueRight`, and establishes its core invariants:
nondegeneracy, evenness, membership rules, index `[L₁ ⊥_γ L₂ : L₁ ⊥ L₂] = |H₁|`, discriminant
scaling `disc(L₁ ⊥_γ L₂) · |H₁|² = disc(L₁) · disc(L₂)`, and additive signature.

## Main declarations

* `IsBilinearAntiIsometry`, `isBilinearAntiIsometry_iff`, `IsBilinearAntiIsometry.symm`,
  `IsQuadraticAntiIsometry`, `isQuadraticAntiIsometry_iff`, `IsQuadraticAntiIsometry.symm`,
  `IsQuadraticAntiIsometry.isBilinearAntiIsometry`:
  anti-isometry predicates, inversion, and polarization.
* `partialGlueSubgroup`, `partialGlueSubgroup_def`, `mem_partialGlueSubgroup_iff`,
  `partialGlueSubgroupEquiv`, `coe_partialGlueSubgroupEquiv_apply`,
  `coe_partialGlueSubgroupEquiv_symm_apply`, `natCard_partialGlueSubgroup`,
  `partialGlueSubgroup_eq_partialGlueSubgroup_iff`,
  `isIsotropic_partialGlueSubgroup_iff`, `isQuadraticIsotropic_partialGlueSubgroup_iff`:
  glue graph subgroup, cardinality, uniqueness, and isotropy criteria.
* `partialGlue`, `partialGlue_def`, `partialGlue_carrier`, `partialGlue_form`,
  `instIsNondegeneratePartialGlue`, `orthogonalSum_carrier_le_partialGlue`, `isEven_partialGlue`,
  `mem_partialGlue_iff_of_dualCarrier`, `mem_partialGlue_carrier_iff`,
  `mem_partialGlue_left_iff`, `mem_partialGlue_right_iff`,
  `partialGlueLeft`, `partialGlueRight`, `coe_partialGlueLeft_apply`,
  `coe_partialGlueRight_apply`, `integralForm_partialGlueLeft`, `integralForm_partialGlueRight`,
  `integralForm_partialGlueLeft_partialGlueRight`,
  `integralForm_partialGlueRight_partialGlueLeft`, `partialGlueLeft_injective`,
  `partialGlueRight_injective`, `range_partialGlueLeft`, `range_partialGlueRight`,
  `isTorsionFree_quotient_range_partialGlueLeft`, `isTorsionFree_quotient_range_partialGlueRight`,
  `relIndex_partialGlue`, `discriminant_partialGlue_mul_natCard_sq`, `signature_partialGlue`:
  partially glued lattice, primitive coordinate embeddings, and numerical invariants.
-/

public section

namespace TauCeti.IntegralLattice

universe u v

/-! ## Nikulin's partial discriminant gluing -/

section PartialGluing

variable {V₁ : Type u} {V₂ : Type v}
variable [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]

/-- A subgroup isomorphism `γ : H₁ ≃+ H₂` between additive subgroups of `A_{L₁}` and `A_{L₂}` is
a *bilinear anti-isometry* when `b_{L₂}(γ x, γ y) = -b_{L₁}(x, y)` for all `x, y ∈ H₁`. -/
def IsBilinearAntiIsometry (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) : Prop :=
  ∀ x y : H₁, L₂.discriminantPairing (γ x) (γ y) = -L₁.discriminantPairing x y

/-- Definitional expansion of `TauCeti.IntegralLattice.IsBilinearAntiIsometry`. -/
@[simp, grind =]
theorem isBilinearAntiIsometry_iff (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) :
    IsBilinearAntiIsometry L₁ L₂ γ ↔
      ∀ x y : H₁, L₂.discriminantPairing (γ x) (γ y) = -L₁.discriminantPairing x y := Iff.rfl

/-- Inverting a bilinear anti-isometry yields a bilinear anti-isometry. -/
theorem IsBilinearAntiIsometry.symm {L₁ : IntegralLattice V₁} {L₂ : IntegralLattice V₂}
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    {γ : H₁ ≃+ H₂} (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    IsBilinearAntiIsometry L₂ L₁ γ.symm := fun x y ↦ by
  have h := hγ (γ.symm x) (γ.symm y)
  rw [γ.apply_symm_apply, γ.apply_symm_apply] at h; exact neg_eq_iff_eq_neg.mp h.symm

/-- For even lattices `L₁` and `L₂`, a subgroup isomorphism `γ : H₁ ≃+ H₂` is a *quadratic
anti-isometry* when `q_{L₂}(γ x) = -q_{L₁}(x)` for all `x ∈ H₁`. -/
def IsQuadraticAntiIsometry (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    (hL₁ : L₁.IsEven) (hL₂ : L₂.IsEven)
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) : Prop :=
  ∀ x : H₁, L₂.discriminantQuadraticMap hL₂ (γ x) = -L₁.discriminantQuadraticMap hL₁ x

/-- Definitional expansion of `TauCeti.IntegralLattice.IsQuadraticAntiIsometry`. -/
@[simp, grind =]
theorem isQuadraticAntiIsometry_iff (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    (hL₁ : L₁.IsEven) (hL₂ : L₂.IsEven)
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) :
    IsQuadraticAntiIsometry L₁ L₂ hL₁ hL₂ γ ↔
      ∀ x : H₁, L₂.discriminantQuadraticMap hL₂ (γ x) = -L₁.discriminantQuadraticMap hL₁ x :=
  Iff.rfl

/-- Inverting a quadratic anti-isometry yields a quadratic anti-isometry. -/
theorem IsQuadraticAntiIsometry.symm {L₁ : IntegralLattice V₁} {L₂ : IntegralLattice V₂}
    {hL₁ : L₁.IsEven} {hL₂ : L₂.IsEven}
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    {γ : H₁ ≃+ H₂} (hγ : IsQuadraticAntiIsometry L₁ L₂ hL₁ hL₂ γ) :
    IsQuadraticAntiIsometry L₂ L₁ hL₂ hL₁ γ.symm := fun x ↦ by
  have h := hγ (γ.symm x)
  rw [γ.apply_symm_apply] at h; exact neg_eq_iff_eq_neg.mp h.symm

/-- Every quadratic anti-isometry between subgroups of even discriminant modules is automatically a
bilinear anti-isometry by polarization. -/
theorem IsQuadraticAntiIsometry.isBilinearAntiIsometry
    {L₁ : IntegralLattice V₁} {L₂ : IntegralLattice V₂} {hL₁ : L₁.IsEven} {hL₂ : L₂.IsEven}
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    {γ : H₁ ≃+ H₂} (hγ : IsQuadraticAntiIsometry L₁ L₂ hL₁ hL₂ γ) :
    IsBilinearAntiIsometry L₁ L₂ γ := fun x y ↦ by
  rw [← L₂.polar_discriminantQuadraticMap hL₂, ← L₁.polar_discriminantQuadraticMap hL₁,
    QuadraticMap.polar, QuadraticMap.polar]
  have hadd : ((γ x : L₂.DiscriminantGroup) + (γ y : L₂.DiscriminantGroup)) =
      (γ (x + y) : L₂.DiscriminantGroup) := by rw [γ.map_add, AddSubgroup.coe_add]
  have hadd₁ : ((x : L₁.DiscriminantGroup) + (y : L₁.DiscriminantGroup)) =
      ((x + y : H₁) : L₁.DiscriminantGroup) := rfl
  rw [hadd, hadd₁, hγ (x + y), hγ x, hγ y]; abel

/-- **The glue graph subgroup** `Γ_γ ≤ A_{L₁ ⊥ L₂}`: the preimage under
`A_{L₁ ⊥ L₂} ≃ A_{L₁} × A_{L₂}` of `{(x, γ x) : x ∈ H₁}`. -/
def partialGlueSubgroup (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) : AddSubgroup (L₁.orthogonalSum L₂).DiscriminantGroup :=
  (AddMonoidHom.range (H₁.subtype.prod (H₂.subtype.comp γ.toAddMonoidHom))).comap
    (L₁.discriminantGroupOrthogonalSumEquiv L₂).toAddMonoidHom

/-- Definitional expansion of `TauCeti.IntegralLattice.partialGlueSubgroup`. -/
theorem partialGlueSubgroup_def (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) :
    partialGlueSubgroup L₁ L₂ γ =
      (AddMonoidHom.range (H₁.subtype.prod (H₂.subtype.comp γ.toAddMonoidHom))).comap
        (L₁.discriminantGroupOrthogonalSumEquiv L₂).toAddMonoidHom := (rfl)

@[simp, grind =]
theorem mem_partialGlueSubgroup_iff (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (z : (L₁.orthogonalSum L₂).DiscriminantGroup) :
    z ∈ partialGlueSubgroup L₁ L₂ γ ↔
      ∃ hx : (L₁.discriminantGroupOrthogonalSumEquiv L₂ z).1 ∈ H₁,
        (γ ⟨(L₁.discriminantGroupOrthogonalSumEquiv L₂ z).1, hx⟩ : L₂.DiscriminantGroup) =
          (L₁.discriminantGroupOrthogonalSumEquiv L₂ z).2 := by
  rw [partialGlueSubgroup, AddSubgroup.mem_comap, AddMonoidHom.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨hx, hγ⟩ ↦ ⟨⟨_, hx⟩, Prod.ext rfl hγ⟩⟩
  have hx1 : (x : L₁.DiscriminantGroup) = (L₁.discriminantGroupOrthogonalSumEquiv L₂ z).1 :=
    congrArg Prod.fst hx
  have hx2 : (γ x : L₂.DiscriminantGroup) = (L₁.discriminantGroupOrthogonalSumEquiv L₂ z).2 :=
    congrArg Prod.snd hx
  have hxmem : (L₁.discriminantGroupOrthogonalSumEquiv L₂ z).1 ∈ H₁ := by
    rw [← hx1]; exact x.property
  exact ⟨hxmem, by rw [(Subtype.ext hx1.symm : (⟨_, hxmem⟩ : H₁) = x), hx2]⟩

/-- Canonical additive equivalence `H₁ ≃+ partialGlueSubgroup L₁ L₂ γ` sending `x ∈ H₁` to the
class of `(x, γ x)`. -/
def partialGlueSubgroupEquiv (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) : H₁ ≃+ partialGlueSubgroup L₁ L₂ γ where
  toFun x := ⟨(L₁.discriminantGroupOrthogonalSumEquiv L₂).symm (x, γ x), by
    rw [mem_partialGlueSubgroup_iff, LinearEquiv.apply_symm_apply]; exact ⟨x.property, rfl⟩⟩
  invFun z := ⟨(L₁.discriminantGroupOrthogonalSumEquiv L₂ z.val).1,
    ((mem_partialGlueSubgroup_iff L₁ L₂ γ z.val).mp z.property).1⟩
  left_inv x := Subtype.ext (by simp)
  right_inv z := by
    obtain ⟨hx, hγ⟩ := (mem_partialGlueSubgroup_iff L₁ L₂ γ z.val).mp z.property
    exact Subtype.ext <| (L₁.discriminantGroupOrthogonalSumEquiv L₂).injective <|
      (LinearEquiv.apply_symm_apply _ _).trans (Prod.ext rfl hγ)
  map_add' x y := Subtype.ext <| by
    change (L₁.discriminantGroupOrthogonalSumEquiv L₂).symm ((x : L₁.DiscriminantGroup) + y,
        (γ (x + y) : L₂.DiscriminantGroup)) = _
    rw [γ.map_add, AddSubgroup.coe_add, ← Prod.mk_add_mk,
      (L₁.discriminantGroupOrthogonalSumEquiv L₂).symm.map_add]; rfl

@[simp, grind =]
theorem coe_partialGlueSubgroupEquiv_apply (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (x : H₁) :
    (partialGlueSubgroupEquiv L₁ L₂ γ x : (L₁.orthogonalSum L₂).DiscriminantGroup) =
      (L₁.discriminantGroupOrthogonalSumEquiv L₂).symm (x, γ x) := (rfl)

@[simp, grind =]
theorem coe_partialGlueSubgroupEquiv_symm_apply
    (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (z : partialGlueSubgroup L₁ L₂ γ) :
    ((partialGlueSubgroupEquiv L₁ L₂ γ).symm z : L₁.DiscriminantGroup) =
      (L₁.discriminantGroupOrthogonalSumEquiv L₂ z.val).1 := (rfl)

/-- The glue graph subgroup `Γ_γ` has the same cardinality as `H₁`. -/
theorem natCard_partialGlueSubgroup (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) :
    Nat.card (partialGlueSubgroup L₁ L₂ γ) = Nat.card H₁ :=
  Nat.card_congr (partialGlueSubgroupEquiv L₁ L₂ γ).symm.toEquiv

/-- Two partial glue subgroups coincide if and only if they have the same subgroups `H₁`, `H₂`
and the same graph map on elements. -/
theorem partialGlueSubgroup_eq_partialGlueSubgroup_iff
    (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    {H₁ H₁' : AddSubgroup L₁.DiscriminantGroup} {H₂ H₂' : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (γ' : H₁' ≃+ H₂') :
    partialGlueSubgroup L₁ L₂ γ = partialGlueSubgroup L₁ L₂ γ' ↔
      H₁ = H₁' ∧ H₂ = H₂' ∧ ∀ (x : H₁) (x' : H₁'), (x : L₁.DiscriminantGroup) = x' →
        (γ x : L₂.DiscriminantGroup) = γ' x' := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hmem (a : L₁.DiscriminantGroup) (b : L₂.DiscriminantGroup) :
        (∃ ha : a ∈ H₁, (γ ⟨a, ha⟩ : L₂.DiscriminantGroup) = b) ↔
          (∃ ha' : a ∈ H₁', (γ' ⟨a, ha'⟩ : L₂.DiscriminantGroup) = b) := by
      let z := (L₁.discriminantGroupOrthogonalSumEquiv L₂).symm (a, b)
      have hz : z ∈ partialGlueSubgroup L₁ L₂ γ ↔ z ∈ partialGlueSubgroup L₁ L₂ γ' := by rw [heq]
      rwa [mem_partialGlueSubgroup_iff, mem_partialGlueSubgroup_iff,
        LinearEquiv.apply_symm_apply] at hz
    have h₁ : H₁ = H₁' := AddSubgroup.ext fun a ↦
      ⟨fun ha ↦ ((hmem a (γ ⟨a, ha⟩)).mp ⟨ha, rfl⟩).1,
        fun ha' ↦ ((hmem a (γ' ⟨a, ha'⟩)).mpr ⟨ha', rfl⟩).1⟩
    have h₂ : H₂ = H₂' := AddSubgroup.ext fun b ↦
      ⟨fun hb ↦ by
        obtain ⟨ha', hγ'⟩ := (hmem (γ.symm ⟨b, hb⟩) b).mp
          ⟨(γ.symm ⟨b, hb⟩).property, congrArg Subtype.val (γ.apply_symm_apply ⟨b, hb⟩)⟩
        exact hγ' ▸ (γ' ⟨_, ha'⟩).property,
       fun hb' ↦ by
        obtain ⟨ha, hγ⟩ := (hmem (γ'.symm ⟨b, hb'⟩) b).mpr
          ⟨(γ'.symm ⟨b, hb'⟩).property, congrArg Subtype.val (γ'.apply_symm_apply ⟨b, hb'⟩)⟩
        exact hγ ▸ (γ ⟨_, ha⟩).property⟩
    refine ⟨h₁, h₂, fun x x' hxx' ↦ ?_⟩
    obtain ⟨ha', hγ'⟩ := (hmem x (γ x)).mp ⟨x.property, rfl⟩
    rwa [(Subtype.ext hxx' : (⟨(x : L₁.DiscriminantGroup), ha'⟩ : H₁') = x'), eq_comm] at hγ'
  · rintro ⟨rfl, rfl, hγγ'⟩
    ext z; rw [mem_partialGlueSubgroup_iff, mem_partialGlueSubgroup_iff]
    exact exists_congr fun hx ↦ by rw [hγγ' ⟨_, hx⟩ ⟨_, hx⟩ rfl]

section Nondegenerate

variable (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
variable [L₁.IsNondegenerate] [L₂.IsNondegenerate]

/-- **Bilinear isotropy of the glue graph**: `Γ_γ ≤ A_{L₁ ⊥ L₂}` is bilinear-isotropic if and only
if `γ` is a bilinear anti-isometry. -/
@[simp, grind =]
theorem isIsotropic_partialGlueSubgroup_iff
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) :
    (L₁.orthogonalSum L₂).discriminantBilinearModule.IsIsotropic (partialGlueSubgroup L₁ L₂ γ) ↔
      IsBilinearAntiIsometry L₁ L₂ γ := by
  refine ((L₁.orthogonalSum L₂).discriminantBilinearModule.isIsotropic_def).trans ?_
  rw [isBilinearAntiIsometry_iff]
  refine ⟨fun h x y ↦ ?_, fun h z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · let zx : (L₁.orthogonalSum L₂).discriminantBilinearModule :=
      (L₁.discriminantGroupOrthogonalSumEquiv L₂).symm (x, γ x)
    let zy : (L₁.orthogonalSum L₂).discriminantBilinearModule :=
      (L₁.discriminantGroupOrthogonalSumEquiv L₂).symm (y, γ y)
    have hxy := h zx (partialGlueSubgroupEquiv L₁ L₂ γ x).property zy
      (partialGlueSubgroupEquiv L₁ L₂ γ y).property
    rw [← (L₁.discriminantBilinearIsometryOrthogonalSum L₂).map_pairing zx zy,
      discriminantBilinearIsometryOrthogonalSum_apply L₁ L₂ zx,
      discriminantBilinearIsometryOrthogonalSum_apply L₁ L₂ zy,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hxy
    exact eq_neg_of_add_eq_zero_right hxy
  · obtain ⟨hx₁, hγ₁⟩ := (mem_partialGlueSubgroup_iff L₁ L₂ γ z₁).mp hz₁
    obtain ⟨hx₂, hγ₂⟩ := (mem_partialGlueSubgroup_iff L₁ L₂ γ z₂).mp hz₂
    rw [← (L₁.discriminantBilinearIsometryOrthogonalSum L₂).map_pairing z₁ z₂,
      discriminantBilinearIsometryOrthogonalSum_apply L₁ L₂ z₁,
      discriminantBilinearIsometryOrthogonalSum_apply L₁ L₂ z₂]
    change L₁.discriminantPairing (L₁.discriminantGroupOrthogonalSumEquiv L₂ z₁).1
        (L₁.discriminantGroupOrthogonalSumEquiv L₂ z₂).1 +
      L₂.discriminantPairing (L₁.discriminantGroupOrthogonalSumEquiv L₂ z₁).2
        (L₁.discriminantGroupOrthogonalSumEquiv L₂ z₂).2 = 0
    rw [← hγ₁, ← hγ₂, h ⟨_, hx₁⟩ ⟨_, hx₂⟩, add_neg_cancel]

/-- **Quadratic isotropy of the glue graph**: for even lattices `L₁, L₂`, `Γ_γ ≤ A_{L₁ ⊥ L₂}` is
quadratic-isotropic if and only if `γ` is a quadratic anti-isometry. -/
@[simp, grind =]
theorem isQuadraticIsotropic_partialGlueSubgroup_iff
    (hL₁ : L₁.IsEven) (hL₂ : L₂.IsEven)
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) :
    ((L₁.orthogonalSum L₂).discriminantQuadraticModule
        ((L₁.isEven_orthogonalSum_iff L₂).mpr ⟨hL₁, hL₂⟩)).IsIsotropic
        (partialGlueSubgroup L₁ L₂ γ) ↔
      IsQuadraticAntiIsometry L₁ L₂ hL₁ hL₂ γ := by
  refine (((L₁.orthogonalSum L₂).discriminantQuadraticModule
    ((L₁.isEven_orthogonalSum_iff L₂).mpr ⟨hL₁, hL₂⟩)).isIsotropic_def).trans ?_
  rw [isQuadraticAntiIsometry_iff]
  refine ⟨fun h x ↦ ?_, fun h z hz ↦ ?_⟩
  · let zx : (L₁.orthogonalSum L₂).discriminantQuadraticModule
        ((L₁.isEven_orthogonalSum_iff L₂).mpr ⟨hL₁, hL₂⟩) :=
      (L₁.discriminantGroupOrthogonalSumEquiv L₂).symm (x, γ x)
    have hx := h zx (partialGlueSubgroupEquiv L₁ L₂ γ x).property
    rw [← (L₁.discriminantQuadraticIsometryOrthogonalSum L₂ hL₁ hL₂).map_app zx,
      discriminantQuadraticIsometryOrthogonalSum_apply L₁ L₂ hL₁ hL₂ zx,
      LinearEquiv.apply_symm_apply] at hx
    exact eq_neg_of_add_eq_zero_right hx
  · obtain ⟨hx, hγ⟩ := (mem_partialGlueSubgroup_iff L₁ L₂ γ z).mp hz
    rw [← (L₁.discriminantQuadraticIsometryOrthogonalSum L₂ hL₁ hL₂).map_app z,
      discriminantQuadraticIsometryOrthogonalSum_apply L₁ L₂ hL₁ hL₂ z]
    change L₁.discriminantQuadraticMap hL₁ (L₁.discriminantGroupOrthogonalSumEquiv L₂ z).1 +
      L₂.discriminantQuadraticMap hL₂ (L₁.discriminantGroupOrthogonalSumEquiv L₂ z).2 = 0
    rw [← hγ, h ⟨_, hx⟩, add_neg_cancel]

/-- **Nikulin's partially glued integral lattice** `L₁ ⊥_γ L₂`: the integral overlattice of
`L₁ ⊥ L₂` cut out by `partialGlueSubgroup L₁ L₂ γ` for a bilinear anti-isometry `γ : H₁ ≃+ H₂`. -/
noncomputable def partialGlue
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    IntegralLattice (V₁ × V₂) :=
  (((L₁.orthogonalSum L₂).isIntegral_intermediateCarrierOfDiscriminantSubgroup_iff
      (partialGlueSubgroup L₁ L₂ γ)).mpr
    ((isIsotropic_partialGlueSubgroup_iff L₁ L₂ γ).mpr hγ)).toIntegralLattice

/-- Definitional expansion of `TauCeti.IntegralLattice.partialGlue`. -/
theorem partialGlue_def
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    partialGlue L₁ L₂ γ hγ =
      (((L₁.orthogonalSum L₂).isIntegral_intermediateCarrierOfDiscriminantSubgroup_iff
          (partialGlueSubgroup L₁ L₂ γ)).mpr
        ((isIsotropic_partialGlueSubgroup_iff L₁ L₂ γ).mpr hγ)).toIntegralLattice := (rfl)

/-- The carrier of `partialGlue` is the inverse image of `partialGlueSubgroup` in `(L₁ ⊥ L₂)ᵛ`. -/
@[grind =]
theorem partialGlue_carrier
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    (partialGlue L₁ L₂ γ hγ).carrier =
      ((L₁.orthogonalSum L₂).intermediateCarrierOfDiscriminantSubgroup
        (partialGlueSubgroup L₁ L₂ γ)).val :=
  IntermediateCarrier.IsIntegral.toIntegralLattice_carrier _

@[simp, grind =]
theorem partialGlue_form
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    (partialGlue L₁ L₂ γ hγ).form = (L₁.orthogonalSum L₂).form :=
  IntermediateCarrier.IsIntegral.toIntegralLattice_form _

/-- The partially glued lattice over two nondegenerate lattices is nondegenerate. -/
instance instIsNondegeneratePartialGlue
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    (partialGlue L₁ L₂ γ hγ).IsNondegenerate :=
  IntermediateCarrier.IsIntegral.instIsNondegenerate _

/-- The orthogonal sum carrier `L₁ ⊥ L₂` is contained in `partialGlue L₁ L₂ γ hγ`. -/
theorem orthogonalSum_carrier_le_partialGlue
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    (L₁.orthogonalSum L₂).carrier ≤ (partialGlue L₁ L₂ γ hγ).carrier := by
  rw [partialGlue_carrier]
  exact ((L₁.orthogonalSum L₂).intermediateCarrierOfDiscriminantSubgroup _).property.1

/-- When `L₁` and `L₂` are even and `γ` is a quadratic anti-isometry, `partialGlue` is even. -/
theorem isEven_partialGlue (hL₁ : L₁.IsEven) (hL₂ : L₂.IsEven)
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsQuadraticAntiIsometry L₁ L₂ hL₁ hL₂ γ) :
    (partialGlue L₁ L₂ γ hγ.isBilinearAntiIsometry).IsEven := by
  have hEven := ((L₁.orthogonalSum L₂).isEven_intermediateCarrierOfDiscriminantSubgroup_iff
    ((L₁.isEven_orthogonalSum_iff L₂).mpr ⟨hL₁, hL₂⟩) (partialGlueSubgroup L₁ L₂ γ)).mpr
    ((isQuadraticIsotropic_partialGlueSubgroup_iff L₁ L₂ hL₁ hL₂ γ).mpr hγ)
  exact hEven.isEven_toIntegralLattice

@[simp]
theorem mem_partialGlue_iff_of_dualCarrier
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ)
    (x : L₁.dualCarrier) (y : L₂.dualCarrier) :
    (x.val, y.val) ∈ (partialGlue L₁ L₂ γ hγ).carrier ↔
      ∃ hx : Submodule.Quotient.mk x ∈ H₁,
        (γ ⟨Submodule.Quotient.mk x, hx⟩ : L₂.DiscriminantGroup) = Submodule.Quotient.mk y := by
  rw [partialGlue_carrier]
  simpa only [coe_orthogonalSumDualCarrierEquiv_symm_apply, mem_partialGlueSubgroup_iff,
    discriminantGroupOrthogonalSumEquiv_mk, LinearEquiv.apply_symm_apply] using
    (L₁.orthogonalSum L₂).coe_mem_intermediateCarrierOfDiscriminantSubgroup_iff
      (partialGlueSubgroup L₁ L₂ γ) ((L₁.orthogonalSumDualCarrierEquiv L₂).symm (x, y))

/-- **Membership rule for partial gluings**: `(v₁, v₂) ∈ L₁ ⊥_γ L₂` iff `v₁ ∈ L₁ᵛ`, `v₂ ∈ L₂ᵛ`,
`v₁ + L₁ ∈ H₁`, and `γ(v₁ + L₁) = v₂ + L₂`. -/
theorem mem_partialGlue_carrier_iff
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) (v : V₁ × V₂) :
    v ∈ (partialGlue L₁ L₂ γ hγ).carrier ↔
      ∃ (hv₁ : v.1 ∈ L₁.dualCarrier) (hv₂ : v.2 ∈ L₂.dualCarrier)
        (hH₁ : Submodule.Quotient.mk (⟨v.1, hv₁⟩ : L₁.dualCarrier) ∈ H₁),
        (γ ⟨Submodule.Quotient.mk (⟨v.1, hv₁⟩ : L₁.dualCarrier), hH₁⟩ :
          L₂.DiscriminantGroup) =
          Submodule.Quotient.mk (⟨v.2, hv₂⟩ : L₂.dualCarrier) := by
  refine ⟨fun hv ↦ ?_, fun ⟨hv₁, hv₂, hH₁, hγv⟩ ↦
    (mem_partialGlue_iff_of_dualCarrier L₁ L₂ γ hγ ⟨v.1, hv₁⟩ ⟨v.2, hv₂⟩).mpr ⟨hH₁, hγv⟩⟩
  have hd : v ∈ (L₁.orthogonalSum L₂).dualCarrier :=
    ((L₁.orthogonalSum L₂).intermediateCarrierOfDiscriminantSubgroup _).property.2
      (by rwa [← partialGlue_carrier])
  obtain ⟨hv₁, hv₂⟩ := (L₁.mem_dualCarrier_orthogonalSum L₂ v).mp hd
  obtain ⟨hH₁, hγv⟩ := (mem_partialGlue_iff_of_dualCarrier L₁ L₂ γ hγ ⟨v.1, hv₁⟩ ⟨v.2, hv₂⟩).mp hv
  exact ⟨hv₁, hv₂, hH₁, hγv⟩

/-- **Left coordinate intersection**: `(x, 0) ∈ L₁ ⊥_γ L₂ ↔ x ∈ L₁`. -/
@[simp, grind =]
theorem mem_partialGlue_left_iff
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) (x : V₁) :
    (x, 0) ∈ (partialGlue L₁ L₂ γ hγ).carrier ↔ x ∈ L₁.carrier := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ orthogonalSum_carrier_le_partialGlue L₁ L₂ γ hγ ?_⟩
  · obtain ⟨hx₁, hx₂, hH₁, hγx⟩ := (mem_partialGlue_carrier_iff L₁ L₂ γ hγ (x, 0)).mp hx
    have hy0 : (Submodule.Quotient.mk (⟨0, hx₂⟩ : L₂.dualCarrier) : L₂.DiscriminantGroup) = 0 :=
      (L₂.discriminantGroup_mk_eq_zero_iff _).mpr L₂.carrier.zero_mem
    have hx0 : (⟨Submodule.Quotient.mk (⟨x, hx₁⟩ : L₁.dualCarrier), hH₁⟩ : H₁) = 0 :=
      γ.injective ((Subtype.ext (hγx.trans hy0)).trans γ.map_zero.symm)
    exact (L₁.discriminantGroup_mk_eq_zero_iff _).mp (congrArg Subtype.val hx0)
  · rw [orthogonalSum_carrier, Submodule.mem_prod]; exact ⟨hx, L₂.carrier.zero_mem⟩

/-- **Right coordinate intersection**: `(0, y) ∈ L₁ ⊥_γ L₂ ↔ y ∈ L₂`. -/
@[simp, grind =]
theorem mem_partialGlue_right_iff
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) (y : V₂) :
    (0, y) ∈ (partialGlue L₁ L₂ γ hγ).carrier ↔ y ∈ L₂.carrier := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ orthogonalSum_carrier_le_partialGlue L₁ L₂ γ hγ ?_⟩
  · obtain ⟨hy₁, hy₂, hH₁, hγy⟩ := (mem_partialGlue_carrier_iff L₁ L₂ γ hγ (0, y)).mp hy
    have hx0 : (⟨Submodule.Quotient.mk (⟨0, hy₁⟩ : L₁.dualCarrier), hH₁⟩ : H₁) = 0 :=
      Subtype.ext ((L₁.discriminantGroup_mk_eq_zero_iff _).mpr L₁.carrier.zero_mem)
    have h0 : (Submodule.Quotient.mk (⟨y, hy₂⟩ : L₂.dualCarrier) : L₂.DiscriminantGroup) = 0 := by
      rw [← hγy, hx0, γ.map_zero, ZeroMemClass.coe_zero]
    exact (L₂.discriminantGroup_mk_eq_zero_iff _).mp h0
  · rw [orthogonalSum_carrier, Submodule.mem_prod]; exact ⟨L₁.carrier.zero_mem, hy⟩

/-- Canonical `ℤ`-linear inclusion of `L₁` into `partialGlue L₁ L₂ γ hγ`. -/
noncomputable def partialGlueLeft
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    L₁ →ₗ[ℤ] partialGlue L₁ L₂ γ hγ :=
  ((LinearMap.inl ℤ V₁ V₂).comp L₁.carrier.subtype).codRestrict _
    fun x ↦ (mem_partialGlue_left_iff L₁ L₂ γ hγ x).mpr x.property

/-- Canonical `ℤ`-linear inclusion of `L₂` into `partialGlue L₁ L₂ γ hγ`. -/
noncomputable def partialGlueRight
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    L₂ →ₗ[ℤ] partialGlue L₁ L₂ γ hγ :=
  ((LinearMap.inr ℤ V₁ V₂).comp L₂.carrier.subtype).codRestrict _
    fun y ↦ (mem_partialGlue_right_iff L₁ L₂ γ hγ y).mpr y.property

@[simp, grind =]
theorem coe_partialGlueLeft_apply
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) (x : L₁) :
    (partialGlueLeft L₁ L₂ γ hγ x : V₁ × V₂) = ((x : V₁), 0) := (rfl)

@[simp, grind =]
theorem coe_partialGlueRight_apply
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) (y : L₂) :
    (partialGlueRight L₁ L₂ γ hγ y : V₁ × V₂) = (0, (y : V₂)) := (rfl)

@[simp]
theorem integralForm_partialGlueLeft
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) (x y : L₁) :
    (partialGlue L₁ L₂ γ hγ).integralForm
        (partialGlueLeft L₁ L₂ γ hγ x) (partialGlueLeft L₁ L₂ γ hγ y) =
      L₁.integralForm x y := Int.cast_injective (α := ℚ) (by simp [partialGlue_form])

@[simp]
theorem integralForm_partialGlueRight
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) (x y : L₂) :
    (partialGlue L₁ L₂ γ hγ).integralForm
        (partialGlueRight L₁ L₂ γ hγ x) (partialGlueRight L₁ L₂ γ hγ y) =
      L₂.integralForm x y := Int.cast_injective (α := ℚ) (by simp [partialGlue_form])

@[simp]
theorem integralForm_partialGlueLeft_partialGlueRight
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) (x : L₁) (y : L₂) :
    (partialGlue L₁ L₂ γ hγ).integralForm
        (partialGlueLeft L₁ L₂ γ hγ x) (partialGlueRight L₁ L₂ γ hγ y) = 0 :=
  Int.cast_injective (α := ℚ) (by simp [partialGlue_form])

@[simp]
theorem integralForm_partialGlueRight_partialGlueLeft
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) (x : L₂) (y : L₁) :
    (partialGlue L₁ L₂ γ hγ).integralForm
        (partialGlueRight L₁ L₂ γ hγ x) (partialGlueLeft L₁ L₂ γ hγ y) = 0 :=
  ((partialGlue L₁ L₂ γ hγ).isSymm_integralForm.eq _ _).trans
    (integralForm_partialGlueLeft_partialGlueRight L₁ L₂ γ hγ y x)

/-- The first factor inclusion `partialGlueLeft` is injective. -/
theorem partialGlueLeft_injective
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    Function.Injective (partialGlueLeft L₁ L₂ γ hγ) := fun _ _ h ↦
  Subtype.ext <| congrArg (fun z : partialGlue L₁ L₂ γ hγ ↦ (z : V₁ × V₂).1) h

/-- The second factor inclusion `partialGlueRight` is injective. -/
theorem partialGlueRight_injective
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    Function.Injective (partialGlueRight L₁ L₂ γ hγ) := fun _ _ h ↦
  Subtype.ext <| congrArg (fun z : partialGlue L₁ L₂ γ hγ ↦ (z : V₁ × V₂).2) h

/-- `partialGlueLeft` has range equal to the kernel of second-coordinate projection. -/
theorem range_partialGlueLeft
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    LinearMap.range (partialGlueLeft L₁ L₂ γ hγ) =
      LinearMap.ker ((LinearMap.snd ℤ V₁ V₂).comp (partialGlue L₁ L₂ γ hγ).carrier.subtype) := by
  ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
    LinearMap.snd_apply, Submodule.subtype_apply]
  refine ⟨fun ⟨_, hy⟩ ↦ hy ▸ rfl, fun hx ↦ ⟨⟨x.val.1, (mem_partialGlue_left_iff L₁ L₂ γ hγ _).mp
    ((Prod.ext rfl hx.symm : (x.val.1, 0) =
      x.val).symm ▸ x.property)⟩, Subtype.ext (Prod.ext rfl hx.symm)⟩⟩

/-- `partialGlueRight` has range equal to the kernel of first-coordinate projection. -/
theorem range_partialGlueRight
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    LinearMap.range (partialGlueRight L₁ L₂ γ hγ) =
      LinearMap.ker ((LinearMap.fst ℤ V₁ V₂).comp (partialGlue L₁ L₂ γ hγ).carrier.subtype) := by
  ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
    LinearMap.fst_apply, Submodule.subtype_apply]
  refine ⟨fun ⟨_, hy⟩ ↦ hy ▸ rfl, fun hx ↦ ⟨⟨x.val.2, (mem_partialGlue_right_iff L₁ L₂ γ hγ _).mp
    ((Prod.ext hx.symm rfl : (0, x.val.2) =
      x.val).symm ▸ x.property)⟩, Subtype.ext (Prod.ext hx.symm rfl)⟩⟩

/-- **Primitivity of the left factor**: the integral cokernel of `partialGlueLeft` is
torsion-free. -/
theorem isTorsionFree_quotient_range_partialGlueLeft
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    Module.IsTorsionFree ℤ
      (partialGlue L₁ L₂ γ hγ ⧸ LinearMap.range (partialGlueLeft L₁ L₂ γ hγ)) := by
  rw [range_partialGlueLeft]
  let f := (LinearMap.snd ℤ V₁ V₂).comp (partialGlue L₁ L₂ γ hγ).carrier.subtype
  let : Module.IsTorsionFree ℤ V₂ := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ V₂
  exact f.quotKerEquivRange.injective.moduleIsTorsionFree _ (map_smul _)

/-- **Primitivity of the right factor**: the integral cokernel of `partialGlueRight` is
torsion-free. -/
theorem isTorsionFree_quotient_range_partialGlueRight
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    Module.IsTorsionFree ℤ
      (partialGlue L₁ L₂ γ hγ ⧸ LinearMap.range (partialGlueRight L₁ L₂ γ hγ)) := by
  rw [range_partialGlueRight]
  let f := (LinearMap.fst ℤ V₁ V₂).comp (partialGlue L₁ L₂ γ hγ).carrier.subtype
  let : Module.IsTorsionFree ℤ V₁ := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ V₁
  exact f.quotKerEquivRange.injective.moduleIsTorsionFree _ (map_smul _)

/-- **Index of a partial gluing**: `[L₁ ⊥_γ L₂ : L₁ ⊥ L₂] = |H₁|`. -/
theorem relIndex_partialGlue
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    (L₁.orthogonalSum L₂).carrier.toAddSubgroup.relIndex
        (partialGlue L₁ L₂ γ hγ).carrier.toAddSubgroup = Nat.card H₁ := by
  rw [partialGlue_carrier, ← IntermediateCarrier.index_def,
    IntermediateCarrier.index_intermediateCarrierOfDiscriminantSubgroup,
    natCard_partialGlueSubgroup]

/-- **Discriminant scaling of a partial gluing**:
`disc(L₁ ⊥_γ L₂) · |H₁|² = disc(L₁) · disc(L₂)`. -/
theorem discriminant_partialGlue_mul_natCard_sq
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    (partialGlue L₁ L₂ γ hγ).discriminant * Nat.card H₁ ^ 2 =
      L₁.discriminant * L₂.discriminant := by
  have h := IntermediateCarrier.IsIntegral.discriminant_mul_natCard_sq
    (((L₁.orthogonalSum L₂).isIntegral_intermediateCarrierOfDiscriminantSubgroup_iff
      (partialGlueSubgroup L₁ L₂ γ)).mpr ((isIsotropic_partialGlueSubgroup_iff L₁ L₂ γ).mpr hγ))
  rwa [natCard_partialGlueSubgroup, discriminant_orthogonalSum] at h

/-- **Signature of a partial gluing**: `sig(L₁ ⊥_γ L₂) = sig(L₁) + sig(L₂)`. -/
@[simp]
theorem signature_partialGlue
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    (partialGlue L₁ L₂ γ hγ).signature =
      (L₁.sigPos + L₂.sigPos, L₁.sigNull + L₂.sigNull, L₁.sigNeg + L₂.sigNeg) :=
  (signature_eq_of_equivalent (partialGlue_form L₁ L₂ γ hγ ▸ .refl _)).trans
    (signature_orthogonalSum L₁ L₂)

end Nondegenerate

end PartialGluing

end TauCeti.IntegralLattice
