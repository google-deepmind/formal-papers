module

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.SubgroupGrowth.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import TauCeti.GroupTheory.FreeGroup.Centralizer

/-!
# Type-Preserving Outer Automorphisms, Generating Tuples, Characteristic Cores, and Extensions

Domain-agnostic automorphism and subgroup-extension theory built on
`PaperLib.GroupTheory.Automorphism.Outer`, `PaperLib.GroupTheory.SubgroupGrowth.Basic`,
`Mathlib.GroupTheory.Subgroup.Centralizer`, and `TauCeti.GroupTheory.FreeGroup.Centralizer`:
type- and orientation-preserving outer automorphisms, generating-tuple actions and finite
permutation stabilizers, characteristic cores and finite stabilizer cosets via Marshall Hall's
theorem, unique extension of subgroup automorphisms with a sharpness counterexample on $F_3$, and
normalizer outer embeddings.

## Main declarations

- `MulAut.IsConjInvariant`, `MulAut.typePreservingSubgroup`,
  `MulAut.OutAut.typePreservingSubgroup`, `MulAut.OutAut.typePreservingQuotientMulEquiv`,
  `MulAut.OutAut.orientationHom`, `MulAut.orientedTypePreservingSubgroup`,
  `MulAut.OutAut.orientedTypePreservingSubgroup`,
  `MulAut.index_orientedTypePreservingSubgroup_le_two`,
  `MulAut.index_orientedTypePreservingSubgroup_eq_two`,
  `MulAut.OutAut.index_orientedTypePreservingSubgroup_le_two`,
  `MulAut.OutAut.index_orientedTypePreservingSubgroup_eq_two`,
  `MulAut.typePreservingSubgroup_eq_top`, `MulAut.OutAut.typePreservingSubgroup_eq_top`.
- `MulAut.IsGeneratingTuple`, `MulAut.instMulActionGeneratingTuple`, `MulAut.SimultaneouslyConj`,
  `MulAut.GeneratingTupleConjClass`, `MulAut.instMulActionOutAutGeneratingTupleConjClass`,
  `MulAut.eq_of_comp_eq_of_isGeneratingTuple`, `MulAut.eq_one_iff_comp_eq_of_isGeneratingTuple`,
  `MulAut.tupleRangeStabilizer`, `MulAut.tupleRangeStabilizerToPerm`,
  `MulAut.tupleRangeStabilizerToPerm_injective`, `MulAut.finite_tupleRangeStabilizer`.
- `Subgroup.characteristicCore`, `Subgroup.instCharacteristicCharacteristicCore`,
  `Subgroup.finite_autOrbit`, `Subgroup.instFiniteIndexCharacteristicCore`,
  `MulAut.subgroupStabilizer`, `MulAut.restrictToSubgroup`,
  `MulAut.instFiniteIndexSubgroupStabilizer`, `MulAut.finite_quotient_subgroupStabilizer`,
  `MulAut.finite_quotient_comap_subgroupStabilizer`.
- `MulAut.eq_one_of_normal_centralizer_eq_bot`, `MulAut.eq_of_eq_on_of_normal_centralizer_eq_bot`,
  `MulAut.restrictToSubgroup_injective_of_normal_centralizer_eq_bot`,
  `Subgroup.centralizer_eq_bot_of_not_isCyclic`,
  `MulAut.eq_of_eq_on_of_not_isCyclic_characteristicCore`, `MulAut.eq_of_eq_on_of_finiteIndex`,
  `MulAut.restrictToSubgroup_injective_of_finiteIndex`, `MulAut.freeGroupFinThreeInvolution`,
  `MulAut.exists_ne_one_fixing_noncyclic_subgroup_freeGroup_fin_three`.
- `Subgroup.normalizerMonoidHom_injective_of_centralizer_eq_bot`,
  `Subgroup.map_subgroupOf_normalizerMonoidHom`, `Subgroup.normalizerOutAutHom`,
  `Subgroup.range_normalizerOutAutHom`, `Subgroup.normalizerOutAutHom_injective`,
  `Subgroup.normalizerQuotientMulEquivRange`.
-/

@[expose] public section

/-! ### 1. Conjugation-invariant classifiers and type/orientation-preserving outer automorphisms -/

private lemma subgroupOf_inf_ker_eq_ker {H K : Type*} [Group H] [Group K]
    (A : Subgroup H) (f : H →* K) : (A ⊓ f.ker).subgroupOf A = (f.comp A.subtype).ker := by
  ext ⟨x, _⟩; simp [Subgroup.mem_subgroupOf]

private lemma index_ker_le_two_of_intUnits {H : Type*} [Group H] (f : H →* ℤˣ) :
    f.ker.index ≤ 2 := by
  rw [Subgroup.index_ker]
  exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq
    (by simp [Nat.card_eq_fintype_card])

private lemma index_ker_eq_two_of_intUnits {H : Type*} [Group H] {f : H →* ℤˣ}
    (h : ∃ x : H, f x = -1) : f.ker.index = 2 := by
  have htop : f.range = ⊤ := eq_top_iff.mpr fun u _ ↦
    (Int.units_eq_one_or u).elim (fun hu ↦ hu ▸ ⟨1, map_one f⟩) (fun hu ↦ hu ▸ h)
  rw [Subgroup.index_ker, htop, Subgroup.card_top, Nat.card_eq_fintype_card]; rfl

namespace MulAut

section TypePreserving

variable {G α : Type*} [Group G]

/-- A classifier `τ : G → α` is conjugation-invariant if `τ (g * x * g⁻¹) = τ x` for all `g, x`. -/
def IsConjInvariant (τ : G → α) : Prop := ∀ (g x : G), τ (g * x * g⁻¹) = τ x

@[grind =] theorem isConjInvariant_iff (τ : G → α) :
    IsConjInvariant τ ↔ ∀ (g x : G), τ (g * x * g⁻¹) = τ x := Iff.rfl

/-- A conjugation-invariant classifier is invariant under `MulAut.conj g`. -/
theorem IsConjInvariant.map_conj {τ : G → α} (hτ : IsConjInvariant τ) (g x : G) :
    τ (MulAut.conj g x) = τ x := hτ g x

/-- Subgroup of `MulAut G` preserving a classifier `τ : G → α` pointwise. -/
def typePreservingSubgroup (τ : G → α) : Subgroup (MulAut G) where
  carrier := {φ : MulAut G | ∀ x : G, τ (φ x) = τ x}
  one_mem' _ := rfl
  mul_mem' {_ ψ} hφ hψ x := (hφ (ψ x)).trans (hψ x)
  inv_mem' {φ} hφ x := (hφ (φ.symm x)).symm.trans (congrArg τ (φ.apply_symm_apply x))

theorem typePreservingSubgroup_def (τ : G → α) :
    (typePreservingSubgroup τ : Set (MulAut G)) = {φ : MulAut G | ∀ x : G, τ (φ x) = τ x} := rfl

@[simp, grind =] theorem mem_typePreservingSubgroup_iff {τ : G → α} {φ : MulAut G} :
    φ ∈ typePreservingSubgroup τ ↔ ∀ x : G, τ (φ x) = τ x := Iff.rfl

/-- Every inner automorphism preserves any conjugation-invariant classifier `τ`. -/
theorem innerAut_le_typePreservingSubgroup {τ : G → α} (hτ : IsConjInvariant τ) :
    MulAut.innerAut G ≤ typePreservingSubgroup τ := by rintro _ ⟨g, rfl⟩ x; exact hτ g x

/-- Full-group collapse: if every automorphism preserves `τ`, then `typePreservingSubgroup τ = ⊤`.
-/
theorem typePreservingSubgroup_eq_top {τ : G → α}
    (hτ : ∀ (φ : MulAut G) (x : G), τ (φ x) = τ x) : typePreservingSubgroup τ = ⊤ :=
  eq_top_iff.mpr fun φ _ x ↦ hτ φ x

/-- Subgroup of `MulAut G` preserving both `τ : G → α` and an orientation sign `ε : MulAut G →* ℤˣ`.
-/
def orientedTypePreservingSubgroup (τ : G → α) (ε : MulAut G →* ℤˣ) : Subgroup (MulAut G) :=
  typePreservingSubgroup τ ⊓ ε.ker

theorem orientedTypePreservingSubgroup_def (τ : G → α) (ε : MulAut G →* ℤˣ) :
    orientedTypePreservingSubgroup τ ε = typePreservingSubgroup τ ⊓ ε.ker := rfl

@[simp, grind =] theorem mem_orientedTypePreservingSubgroup_iff {τ : G → α} {ε : MulAut G →* ℤˣ}
    {φ : MulAut G} :
    φ ∈ orientedTypePreservingSubgroup τ ε ↔ (∀ x : G, τ (φ x) = τ x) ∧ ε φ = 1 := Iff.rfl

/-- `MulAut.orientedTypePreservingSubgroup τ ε` is contained in `MulAut.typePreservingSubgroup τ`.
-/
theorem orientedTypePreservingSubgroup_le_typePreservingSubgroup (τ : G → α) (ε : MulAut G →* ℤˣ) :
    orientedTypePreservingSubgroup τ ε ≤ typePreservingSubgroup τ := inf_le_left

/-- Every inner automorphism lies in `orientedTypePreservingSubgroup τ ε` when `τ` is
conjugation-invariant and `ε` vanishes on `MulAut.innerAut G`. -/
theorem innerAut_le_orientedTypePreservingSubgroup {τ : G → α} {ε : MulAut G →* ℤˣ}
    (hτ : IsConjInvariant τ) (hε : MulAut.innerAut G ≤ ε.ker) :
    MulAut.innerAut G ≤ orientedTypePreservingSubgroup τ ε :=
  le_inf (innerAut_le_typePreservingSubgroup hτ) hε

/-- `orientedTypePreservingSubgroup τ ε` has index at most `2` in `typePreservingSubgroup τ`. -/
theorem index_orientedTypePreservingSubgroup_le_two (τ : G → α) (ε : MulAut G →* ℤˣ) :
    ((orientedTypePreservingSubgroup τ ε).subgroupOf (typePreservingSubgroup τ)).index ≤ 2 := by
  rw [orientedTypePreservingSubgroup_def, subgroupOf_inf_ker_eq_ker]
  exact index_ker_le_two_of_intUnits _

/-- When an orientation-reversing type-preserving automorphism exists, the oriented type-preserving
subgroup has exact index `2` inside `MulAut.typePreservingSubgroup τ`. -/
theorem index_orientedTypePreservingSubgroup_eq_two {τ : G → α} {ε : MulAut G →* ℤˣ}
    (hrev : ∃ φ ∈ typePreservingSubgroup τ, ε φ = -1) :
    ((orientedTypePreservingSubgroup τ ε).subgroupOf (typePreservingSubgroup τ)).index = 2 := by
  rw [orientedTypePreservingSubgroup_def, subgroupOf_inf_ker_eq_ker]
  rcases hrev with ⟨φ, hφ, hεφ⟩; exact index_ker_eq_two_of_intUnits ⟨⟨φ, hφ⟩, hεφ⟩

/-- Positive non-vacuity witness for `MulAut.IsConjInvariant`: `orderOf` on `Equiv.Perm (Fin 3)`. -/
theorem exists_nontrivial_isConjInvariant :
    ∃ τ : Equiv.Perm (Fin 3) → ℕ, IsConjInvariant τ :=
  ⟨orderOf, fun g x ↦ by simpa [MulAut.conj_apply] using (MulAut.conj g).orderOf_eq x⟩

/-- Negative non-tautology witness for `MulAut.IsConjInvariant`: `id` on `Equiv.Perm (Fin 3)`. -/
theorem exists_nontrivial_not_isConjInvariant :
    ∃ τ : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3), ¬ IsConjInvariant τ :=
  ⟨id, fun h ↦ (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ ≠
    Equiv.swap 1 2) (h (Equiv.swap 0 1) (Equiv.swap 1 2))⟩

end TypePreserving

namespace OutAut

variable {G α : Type*} [Group G]

/-- Outer automorphism subgroup preserving `τ : G → α`, the image of `typePreservingSubgroup τ`. -/
def typePreservingSubgroup (τ : G → α) : Subgroup (MulAut.OutAut G) :=
  (MulAut.typePreservingSubgroup τ).map (MulAut.outAutMk G)

theorem typePreservingSubgroup_def (τ : G → α) :
    typePreservingSubgroup τ = (MulAut.typePreservingSubgroup τ).map (MulAut.outAutMk G) := rfl

@[simp, grind =] theorem mk_mem_typePreservingSubgroup_iff {τ : G → α}
    (hτ : MulAut.IsConjInvariant τ) (φ : MulAut G) :
    (QuotientGroup.mk φ : MulAut.OutAut G) ∈ typePreservingSubgroup τ ↔
      ∀ x : G, τ (φ x) = τ x := by
  refine ⟨?_, fun hφ ↦ ⟨φ, hφ, rfl⟩⟩; rintro ⟨ψ, hψ, heq⟩
  have hprod := (MulAut.typePreservingSubgroup τ).mul_mem hψ
    (MulAut.innerAut_le_typePreservingSubgroup hτ (QuotientGroup.eq.mp heq))
  rwa [mul_inv_cancel_left, MulAut.mem_typePreservingSubgroup_iff] at hprod

@[grind =] theorem outAutMk_mem_typePreservingSubgroup_iff {τ : G → α}
    (hτ : MulAut.IsConjInvariant τ) (φ : MulAut G) :
    MulAut.outAutMk G φ ∈ typePreservingSubgroup τ ↔ ∀ x : G, τ (φ x) = τ x :=
  mk_mem_typePreservingSubgroup_iff hτ φ

/-- Full-group collapse in `OutAut G`: if every automorphism preserves `τ`, then
`OutAut.typePreservingSubgroup τ = ⊤`. -/
theorem typePreservingSubgroup_eq_top {τ : G → α}
    (hτ : ∀ (φ : MulAut G) (x : G), τ (φ x) = τ x) : typePreservingSubgroup τ = ⊤ := by
  rw [typePreservingSubgroup_def, MulAut.typePreservingSubgroup_eq_top hτ,
    Subgroup.map_top_of_surjective _ (MulAut.outAutMk_surjective G)]

/-- Canonical quotient isomorphism
`MulAut.typePreservingSubgroup τ ⧸ (MulAut.innerAut G).subgroupOf _ ≃* typePreservingSubgroup τ`.
-/
noncomputable def typePreservingQuotientMulEquiv (τ : G → α) :
    (MulAut.typePreservingSubgroup τ) ⧸
        ((MulAut.innerAut G).subgroupOf (MulAut.typePreservingSubgroup τ)) ≃*
      typePreservingSubgroup τ :=
  let f : MulAut.typePreservingSubgroup τ →* MulAut.OutAut G :=
    (MulAut.outAutMk G).comp (MulAut.typePreservingSubgroup τ).subtype
  have hker : (MulAut.innerAut G).subgroupOf (MulAut.typePreservingSubgroup τ) = f.ker := by
    ext ⟨φ, _⟩; change φ ∈ MulAut.innerAut G ↔ (QuotientGroup.mk φ : MulAut.OutAut G) = 1
    exact (QuotientGroup.eq_one_iff φ).symm
  have hrange : f.range = typePreservingSubgroup τ := by
    ext x; simp [f, typePreservingSubgroup_def, Subgroup.mem_map]
  (QuotientGroup.quotientMulEquivOfEq hker).trans
    ((QuotientGroup.quotientKerEquivRange f).trans (MulEquiv.subgroupCongr hrange))

@[simp, grind =] theorem coe_typePreservingQuotientMulEquiv_mk (τ : G → α)
    (φ : MulAut.typePreservingSubgroup τ) :
    (typePreservingQuotientMulEquiv τ (QuotientGroup.mk φ) : MulAut.OutAut G) =
      MulAut.outAutMk G φ.val := rfl

/-- Orientation sign homomorphism `MulAut.OutAut G →* ℤˣ` descended from `ε : MulAut G →* ℤˣ`. -/
def orientationHom (ε : MulAut G →* ℤˣ) (hε : MulAut.innerAut G ≤ ε.ker) :
    MulAut.OutAut G →* ℤˣ := QuotientGroup.lift (MulAut.innerAut G) ε hε

theorem orientationHom_def (ε : MulAut G →* ℤˣ) (hε : MulAut.innerAut G ≤ ε.ker) :
    orientationHom ε hε = QuotientGroup.lift (MulAut.innerAut G) ε hε := rfl

@[simp, grind =] theorem orientationHom_mk (ε : MulAut G →* ℤˣ) (hε : MulAut.innerAut G ≤ ε.ker)
    (φ : MulAut G) : orientationHom ε hε (QuotientGroup.mk φ) = ε φ := rfl

/-- Orientation-and-type-preserving outer automorphism subgroup of `MulAut.OutAut G`. -/
def orientedTypePreservingSubgroup (τ : G → α) (ε : MulAut G →* ℤˣ)
    (hε : MulAut.innerAut G ≤ ε.ker) : Subgroup (MulAut.OutAut G) :=
  typePreservingSubgroup τ ⊓ (orientationHom ε hε).ker

theorem orientedTypePreservingSubgroup_def (τ : G → α) (ε : MulAut G →* ℤˣ)
    (hε : MulAut.innerAut G ≤ ε.ker) :
    orientedTypePreservingSubgroup τ ε hε =
      typePreservingSubgroup τ ⊓ (orientationHom ε hε).ker := rfl

@[simp, grind =] theorem mk_mem_orientedTypePreservingSubgroup_iff {τ : G → α}
    (hτ : MulAut.IsConjInvariant τ) {ε : MulAut G →* ℤˣ} (hε : MulAut.innerAut G ≤ ε.ker)
    (φ : MulAut G) :
    (QuotientGroup.mk φ : MulAut.OutAut G) ∈ orientedTypePreservingSubgroup τ ε hε ↔
      (∀ x : G, τ (φ x) = τ x) ∧ ε φ = 1 := by
  simp only [orientedTypePreservingSubgroup_def, Subgroup.mem_inf,
    mk_mem_typePreservingSubgroup_iff hτ, MonoidHom.mem_ker, orientationHom_mk]

/-- `OutAut.orientedTypePreservingSubgroup τ ε hε` is the image of
`MulAut.orientedTypePreservingSubgroup τ ε` under `MulAut.outAutMk G`. -/
theorem orientedTypePreservingSubgroup_eq_map {τ : G → α} (hτ : MulAut.IsConjInvariant τ)
    {ε : MulAut G →* ℤˣ} (hε : MulAut.innerAut G ≤ ε.ker) :
    orientedTypePreservingSubgroup τ ε hε =
      (MulAut.orientedTypePreservingSubgroup τ ε).map (MulAut.outAutMk G) := by
  ext q; rcases QuotientGroup.mk_surjective q with ⟨φ, rfl⟩
  rw [mk_mem_orientedTypePreservingSubgroup_iff hτ hε]
  refine ⟨fun ⟨hφ, hεφ⟩ ↦ ⟨φ, ⟨hφ, hεφ⟩, rfl⟩, ?_⟩; rintro ⟨ψ, ⟨hψ, hεψ⟩, heq⟩
  have hprod := (MulAut.orientedTypePreservingSubgroup τ ε).mul_mem ⟨hψ, hεψ⟩
    (MulAut.innerAut_le_orientedTypePreservingSubgroup hτ hε (QuotientGroup.eq.mp heq))
  rwa [mul_inv_cancel_left, MulAut.mem_orientedTypePreservingSubgroup_iff] at hprod

/-- `OutAut.orientedTypePreservingSubgroup τ ε hε` has index at most `2` inside
`OutAut.typePreservingSubgroup τ`. -/
theorem index_orientedTypePreservingSubgroup_le_two (τ : G → α) (ε : MulAut G →* ℤˣ)
    (hε : MulAut.innerAut G ≤ ε.ker) :
    ((orientedTypePreservingSubgroup τ ε hε).subgroupOf (typePreservingSubgroup τ)).index ≤ 2 := by
  rw [orientedTypePreservingSubgroup_def, subgroupOf_inf_ker_eq_ker]
  exact index_ker_le_two_of_intUnits _

/-- When an orientation-reversing type-preserving automorphism exists,
`OutAut.orientedTypePreservingSubgroup τ ε hε` has exact index `2` inside
`OutAut.typePreservingSubgroup τ`. -/
theorem index_orientedTypePreservingSubgroup_eq_two {τ : G → α} (hτ : MulAut.IsConjInvariant τ)
    {ε : MulAut G →* ℤˣ} (hε : MulAut.innerAut G ≤ ε.ker)
    (hrev : ∃ φ ∈ MulAut.typePreservingSubgroup τ, ε φ = -1) :
    ((orientedTypePreservingSubgroup τ ε hε).subgroupOf (typePreservingSubgroup τ)).index = 2 := by
  rw [orientedTypePreservingSubgroup_def, subgroupOf_inf_ker_eq_ker]
  rcases hrev with ⟨φ, hφ, hεφ⟩
  exact index_ker_eq_two_of_intUnits
    ⟨⟨QuotientGroup.mk φ, (mk_mem_typePreservingSubgroup_iff hτ φ).mpr hφ⟩, hεφ⟩

end OutAut

/-! ### 2. `MulAut` and `MulAut.OutAut` actions on generating tuples and stabilizers -/

section GeneratingTuples

variable {G ι : Type*} [Group G]

/-- An `ι`-indexed tuple `s : ι → G` generates `G` if `Subgroup.closure (Set.range s) = ⊤`. -/
def IsGeneratingTuple (s : ι → G) : Prop := Subgroup.closure (Set.range s) = ⊤

@[simp, grind =] theorem isGeneratingTuple_iff (s : ι → G) :
    IsGeneratingTuple s ↔ Subgroup.closure (Set.range s) = ⊤ := Iff.rfl

/-- Post-composing a tuple `s : ι → G` by `φ : MulAut G` preserves `IsGeneratingTuple`. -/
theorem isGeneratingTuple_comp_iff (φ : MulAut G) (s : ι → G) :
    IsGeneratingTuple (φ ∘ s) ↔ IsGeneratingTuple s := by
  have hmap : Subgroup.closure (Set.range (φ ∘ s)) =
      (Subgroup.closure (Set.range s)).map φ.toMonoidHom := by
    rw [MonoidHom.map_closure]; congr 1; ext x; simp
  simp only [isGeneratingTuple_iff, hmap]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Subgroup.map_top_of_surjective φ.toMonoidHom φ.surjective]⟩
  simpa [Subgroup.map_map, Subgroup.map_top_of_surjective φ.symm.toMonoidHom φ.symm.surjective]
    using congrArg (Subgroup.map φ.symm.toMonoidHom) h

/-- Post-composition action of `MulAut G` on `{s : ι → G // MulAut.IsGeneratingTuple s}`. -/
instance instMulActionGeneratingTuple :
    MulAction (MulAut G) {s : ι → G // IsGeneratingTuple s} where
  smul φ s := ⟨φ ∘ s.val, (isGeneratingTuple_comp_iff φ s.val).mpr s.property⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

theorem generatingTuple_smul_def (φ : MulAut G) (s : {t : ι → G // IsGeneratingTuple t}) :
    φ • s = ⟨φ ∘ s.val, (isGeneratingTuple_comp_iff φ s.val).mpr s.property⟩ := rfl

@[simp, grind =] theorem coe_generatingTuple_smul (φ : MulAut G)
    (s : {t : ι → G // IsGeneratingTuple t}) : (φ • s).val = φ ∘ s.val := rfl

/-- Two tuples `s₁, s₂ : ι → G` are simultaneously conjugate if `∃ g, ∀ i, s₂ i = g * s₁ i * g⁻¹`.
-/
def SimultaneouslyConj (s₁ s₂ : ι → G) : Prop := ∃ g : G, ∀ i : ι, s₂ i = g * s₁ i * g⁻¹

@[simp, grind =] theorem simultaneouslyConj_iff (s₁ s₂ : ι → G) :
    SimultaneouslyConj s₁ s₂ ↔ ∃ g : G, ∀ i : ι, s₂ i = g * s₁ i * g⁻¹ := Iff.rfl

/-- `MulAut.SimultaneouslyConj` is reflexive. -/
theorem simultaneouslyConj_refl (s : ι → G) : SimultaneouslyConj s s := ⟨1, fun _ ↦ by simp⟩

/-- `MulAut.SimultaneouslyConj` is symmetric. -/
theorem simultaneouslyConj_symm {s₁ s₂ : ι → G} (h : SimultaneouslyConj s₁ s₂) :
    SimultaneouslyConj s₂ s₁ := by rcases h with ⟨g, hg⟩; exact ⟨g⁻¹, fun i ↦ by rw [hg i]; group⟩

/-- `MulAut.SimultaneouslyConj` is transitive. -/
theorem simultaneouslyConj_trans {s₁ s₂ s₃ : ι → G}
    (h₁₂ : SimultaneouslyConj s₁ s₂) (h₂₃ : SimultaneouslyConj s₂ s₃) :
    SimultaneouslyConj s₁ s₃ := by
  rcases h₁₂ with ⟨g₁, hg₁⟩; rcases h₂₃ with ⟨g₂, hg₂⟩
  exact ⟨g₂ * g₁, fun i ↦ by rw [hg₂ i, hg₁ i]; group⟩

end GeneratingTuples

/-- Setoid on generating tuples `{s : ι → G // IsGeneratingTuple s}` by simultaneous conjugation. -/
def generatingTupleConjSetoid (ι G : Type*) [Group G] :
    Setoid {s : ι → G // IsGeneratingTuple s} where
  r s₁ s₂ := SimultaneouslyConj s₁.val s₂.val
  iseqv := ⟨fun s ↦ simultaneouslyConj_refl s.val, fun h ↦ simultaneouslyConj_symm h,
    fun h₁ h₂ ↦ simultaneouslyConj_trans h₁ h₂⟩

@[simp, grind =] theorem generatingTupleConjSetoid_rel_iff {ι G : Type*} [Group G]
    (s₁ s₂ : {s : ι → G // IsGeneratingTuple s}) :
    (generatingTupleConjSetoid ι G).r s₁ s₂ ↔ SimultaneouslyConj s₁.val s₂.val := Iff.rfl

/-- Simultaneous conjugacy classes of `ι`-indexed generating tuples of `G`. -/
def GeneratingTupleConjClass (ι G : Type*) [Group G] : Type _ :=
  Quotient (generatingTupleConjSetoid ι G)

section GeneratingTupleQuotient

variable {G ι : Type*} [Group G]

namespace GeneratingTupleConjClass

/-- Canonical projection of a generating tuple to its simultaneous conjugacy class. -/
def mk (s : {t : ι → G // IsGeneratingTuple t}) : GeneratingTupleConjClass ι G :=
  Quotient.mk (generatingTupleConjSetoid ι G) s

theorem mk_def (s : {t : ι → G // IsGeneratingTuple t}) :
    mk s = Quotient.mk (generatingTupleConjSetoid ι G) s := rfl

/-- `MulAut.GeneratingTupleConjClass.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (@mk G ι _) := Quotient.mk_surjective

@[simp, grind =] theorem mk_eq_mk_iff {s₁ s₂ : {t : ι → G // IsGeneratingTuple t}} :
    mk s₁ = mk s₂ ↔ SimultaneouslyConj s₁.val s₂.val := Quotient.eq

end GeneratingTupleConjClass

/-- Descended action of `MulAut.OutAut G` on simultaneous conjugacy classes of generating tuples. -/
instance instMulActionOutAutGeneratingTupleConjClass :
    MulAction (MulAut.OutAut G) (GeneratingTupleConjClass ι G) where
  smul := Quotient.lift₂ (fun (φ : MulAut G) s ↦ GeneratingTupleConjClass.mk (φ • s))
    fun φ₁ s₁ φ₂ s₂ hφ hs ↦ by
      rcases MulAut.outAutMk_eq_iff.mp (Quotient.sound hφ) with ⟨g, hg⟩
      rcases hs with ⟨h, hh⟩
      refine GeneratingTupleConjClass.mk_eq_mk_iff.mpr ⟨g * φ₁ h, fun i ↦ ?_⟩
      change φ₂ (s₂.val i) = (g * φ₁ h) * φ₁ (s₁.val i) * (g * φ₁ h)⁻¹
      rw [hg (s₂.val i), hh i, map_mul, map_mul, map_inv]; group
  one_smul c := by
    rcases GeneratingTupleConjClass.mk_surjective c with ⟨s, rfl⟩
    exact congrArg GeneratingTupleConjClass.mk (one_smul (MulAut G) s)
  mul_smul q₁ q₂ c := by
    rcases QuotientGroup.mk_surjective q₁ with ⟨_, rfl⟩
    rcases QuotientGroup.mk_surjective q₂ with ⟨_, rfl⟩
    rcases GeneratingTupleConjClass.mk_surjective c with ⟨_, rfl⟩; rfl

@[simp, grind =] theorem outAut_mk_smul_mk (φ : MulAut G) (s : {t : ι → G // IsGeneratingTuple t}) :
    (QuotientGroup.mk φ : MulAut.OutAut G) • GeneratingTupleConjClass.mk s =
      GeneratingTupleConjClass.mk (φ • s) := rfl

/-- Two automorphisms agreeing on a generating tuple `s : ι → G` are equal. -/
theorem eq_of_comp_eq_of_isGeneratingTuple {φ ψ : MulAut G} {s : ι → G}
    (hs : IsGeneratingTuple s) (h : φ ∘ s = ψ ∘ s) : φ = ψ := by
  have htop : (⊤ : Subgroup G) ≤ MonoidHom.eqLocus φ.toMonoidHom ψ.toMonoidHom := by
    rw [← hs, Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact congrFun h i
  exact MulEquiv.ext fun x ↦ htop (Subgroup.mem_top x)

/-- An automorphism fixes a generating tuple `s : ι → G` pointwise iff it is the identity. -/
theorem eq_one_iff_comp_eq_of_isGeneratingTuple {φ : MulAut G} {s : ι → G}
    (hs : IsGeneratingTuple s) : φ = 1 ↔ φ ∘ s = s :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ eq_of_comp_eq_of_isGeneratingTuple hs h⟩

/-- The outer action on `GeneratingTupleConjClass ι G` is free: `[φ] • [s] = [s]` iff `φ` is inner.
-/
theorem outAut_mk_smul_mk_eq_self_iff (φ : MulAut G) (s : {t : ι → G // IsGeneratingTuple t}) :
    (QuotientGroup.mk φ : MulAut.OutAut G) • GeneratingTupleConjClass.mk s =
        GeneratingTupleConjClass.mk s ↔
      φ ∈ MulAut.innerAut G := by
  rw [outAut_mk_smul_mk, GeneratingTupleConjClass.mk_eq_mk_iff, simultaneouslyConj_iff,
    MulAut.mem_innerAut_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, eq_of_comp_eq_of_isGeneratingTuple s.property (funext fun i ↦ ?_)⟩,
    fun ⟨g, hg⟩ ↦ hg ▸ ⟨g⁻¹, fun i ↦ by change s.val i =
        g⁻¹ * (g * s.val i * g⁻¹) * (g⁻¹)⁻¹; group⟩⟩
  have hi : s.val i = g * φ (s.val i) * g⁻¹ := hg i
  change g⁻¹ * s.val i * (g⁻¹)⁻¹ = φ (s.val i)
  calc
    g⁻¹ * s.val i * (g⁻¹)⁻¹ = g⁻¹ * (g * φ (s.val i) * g⁻¹) * (g⁻¹)⁻¹ := by rw [← hi]
    _ = φ (s.val i) := by group

/-- Subgroup of `MulAut G` stabilizing the range of a tuple `s : ι → G` setwise. -/
def tupleRangeStabilizer (s : ι → G) : Subgroup (MulAut G) where
  carrier := {φ : MulAut G | Set.range (φ ∘ s) = Set.range s}
  one_mem' := by simp
  mul_mem' {φ ψ} hφ hψ := by
    change Set.range (φ ∘ (ψ ∘ s)) = Set.range s
    rw [Set.range_comp, hψ, ← Set.range_comp, hφ]
  inv_mem' {φ} hφ := by
    change Set.range (φ.symm ∘ s) = Set.range s
    nth_rw 1 [Set.range_comp, ← hφ, Set.range_comp, ← Set.image_comp]
    rw [show (⇑φ.symm ∘ ⇑φ) = id from funext φ.symm_apply_apply, Set.image_id]

theorem tupleRangeStabilizer_def (s : ι → G) :
    (tupleRangeStabilizer s : Set (MulAut G)) = {φ : MulAut G | Set.range (φ ∘ s) = Set.range s} :=
  rfl

@[simp, grind =] theorem mem_tupleRangeStabilizer_iff {s : ι → G} {φ : MulAut G} :
    φ ∈ tupleRangeStabilizer s ↔ Set.range (φ ∘ s) = Set.range s := Iff.rfl

/-- Every `φ ∈ tupleRangeStabilizer s` maps each generator `s i` to some `s j`. -/
theorem exists_index_of_mem_tupleRangeStabilizer {s : ι → G} {φ : MulAut G}
    (hφ : φ ∈ tupleRangeStabilizer s) (i : ι) : ∃ j : ι, s j = φ (s i) := by
  have : φ (s i) ∈ Set.range s := by rw [← mem_tupleRangeStabilizer_iff.mp hφ]; exact ⟨i, rfl⟩
  exact this

/-- For an injective tuple `s : ι → G`, every `φ ∈ tupleRangeStabilizer s` induces a permutation of
`ι` satisfying `s (σ i) = φ (s i)`. -/
noncomputable def tupleRangeStabilizerToPerm (s : ι → G) (hinj : Function.Injective s) :
    tupleRangeStabilizer s →* Equiv.Perm ι where
  toFun φ :=
    have hfwd (i : ι) := exists_index_of_mem_tupleRangeStabilizer φ.property i
    have hbwd (i : ι) :=
      exists_index_of_mem_tupleRangeStabilizer ((tupleRangeStabilizer s).inv_mem φ.property) i
    { toFun := fun i ↦ (hfwd i).choose
      invFun := fun i ↦ (hbwd i).choose
      left_inv := fun i ↦ hinj <| by
        rw [(hbwd _).choose_spec, (hfwd i).choose_spec]; exact φ.val.symm_apply_apply (s i)
      right_inv := fun i ↦ hinj <| by
        rw [(hfwd _).choose_spec, (hbwd i).choose_spec]; exact φ.val.apply_symm_apply (s i) }
  map_one' := by
    ext i; apply hinj
    exact (exists_index_of_mem_tupleRangeStabilizer (tupleRangeStabilizer s).one_mem i).choose_spec
  map_mul' φ ψ := by
    ext i; apply hinj
    have hmul := exists_index_of_mem_tupleRangeStabilizer (φ * ψ).property i
    have hψ := exists_index_of_mem_tupleRangeStabilizer ψ.property i
    have hφ := exists_index_of_mem_tupleRangeStabilizer φ.property hψ.choose
    change s hmul.choose = s hφ.choose; rw [hmul.choose_spec, hφ.choose_spec, hψ.choose_spec]; rfl

/-- Evaluating `s` at `tupleRangeStabilizerToPerm s hinj φ i` recovers `φ (s i)`. -/
theorem apply_tupleRangeStabilizerToPerm (s : ι → G) (hinj : Function.Injective s)
    (φ : tupleRangeStabilizer s) (i : ι) :
    s (tupleRangeStabilizerToPerm s hinj φ i) = φ.val (s i) :=
  (exists_index_of_mem_tupleRangeStabilizer φ.property i).choose_spec

/-- For an injective generating tuple `s : ι → G`, `tupleRangeStabilizerToPerm s hinj` is
injective. -/
theorem tupleRangeStabilizerToPerm_injective {s : ι → G} (hs : IsGeneratingTuple s)
    (hinj : Function.Injective s) : Function.Injective (tupleRangeStabilizerToPerm s hinj) := by
  intro φ ψ h; apply Subtype.ext; apply eq_of_comp_eq_of_isGeneratingTuple hs; funext i
  rw [Function.comp_apply, Function.comp_apply, ← apply_tupleRangeStabilizerToPerm s hinj φ i,
    ← apply_tupleRangeStabilizerToPerm s hinj ψ i, h]

/-- For a finite injective generating tuple `s : ι → G`, `MulAut.tupleRangeStabilizer s` is finite.
-/
theorem finite_tupleRangeStabilizer {s : ι → G} [Finite ι] (hs : IsGeneratingTuple s)
    (hinj : Function.Injective s) : Finite (tupleRangeStabilizer s) :=
  Finite.of_injective _ (tupleRangeStabilizerToPerm_injective hs hinj)

/-- Positive non-vacuity witness for `MulAut.IsGeneratingTuple` on `Multiplicative ℤ`. -/
theorem exists_nontrivial_isGeneratingTuple :
    ∃ s : Fin 1 → Multiplicative ℤ, IsGeneratingTuple s := by
  refine ⟨fun _ ↦ Multiplicative.ofAdd (1 : ℤ), eq_top_iff.mpr fun x _ ↦ ?_⟩
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure (Set.range fun _ : Fin 1 ↦
      Multiplicative.ofAdd (1 : ℤ)) := Subgroup.subset_closure ⟨0, rfl⟩
  rw [← (by simp [← ofAdd_zsmul] : (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd x) = x)]
  exact Subgroup.zpow_mem _ h1 _

/-- Negative non-tautology witness for `MulAut.IsGeneratingTuple` on `Multiplicative ℤ`. -/
theorem exists_nontrivial_not_isGeneratingTuple :
    ∃ s : Fin 1 → Multiplicative ℤ, ¬ IsGeneratingTuple s := by
  refine ⟨fun _ ↦ (1 : Multiplicative ℤ), fun h ↦ ?_⟩
  have hcl : Subgroup.closure (Set.range fun _ : Fin 1 ↦ (1 : Multiplicative ℤ)) = ⊥ := by
    rw [eq_bot_iff, Subgroup.closure_le]; rintro _ ⟨_, rfl⟩; exact Subgroup.one_mem ⊥
  rw [isGeneratingTuple_iff, hcl] at h
  exact (by decide : (1 : ℤ) ≠ 0) (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top _))

/-- Positive non-vacuity witness for `MulAut.SimultaneouslyConj` on `Equiv.Perm (Fin 3)`. -/
theorem exists_nontrivial_simultaneouslyConj :
    ∃ s₁ s₂ : Fin 1 → Equiv.Perm (Fin 3), s₁ ≠ s₂ ∧ SimultaneouslyConj s₁ s₂ :=
  ⟨fun _ ↦ Equiv.swap 1 2, fun _ ↦ Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹,
    fun h ↦ (by decide : Equiv.swap (1 : Fin 3) 2 ≠
      Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹) (congrFun h 0),
    ⟨Equiv.swap 0 1, fun _ ↦ rfl⟩⟩

/-- Negative non-tautology witness for `MulAut.SimultaneouslyConj` on `Multiplicative ℤ`. -/
theorem exists_nontrivial_not_simultaneouslyConj :
    ∃ s₁ s₂ : Fin 1 → Multiplicative ℤ, ¬ SimultaneouslyConj s₁ s₂ := by
  refine ⟨fun _ ↦ Multiplicative.ofAdd (1 : ℤ), fun _ ↦ Multiplicative.ofAdd (-1 : ℤ), ?_⟩
  rintro ⟨g, hg⟩; have h0 := hg 0; simp only [mul_inv_cancel_comm] at h0
  exact (by decide : (-1 : ℤ) ≠ 1) h0

end GeneratingTupleQuotient

end MulAut

/-! ### 3. Characteristic core and finite cosets of non-stabilizing automorphisms -/

namespace Subgroup

section CharacteristicCore

variable {G : Type*} [Group G]

/-- The characteristic core of `H ≤ G`, defined as `⨅ φ : MulAut G, H.map φ.toMonoidHom`. -/
def characteristicCore (H : Subgroup G) : Subgroup G := ⨅ φ : MulAut G, H.map φ.toMonoidHom

theorem characteristicCore_def (H : Subgroup G) :
    H.characteristicCore = ⨅ φ : MulAut G, H.map φ.toMonoidHom := rfl

@[simp, grind =] theorem mem_characteristicCore_iff {H : Subgroup G} {x : G} :
    x ∈ H.characteristicCore ↔ ∀ φ : MulAut G, φ x ∈ H := by
  rw [characteristicCore_def, Subgroup.mem_iInf]
  refine ⟨fun h φ ↦ ?_, fun h φ ↦ ⟨φ.symm x, h φ.symm, φ.apply_symm_apply x⟩⟩
  rcases h φ.symm with ⟨y, hy, hyx⟩
  exact ((by rw [← hyx]; exact φ.apply_symm_apply y : φ x = y)) ▸ hy

/-- `H.characteristicCore` is contained in `H`. -/
theorem characteristicCore_le (H : Subgroup G) : H.characteristicCore ≤ H :=
  fun _ hx ↦ mem_characteristicCore_iff.mp hx 1

/-- `H.characteristicCore` is a characteristic subgroup of `G`. -/
instance instCharacteristicCharacteristicCore (H : Subgroup G) :
    H.characteristicCore.Characteristic :=
  Subgroup.characteristic_iff_le_comap.mpr fun ψ _ hx ↦
    mem_characteristicCore_iff.mpr fun φ ↦ mem_characteristicCore_iff.mp hx (φ * ψ)

/-- `H.characteristicCore` is the largest characteristic subgroup of `G` contained in `H`. -/
theorem characteristic_le_characteristicCore {H K : Subgroup G} [hK : K.Characteristic] :
    K ≤ H.characteristicCore ↔ K ≤ H :=
  ⟨fun h ↦ h.trans H.characteristicCore_le, fun h _ hx ↦
    mem_characteristicCore_iff.mpr fun φ ↦ h (Subgroup.characteristic_iff_le_comap.mp hK φ hx)⟩

@[simp] theorem characteristicCore_eq_self (H : Subgroup G) [H.Characteristic] :
    H.characteristicCore = H :=
  le_antisymm H.characteristicCore_le (characteristic_le_characteristicCore.mpr le_rfl)

/-- `H.characteristicCore` is contained in `H.normalCore`. -/
theorem characteristicCore_le_normalCore (H : Subgroup G) : H.characteristicCore ≤ H.normalCore :=
  Subgroup.normal_le_normalCore.mpr H.characteristicCore_le

/-- Under `Group.HasFiniteSubgroupGrowth G` (including all `[Group.FG G]`), the `MulAut G`-orbit of
any finite-index subgroup `H` is finite. -/
theorem finite_autOrbit [Group.HasFiniteSubgroupGrowth G] (H : Subgroup G) [H.FiniteIndex] :
    (Set.range fun φ : MulAut G ↦ H.map φ.toMonoidHom).Finite := by
  refine (Group.HasFiniteSubgroupGrowth.finite_subgroupsOfIndex (G := G)
    H.index_ne_zero).subset ?_
  rintro _ ⟨φ, rfl⟩; rw [Group.mem_subgroupsOfIndex_iff]; exact Subgroup.index_map_equiv H φ

/-- Under `Group.HasFiniteSubgroupGrowth G` (including all `[Group.FG G]`), the characteristic core
of any finite-index subgroup `H ≤ G` has finite index. -/
instance instFiniteIndexCharacteristicCore [Group.HasFiniteSubgroupGrowth G]
    (H : Subgroup G) [H.FiniteIndex] : H.characteristicCore.FiniteIndex := by
  classical
  have horb := finite_autOrbit H
  have heq : H.characteristicCore = ⨅ K ∈ horb.toFinset, K := by
    rw [characteristicCore_def]
    refine le_antisymm (le_iInf₂ fun K hK ↦ ?_)
      (le_iInf fun φ ↦ iInf₂_le (H.map φ.toMonoidHom) (horb.mem_toFinset.mpr ⟨φ, rfl⟩))
    rcases horb.mem_toFinset.mp hK with ⟨φ, rfl⟩; exact iInf_le _ φ
  rw [heq]; refine Subgroup.finiteIndex_iInf' id fun K hK ↦ ?_
  rcases horb.mem_toFinset.mp hK with ⟨φ, rfl⟩
  exact Subgroup.FiniteIndex.map_of_surjective H φ.surjective

end CharacteristicCore

end Subgroup

namespace MulAut

section SubgroupStabilizer

variable {G : Type*} [Group G]

/-- Subgroup of `MulAut G` stabilizing `H ≤ G` setwise (`H.map φ.toMonoidHom = H`). -/
def subgroupStabilizer (H : Subgroup G) : Subgroup (MulAut G) where
  carrier := {φ : MulAut G | H.map φ.toMonoidHom = H}
  one_mem' := by ext x; simp
  mul_mem' {φ ψ} hφ hψ := by
    change H.map (φ.toMonoidHom.comp ψ.toMonoidHom) = H; rw [← Subgroup.map_map, hψ, hφ]
  inv_mem' {φ} hφ := by
    change H.map φ.symm.toMonoidHom = H; nth_rw 1 [← hφ]; ext x; simp

theorem subgroupStabilizer_def (H : Subgroup G) :
    (subgroupStabilizer H : Set (MulAut G)) = {φ : MulAut G | H.map φ.toMonoidHom = H} := rfl

@[simp, grind =] theorem mem_subgroupStabilizer_iff {H : Subgroup G} {φ : MulAut G} :
    φ ∈ subgroupStabilizer H ↔ H.map φ.toMonoidHom = H := Iff.rfl

/-- Every element of `H` is mapped into `H` by any `φ ∈ MulAut.subgroupStabilizer H`. -/
theorem mem_of_mem_subgroupStabilizer {H : Subgroup G} {φ : MulAut G}
    (hφ : φ ∈ subgroupStabilizer H) {x : G} (hx : x ∈ H) : φ x ∈ H := by
  rw [← mem_subgroupStabilizer_iff.mp hφ]; exact ⟨x, hx, rfl⟩

/-- For a characteristic subgroup `H`, every automorphism stabilizes `H`. -/
theorem subgroupStabilizer_eq_top_of_characteristic (H : Subgroup G) [H.Characteristic] :
    subgroupStabilizer H = ⊤ :=
  eq_top_iff.mpr fun φ _ ↦ Subgroup.characteristic_iff_map_eq.mp inferInstance φ

/-- Restriction homomorphism `MulAut.subgroupStabilizer H →* MulAut H`. -/
def restrictToSubgroup (H : Subgroup G) : subgroupStabilizer H →* MulAut H where
  toFun φ :=
    { toFun := fun x ↦ ⟨φ.val x.val, mem_of_mem_subgroupStabilizer φ.property x.property⟩
      invFun := fun x ↦
        ⟨φ.val.symm x.val, mem_of_mem_subgroupStabilizer
            ((subgroupStabilizer H).inv_mem φ.property) x.property⟩
      left_inv := fun x ↦ Subtype.ext (φ.val.symm_apply_apply x.val)
      right_inv := fun x ↦ Subtype.ext (φ.val.apply_symm_apply x.val)
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ.val x.val y.val) }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp, grind =] theorem coe_restrictToSubgroup_apply (H : Subgroup G) (φ : subgroupStabilizer H)
    (x : H) : (restrictToSubgroup H φ x : G) = φ.val x.val := rfl

@[simp, grind =] theorem coe_restrictToSubgroup_symm_apply (H : Subgroup G)
    (φ : subgroupStabilizer H) (x : H) : ((restrictToSubgroup H φ).symm x : G) =
        φ.val.symm x.val := rfl

/-- Under `Group.HasFiniteSubgroupGrowth G` (including `[Group.FG G]`), `subgroupStabilizer H` has
finite index in `MulAut G` for any finite-index subgroup `H ≤ G`. -/
instance instFiniteIndexSubgroupStabilizer [Group.HasFiniteSubgroupGrowth G]
    (H : Subgroup G) [H.FiniteIndex] : (subgroupStabilizer H).FiniteIndex := by
  have horb := Subgroup.finite_autOrbit H
  have : Finite ↥(Set.range fun φ : MulAut G ↦ H.map φ.toMonoidHom) := horb.to_subtype
  let f : MulAut G ⧸ subgroupStabilizer H →
      ↥(Set.range fun φ : MulAut G ↦ H.map φ.toMonoidHom) :=
    Quotient.lift (fun φ : MulAut G ↦ ⟨H.map φ.toMonoidHom, ⟨φ, rfl⟩⟩) fun φ₁ φ₂ h ↦ by
      have hm : H.map (φ₁⁻¹ * φ₂).toMonoidHom = H := QuotientGroup.leftRel_apply.mp h
      have hstep : H.map φ₂.toMonoidHom = (H.map (φ₁⁻¹ * φ₂).toMonoidHom).map φ₁.toMonoidHom := by
        rw [Subgroup.map_map]; ext x; simp
      exact Subtype.ext (by dsimp only; rw [hstep, hm])
  have hfinj : Function.Injective f := by
    intro q₁ q₂ h
    rcases QuotientGroup.mk_surjective q₁ with ⟨φ₁, rfl⟩
    rcases QuotientGroup.mk_surjective q₂ with ⟨φ₂, rfl⟩
    have heq : H.map φ₁.toMonoidHom = H.map φ₂.toMonoidHom := congrArg Subtype.val h
    rw [QuotientGroup.eq, mem_subgroupStabilizer_iff]
    change H.map (φ₁.symm.toMonoidHom.comp φ₂.toMonoidHom) = H
    rw [← Subgroup.map_map, ← heq, Subgroup.map_map]; ext x; simp
  have : Finite (MulAut G ⧸ subgroupStabilizer H) := Finite.of_injective f hfinj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Under `Group.HasFiniteSubgroupGrowth G`, `MulAut G ⧸ subgroupStabilizer H` is finite for any
finite-index subgroup `H ≤ G`. -/
theorem finite_quotient_subgroupStabilizer [Group.HasFiniteSubgroupGrowth G]
    (H : Subgroup G) [H.FiniteIndex] : Finite (MulAut G ⧸ subgroupStabilizer H) := inferInstance

/-- For any `ρ : Γ →* MulAut G` and finite-index subgroup `H ≤ G` of a group with finite subgroup
growth, the coset space `Γ ⧸ (MulAut.subgroupStabilizer H).comap ρ` is finite. -/
theorem finite_quotient_comap_subgroupStabilizer {Γ : Type*} [Group Γ]
    [Group.HasFiniteSubgroupGrowth G] (H : Subgroup G) [H.FiniteIndex] (ρ : Γ →* MulAut G) :
    Finite (Γ ⧸ (subgroupStabilizer H).comap ρ) := inferInstance

end SubgroupStabilizer

end MulAut

/-! ### 4. Unique extension of subgroup automorphisms and sharpness counterexample -/

section UniqueExtension

variable {G : Type*} [Group G]

/-- **Normal centralizer rigidity**: if `N ◁ G` has trivial centralizer `C_G(N) = ⊥`, then any
automorphism of `G` fixing `N` pointwise is the identity. -/
theorem MulAut.eq_one_of_normal_centralizer_eq_bot {N : Subgroup G} [hN : N.Normal]
    (hC : Subgroup.centralizer (N : Set G) = ⊥) {α : MulAut G} (hfix : ∀ n ∈ N, α n = n) :
    α = 1 := by
  ext g
  have hmem : g⁻¹ * α g ∈ Subgroup.centralizer (N : Set G) := by
    rw [Subgroup.mem_centralizer_iff]; intro n hn
    have h1 := hfix (g * n * g⁻¹) (hN.conj_mem n hn g)
    rw [map_mul, map_mul, map_inv, hfix n hn] at h1
    calc
      n * (g⁻¹ * α g) = g⁻¹ * (g * n * g⁻¹) * α g := by group
      _ = g⁻¹ * (α g * n * (α g)⁻¹) * α g := by rw [← h1]
      _ = g⁻¹ * α g * n := by group
  rw [hC, Subgroup.mem_bot] at hmem; exact (eq_of_inv_mul_eq_one hmem).symm

/-- Two automorphisms agreeing on a normal subgroup `N ◁ G` with trivial centralizer are equal. -/
theorem MulAut.eq_of_eq_on_of_normal_centralizer_eq_bot {N : Subgroup G} [N.Normal]
    (hC : Subgroup.centralizer (N : Set G) = ⊥) {α₁ α₂ : MulAut G}
    (h : ∀ n ∈ N, α₁ n = α₂ n) : α₁ = α₂ :=
  inv_mul_eq_one.mp <| MulAut.eq_one_of_normal_centralizer_eq_bot hC fun n hn ↦ by
    change α₁.symm (α₂ n) = n; rw [← h n hn, α₁.symm_apply_apply]

/-- For `N ◁ G` with trivial centralizer `C_G(N) = ⊥`, `MulAut.restrictToSubgroup N` is injective.
-/
theorem MulAut.restrictToSubgroup_injective_of_normal_centralizer_eq_bot {N : Subgroup G}
    [N.Normal] (hC : Subgroup.centralizer (N : Set G) = ⊥) :
    Function.Injective (MulAut.restrictToSubgroup N) := fun _ _ h ↦ Subtype.ext <|
  MulAut.eq_of_eq_on_of_normal_centralizer_eq_bot hC fun n hn ↦
    congrArg Subtype.val (MulEquiv.congr_fun h ⟨n, hn⟩)

/-- **Maclachlan–Friedrich cyclic-centralizer criterion**: if every nontrivial element of `G` has
cyclic centralizer, then every non-cyclic subgroup `N ≤ G` has trivial centralizer `C_G(N) = ⊥`. -/
theorem Subgroup.centralizer_eq_bot_of_not_isCyclic
    (hcyc : ∀ x : G, x ≠ 1 → IsCyclic (Subgroup.centralizer ({x} : Set G)))
    {N : Subgroup G} (hN : ¬ IsCyclic N) : Subgroup.centralizer (N : Set G) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; intro z hz; by_contra hz1
  have hle : N ≤ Subgroup.centralizer ({z} : Set G) := fun n hn ↦
    Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp hz n hn)
  have : IsCyclic (Subgroup.centralizer ({z} : Set G)) := hcyc z hz1
  have : IsCyclic (N.subgroupOf (Subgroup.centralizer ({z} : Set G))) := inferInstance
  exact hN (isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hle).surjective)

/-- If every nontrivial element of `G` has cyclic centralizer and `S.characteristicCore` is
non-cyclic, then any two automorphisms of `G` agreeing on `S` are equal. -/
theorem MulAut.eq_of_eq_on_of_not_isCyclic_characteristicCore
    (hcyc : ∀ x : G, x ≠ 1 → IsCyclic (Subgroup.centralizer ({x} : Set G)))
    {S : Subgroup G} (hS : ¬ IsCyclic S.characteristicCore) {α₁ α₂ : MulAut G}
    (h : ∀ s ∈ S, α₁ s = α₂ s) : α₁ = α₂ :=
  MulAut.eq_of_eq_on_of_normal_centralizer_eq_bot
    (Subgroup.centralizer_eq_bot_of_not_isCyclic hcyc hS)
    fun n hn ↦ h n (S.characteristicCore_le hn)

/-- If every nontrivial element of `G` has cyclic centralizer and `S.characteristicCore` is
non-cyclic, then `MulAut.restrictToSubgroup S` is injective. -/
theorem MulAut.restrictToSubgroup_injective_of_not_isCyclic_characteristicCore
    (hcyc : ∀ x : G, x ≠ 1 → IsCyclic (Subgroup.centralizer ({x} : Set G)))
    {S : Subgroup G} (hS : ¬ IsCyclic S.characteristicCore) :
    Function.Injective (MulAut.restrictToSubgroup S) := fun _ _ h ↦ Subtype.ext <|
  MulAut.eq_of_eq_on_of_not_isCyclic_characteristicCore hcyc hS fun s hs ↦
    congrArg Subtype.val (MulEquiv.congr_fun h ⟨s, hs⟩)

/-- **Unique extension from finite-index subgroups**: in a group `G` with finite subgroup growth
(e.g. `[Group.FG G]`), cyclic centralizers of nontrivial elements, and no cyclic finite-index
subgroups, any two automorphisms agreeing on a finite-index subgroup `S ≤ G` are equal. -/
theorem MulAut.eq_of_eq_on_of_finiteIndex [Group.HasFiniteSubgroupGrowth G]
    (hcyc : ∀ x : G, x ≠ 1 → IsCyclic (Subgroup.centralizer ({x} : Set G)))
    (hno : ∀ H : Subgroup G, H.FiniteIndex → ¬ IsCyclic H)
    {S : Subgroup G} [S.FiniteIndex] {α₁ α₂ : MulAut G} (h : ∀ s ∈ S, α₁ s = α₂ s) :
    α₁ = α₂ :=
  MulAut.eq_of_eq_on_of_not_isCyclic_characteristicCore hcyc
    (hno S.characteristicCore inferInstance) h

/-- Under the hypotheses of `MulAut.eq_of_eq_on_of_finiteIndex`, `MulAut.restrictToSubgroup S` is
injective. -/
theorem MulAut.restrictToSubgroup_injective_of_finiteIndex [Group.HasFiniteSubgroupGrowth G]
    (hcyc : ∀ x : G, x ≠ 1 → IsCyclic (Subgroup.centralizer ({x} : Set G)))
    (hno : ∀ H : Subgroup G, H.FiniteIndex → ¬ IsCyclic H) (S : Subgroup G) [S.FiniteIndex] :
    Function.Injective (MulAut.restrictToSubgroup S) :=
  MulAut.restrictToSubgroup_injective_of_not_isCyclic_characteristicCore hcyc
    (hno S.characteristicCore inferInstance)

/-- Automorphism of `FreeGroup (Fin 3)` fixing `FreeGroup.of 0`, `FreeGroup.of 1` and inverting
`FreeGroup.of 2`. -/
def MulAut.freeGroupFinThreeInvolution : MulAut (FreeGroup (Fin 3)) :=
  let f : Fin 3 → FreeGroup (Fin 3) := fun i ↦
    if i = 2 then (FreeGroup.of 2)⁻¹ else FreeGroup.of i
  have hinv : (FreeGroup.lift f).comp (FreeGroup.lift f) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp [f]
  { toFun := FreeGroup.lift f
    invFun := FreeGroup.lift f
    left_inv := fun x ↦ DFunLike.congr_fun hinv x
    right_inv := fun x ↦ DFunLike.congr_fun hinv x
    map_mul' := (FreeGroup.lift f).map_mul }

@[simp, grind =] theorem MulAut.freeGroupFinThreeInvolution_of (i : Fin 3) :
    MulAut.freeGroupFinThreeInvolution (FreeGroup.of i) =
      if i = 2 then (FreeGroup.of 2)⁻¹ else FreeGroup.of i := by
  simp [MulAut.freeGroupFinThreeInvolution]

/-- **Sharpness counterexample**: on `FreeGroup (Fin 3)`, every nontrivial element has cyclic
centralizer, yet the non-cyclic rank-2 subgroup `N = ⟨of 0, of 1⟩` (with `C(N) = ⊥`, neither normal
nor finite-index) is fixed pointwise by `MulAut.freeGroupFinThreeInvolution ≠ 1`. -/
theorem MulAut.exists_ne_one_fixing_noncyclic_subgroup_freeGroup_fin_three :
    (∀ x : FreeGroup (Fin 3), x ≠ 1 → IsCyclic (Subgroup.centralizer ({x} : Set _))) ∧
      ∃ (N : Subgroup (FreeGroup (Fin 3))) (α : MulAut (FreeGroup (Fin 3))),
        ¬ IsCyclic N ∧ Subgroup.centralizer (N : Set (FreeGroup (Fin 3))) = ⊥ ∧
          (∀ x ∈ N, α x = x) ∧ α ≠ 1 := by
  have hcyc : ∀ x : FreeGroup (Fin 3), x ≠ 1 → IsCyclic (Subgroup.centralizer ({x} : Set _)) :=
    fun _ hx ↦ IsFreeGroup.isCyclic_centralizer hx
  let N : Subgroup (FreeGroup (Fin 3)) :=
    Subgroup.closure ({FreeGroup.of (0 : Fin 3), FreeGroup.of (1 : Fin 3)} : Set _)
  have hN : ¬ IsCyclic N := by
    intro hNcyc
    have h0 : FreeGroup.of (0 : Fin 3) ∈ N := Subgroup.subset_closure (by simp)
    have h1 : FreeGroup.of (1 : Fin 3) ∈ N := Subgroup.subset_closure (by simp)
    have hcomm : FreeGroup.of (0 : Fin 3) * FreeGroup.of 1 = FreeGroup.of 1 * FreeGroup.of 0 :=
      congrArg Subtype.val (IsCyclic.commGroup.mul_comm ⟨FreeGroup.of 0, h0⟩ ⟨FreeGroup.of 1, h1⟩)
    let π : FreeGroup (Fin 3) →* Equiv.Perm (Fin 3) :=
      FreeGroup.lift ![Equiv.swap 0 1, Equiv.swap 1 2, 1]
    have hπ := congrArg π hcomm; simp only [π, map_mul, FreeGroup.lift_apply_of] at hπ
    exact (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
      Equiv.swap 1 2 * Equiv.swap 0 1) hπ
  have hfix : ∀ x ∈ N, MulAut.freeGroupFinThreeInvolution x = x := by
    have hle : N ≤ MonoidHom.eqLocus MulAut.freeGroupFinThreeInvolution.toMonoidHom
        (MonoidHom.id _) := by
      rw [Subgroup.closure_le]; rintro _ (rfl | rfl)
      · change MulAut.freeGroupFinThreeInvolution (FreeGroup.of 0) = FreeGroup.of 0; simp
      · change MulAut.freeGroupFinThreeInvolution (FreeGroup.of 1) = FreeGroup.of 1; simp
    exact fun x hx ↦ hle hx
  have hne : MulAut.freeGroupFinThreeInvolution ≠ 1 := by
    intro h1
    have h2 : MulAut.freeGroupFinThreeInvolution (FreeGroup.of (2 : Fin 3)) = FreeGroup.of 2 :=
      MulEquiv.congr_fun h1 (FreeGroup.of 2)
    rw [MulAut.freeGroupFinThreeInvolution_of] at h2; simp only [↓reduceIte] at h2
    let ψ : FreeGroup (Fin 3) →* Multiplicative ℤ :=
      FreeGroup.lift ![1, 1, Multiplicative.ofAdd (1 : ℤ)]
    have hψ := congrArg ψ h2; simp only [ψ, map_inv, FreeGroup.lift_apply_of] at hψ
    exact (by decide : (-1 : ℤ) ≠ 1) hψ
  exact ⟨hcyc, N, MulAut.freeGroupFinThreeInvolution, hN,
    Subgroup.centralizer_eq_bot_of_not_isCyclic hcyc hN, hfix, hne⟩

end UniqueExtension

/-! ### 5. Normalizer outer embedding -/

namespace Subgroup

section NormalizerOuterEmbedding

variable {G : Type*} [Group G]

/-- When `H ≤ G` has trivial centralizer `C_G(H) = ⊥`, `H.normalizerMonoidHom` is injective. -/
theorem normalizerMonoidHom_injective_of_centralizer_eq_bot (H : Subgroup G)
    (hC : Subgroup.centralizer (H : Set G) = ⊥) : Function.Injective H.normalizerMonoidHom := by
  rw [← MonoidHom.ker_eq_bot_iff, H.normalizerMonoidHom_ker, hC, Subgroup.bot_subgroupOf]

/-- Under `H.normalizerMonoidHom`, `H.subgroupOf (normalizer H)` maps onto `MulAut.innerAut H`. -/
theorem map_subgroupOf_normalizerMonoidHom (H : Subgroup G) :
    (H.subgroupOf (normalizer (H : Set G))).map H.normalizerMonoidHom = MulAut.innerAut H := by
  ext φ; rw [Subgroup.mem_map, MulAut.mem_innerAut_iff]
  refine ⟨fun ⟨n, hn, hφ⟩ ↦ ⟨⟨n.val, hn⟩, hφ ▸ by ext; rfl⟩,
    fun ⟨h, hφ⟩ ↦ ⟨⟨h.val, Subgroup.le_normalizer h.property⟩, h.property, hφ ▸ by ext; rfl⟩⟩

/-- `H.subgroupOf (normalizer H)` lies in the kernel of
`(MulAut.outAutMk H).comp H.normalizerMonoidHom`. -/
theorem subgroupOf_normalizer_le_ker_outAutMk_comp (H : Subgroup G) :
    H.subgroupOf (normalizer (H : Set G)) ≤
      ((MulAut.outAutMk H).comp H.normalizerMonoidHom).ker := fun n hn ↦ by
  change H.normalizerMonoidHom n ∈ (MulAut.outAutMk H).ker
  rw [MulAut.ker_outAutMk, ← map_subgroupOf_normalizerMonoidHom H]; exact ⟨n, hn, rfl⟩

/-- Descended outer homomorphism `N_G(H) / H →* MulAut.OutAut H` induced by
`Subgroup.normalizerMonoidHom`. -/
def normalizerOutAutHom (H : Subgroup G) :
    normalizer (H : Set G) ⧸ (H.subgroupOf (normalizer (H : Set G))) →* MulAut.OutAut H :=
  QuotientGroup.lift (H.subgroupOf (normalizer (H : Set G)))
    ((MulAut.outAutMk H).comp H.normalizerMonoidHom)
    (subgroupOf_normalizer_le_ker_outAutMk_comp H)

theorem normalizerOutAutHom_def (H : Subgroup G) :
    H.normalizerOutAutHom =
      QuotientGroup.lift (H.subgroupOf (normalizer (H : Set G)))
        ((MulAut.outAutMk H).comp H.normalizerMonoidHom)
        (subgroupOf_normalizer_le_ker_outAutMk_comp H) := rfl

@[simp, grind =] theorem normalizerOutAutHom_mk (H : Subgroup G) (n : normalizer (H : Set G)) :
    H.normalizerOutAutHom (QuotientGroup.mk n) = MulAut.outAutMk H (H.normalizerMonoidHom n) := rfl

/-- The range of `Subgroup.normalizerOutAutHom H` is
`H.normalizerMonoidHom.range.map (MulAut.outAutMk H)`. -/
theorem range_normalizerOutAutHom (H : Subgroup G) :
    H.normalizerOutAutHom.range = H.normalizerMonoidHom.range.map (MulAut.outAutMk H) := by
  ext q; simp only [MonoidHom.mem_range, Subgroup.mem_map]
  refine ⟨?_, fun ⟨_, ⟨n, rfl⟩, hq⟩ ↦ ⟨QuotientGroup.mk n, hq⟩⟩
  rintro ⟨x, rfl⟩; rcases QuotientGroup.mk_surjective x with ⟨n, rfl⟩
  exact ⟨H.normalizerMonoidHom n, ⟨n, rfl⟩, rfl⟩

/-- When `Subgroup.centralizer (H : Set G) = ⊥`, `Subgroup.normalizerOutAutHom H` has trivial
kernel. -/
theorem ker_normalizerOutAutHom_eq_bot (H : Subgroup G)
    (hC : Subgroup.centralizer (H : Set G) = ⊥) : H.normalizerOutAutHom.ker = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; intro q hq
  rcases QuotientGroup.mk_surjective q with ⟨n, rfl⟩
  have hmem' : H.normalizerMonoidHom n ∈ MulAut.innerAut H := by
    rw [← MulAut.ker_outAutMk H]; exact hq
  rcases MulAut.mem_innerAut_iff.mp hmem' with ⟨h, hh⟩
  have hmem : (h : G)⁻¹ * (n : G) ∈ Subgroup.centralizer (H : Set G) := by
    rw [Subgroup.mem_centralizer_iff]; intro x hx
    have heval := congrArg Subtype.val (MulEquiv.congr_fun hh ⟨x, hx⟩)
    change (h : G) * x * (h : G)⁻¹ = (n : G) * x * (n : G)⁻¹ at heval
    calc
      x * ((h : G)⁻¹ * (n : G)) = (h : G)⁻¹ * ((h : G) * x * (h : G)⁻¹) * (n : G) := by group
      _ = (h : G)⁻¹ * ((n : G) * x * (n : G)⁻¹) * (n : G) := by rw [heval]
      _ = (h : G)⁻¹ * (n : G) * x := by group
  rw [hC, Subgroup.mem_bot] at hmem
  exact (QuotientGroup.eq_one_iff n).mpr
    (Subgroup.mem_subgroupOf.mpr ((eq_of_inv_mul_eq_one hmem).symm ▸ h.property))

/-- When `Subgroup.centralizer (H : Set G) = ⊥`, `Subgroup.normalizerOutAutHom H` is injective. -/
theorem normalizerOutAutHom_injective (H : Subgroup G)
    (hC : Subgroup.centralizer (H : Set G) = ⊥) : Function.Injective H.normalizerOutAutHom :=
  (MonoidHom.ker_eq_bot_iff _).mp (ker_normalizerOutAutHom_eq_bot H hC)

/-- Canonical isomorphism identifying `N_G(H) / H` with
`(H.normalizerMonoidHom.range).map (MulAut.outAutMk H)` inside `MulAut.OutAut H` whenever
`Subgroup.centralizer (H : Set G) = ⊥`. -/
noncomputable def normalizerQuotientMulEquivRange (H : Subgroup G)
    (hC : Subgroup.centralizer (H : Set G) = ⊥) :
    normalizer (H : Set G) ⧸ (H.subgroupOf (normalizer (H : Set G))) ≃*
      H.normalizerMonoidHom.range.map (MulAut.outAutMk H) :=
  MulEquiv.ofBijective
    (H.normalizerOutAutHom.codRestrict _ fun x ↦ (range_normalizerOutAutHom H) ▸ ⟨x, rfl⟩)
    ⟨fun _ _ h ↦ normalizerOutAutHom_injective H hC (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦
      let ⟨x, hx⟩ := (range_normalizerOutAutHom H ▸ hy : y ∈ H.normalizerOutAutHom.range)
      ⟨x, Subtype.ext hx⟩⟩

@[simp, grind =] theorem coe_normalizerQuotientMulEquivRange_mk (H : Subgroup G)
    (hC : Subgroup.centralizer (H : Set G) = ⊥) (n : normalizer (H : Set G)) :
    (normalizerQuotientMulEquivRange H hC (QuotientGroup.mk n) : MulAut.OutAut H) =
      MulAut.outAutMk H (H.normalizerMonoidHom n) := rfl

end NormalizerOuterEmbedding

end Subgroup
