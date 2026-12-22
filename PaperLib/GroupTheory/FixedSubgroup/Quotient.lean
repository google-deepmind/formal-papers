module

public import PaperLib.GroupTheory.FixedSubgroup.Basic
public import PaperLib.GroupTheory.FixedSubgroup.Lang

import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# Quotient Fixed-Point Exact Sequences and Connecting Lang Obstructions

For a group endomorphism `F : G →* G` preserving a subgroup `S ≤ G`, `F` restricts to an
endomorphism `Subgroup.restrictEnd S F hS : S →* S` whose fixed subgroup embeds isomorphically onto
`S ⊓ TauCeti.fixedSubgroup F`. When `N ◁ G` is an `F`-invariant normal subgroup, `F` descends to a
quotient endomorphism `QuotientGroup.descendEnd N F hN : G ⧸ N →* G ⧸ N`. Taking `F`-fixed points
is left exact, and the obstruction to lifting a fixed coset in `(G ⧸ N)^F̄` back to `G^F` is
measured canonically by a connecting Lang defect map into the pointed first nonabelian cohomology
set `MonoidHom.TwistedConjClasses (N.restrictEnd F hN)`.

## Main declarations
- `Subgroup.restrictEnd`, `Subgroup.map_subtype_fixedSubgroup_restrictEnd`,
  `Subgroup.fixedSubgroupRestrictEndMulEquiv`: restriction of an endomorphism to an invariant
  subgroup and isomorphism of its fixed subgroup with `S ⊓ fixedSubgroup F`.
- `MonoidHom.mem_ker_of_intertwining`, `MonoidHom.kerFixedSubgroupMapMulEquiv`: `F`-invariance of
  the kernel of an intertwining homomorphism `ψ` and canonical group isomorphism
  `↥((ψ.fixedSubgroupMap hψ).ker) ≃* ↥(fixedSubgroup (ψ.ker.restrictEnd F _))`.
- `QuotientGroup.descendEnd`, `QuotientGroup.fixedSubgroupMk`, `QuotientGroup.ker_fixedSubgroupMk`:
  induced quotient endomorphism `G ⧸ N →* G ⧸ N` and induced fixed-subgroup projection
  `↥(fixedSubgroup F) →* ↥(fixedSubgroup (QuotientGroup.descendEnd N F hN))`.
- `QuotientGroup.mk_mem_fixedSubgroup_descendEnd_iff`,
  `QuotientGroup.mk_mem_fixedSubgroup_descendEnd_iff_inv_mul_mem`,
  `MonoidHom.commutatorMap_mul_left_eq_twistedConj`: Lang-defect characterizations of fixed cosets
  and left-multiplication twisted-conjugation rule.
- `QuotientGroup.connectingLangClass`, `QuotientGroup.connectingLangClass_mk`,
  `QuotientGroup.connectingLangClass_one`, `QuotientGroup.mem_range_fixedSubgroupMk_iff`:
  connecting Lang defect map into `MonoidHom.TwistedConjClasses (N.restrictEnd F hN)` and exactness
  at `↥(fixedSubgroup (QuotientGroup.descendEnd N F hN))`.
- `QuotientGroup.surjective_fixedSubgroupMk_of_subsingleton_twistedConjClasses`,
  `QuotientGroup.surjective_fixedSubgroupMk_of_surjective_commutatorMap`,
  `QuotientGroup.quotientFixedSubgroupMulEquivOfSurjectiveCommutatorMap`,
  `QuotientGroup.natCard_fixedSubgroup_eq_mul_of_surjective_commutatorMap`: surjectivity, First
  Isomorphism Theorem equivalence, and order product formula under a surjective restricted Lang map
  (complementing `MonoidHom.exists_fixed_lift_of_surjective_commutatorMap` and
  `MonoidHom.fixedSubgroupCongrOfFiniteKer` in `TauCeti`).
- `QuotientGroup.surjective_fixedSubgroupMk_multiplicative_zmod_nine_witness`,
  `QuotientGroup.obstructed_fixedSubgroupMk_multiplicative_zmod_four_witness`: nontrivial group
  witnesses for both surjective and obstructed quotient fixed-point descent.
-/

public section

namespace Subgroup

open TauCeti

section RestrictEnd

variable {G : Type*} [Group G]

/-- Restriction of a group endomorphism `F : G →* G` to an `F`-invariant subgroup `S ≤ G`. -/
def restrictEnd (S : Subgroup G) (F : G →* G) (hS : ∀ x ∈ S, F x ∈ S) : S →* S :=
  (F.domRestrict S).codRestrict S fun x ↦ hS x x.property

/-- Structural unfolding equation for `Subgroup.restrictEnd`. -/
theorem restrictEnd_def (S : Subgroup G) (F : G →* G) (hS : ∀ x ∈ S, F x ∈ S) :
    S.restrictEnd F hS = (F.domRestrict S).codRestrict S fun x ↦ hS x x.property := by
  rfl

/-- `Subgroup.restrictEnd` acts as `F` on underlying elements of `G`. -/
@[simp, grind =]
theorem coe_restrictEnd_apply (S : Subgroup G) (F : G →* G) (hS : ∀ x ∈ S, F x ∈ S) (x : S) :
    (S.restrictEnd F hS x : G) = F x := by
  rfl

/-- The subgroup inclusion `S.subtype : S →* G` intertwines `S.restrictEnd F hS` with `F`. -/
theorem subtype_comp_restrictEnd (S : Subgroup G) (F : G →* G) (hS : ∀ x ∈ S, F x ∈ S) :
    S.subtype.comp (S.restrictEnd F hS) = F.comp S.subtype := by
  rfl

/-- Restricting the identity endomorphism `MonoidHom.id G` to `S` yields `MonoidHom.id S`. -/
@[simp]
theorem restrictEnd_id (S : Subgroup G) (hS : ∀ x ∈ S, MonoidHom.id G x ∈ S) :
    S.restrictEnd (MonoidHom.id G) hS = MonoidHom.id S := by
  ext x
  rfl

/-- Functoriality of `Subgroup.restrictEnd` under composition of `S`-preserving endomorphisms. -/
theorem restrictEnd_comp (S : Subgroup G) (F₁ F₂ : G →* G)
    (h₁ : ∀ x ∈ S, F₁ x ∈ S) (h₂ : ∀ x ∈ S, F₂ x ∈ S)
    (h₁₂ : ∀ x ∈ S, F₁ (F₂ x) ∈ S := fun x hx ↦ h₁ (F₂ x) (h₂ x hx)) :
    (S.restrictEnd F₁ h₁).comp (S.restrictEnd F₂ h₂) = S.restrictEnd (F₁.comp F₂) h₁₂ := by
  ext x
  rfl

/-- The fixed subgroup of `S.restrictEnd F hS`, mapped into the ambient group `G`, equals
`S ⊓ fixedSubgroup F`. -/
theorem map_subtype_fixedSubgroup_restrictEnd (S : Subgroup G) (F : G →* G)
    (hS : ∀ x ∈ S, F x ∈ S) :
    (fixedSubgroup (S.restrictEnd F hS)).map S.subtype = S ⊓ fixedSubgroup F :=
  map_subtype_fixedSubgroup_of_coe_eq (S.restrictEnd F hS) F (S.coe_restrictEnd_apply F hS)

/-- Canonical group isomorphism from `↥(fixedSubgroup (S.restrictEnd F hS))` onto
`↥(S ⊓ fixedSubgroup F)` given by inclusion into `G`. -/
def fixedSubgroupRestrictEndMulEquiv (S : Subgroup G) (F : G →* G)
    (hS : ∀ x ∈ S, F x ∈ S) :
    ↥(fixedSubgroup (S.restrictEnd F hS)) ≃* ↥(S ⊓ fixedSubgroup F) where
  toFun x := ⟨(x : S), (x : S).property, mem_fixedSubgroup.mpr <| by
    rw [← coe_restrictEnd_apply S F hS (x : S)]
    exact congrArg Subtype.val (mem_fixedSubgroup.mp x.property)⟩
  invFun y := ⟨⟨y, y.property.1⟩, mem_fixedSubgroup.mpr <| Subtype.ext <| by
    rw [coe_restrictEnd_apply]
    exact mem_fixedSubgroup.mp y.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Structural unfolding equation for `Subgroup.fixedSubgroupRestrictEndMulEquiv`. -/
theorem fixedSubgroupRestrictEndMulEquiv_def (S : Subgroup G) (F : G →* G)
    (hS : ∀ x ∈ S, F x ∈ S) :
    S.fixedSubgroupRestrictEndMulEquiv F hS =
      { toFun := fun x ↦ ⟨(x : S), (x : S).property, mem_fixedSubgroup.mpr <| by
          rw [← coe_restrictEnd_apply S F hS (x : S)]
          exact congrArg Subtype.val (mem_fixedSubgroup.mp x.property)⟩
        invFun := fun y ↦ ⟨⟨y, y.property.1⟩, mem_fixedSubgroup.mpr <| Subtype.ext <| by
          rw [coe_restrictEnd_apply]
          exact mem_fixedSubgroup.mp y.property.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl } := by
  rfl

/-- `Subgroup.fixedSubgroupRestrictEndMulEquiv` preserves underlying elements of `G`. -/
@[simp↓, grind =]
theorem coe_fixedSubgroupRestrictEndMulEquiv_apply (S : Subgroup G) (F : G →* G)
    (hS : ∀ x ∈ S, F x ∈ S) (x : ↥(fixedSubgroup (S.restrictEnd F hS))) :
    (S.fixedSubgroupRestrictEndMulEquiv F hS x : G) = ((x : S) : G) := by
  rfl

/-- The inverse of `Subgroup.fixedSubgroupRestrictEndMulEquiv` preserves underlying elements
of `G`. -/
@[simp↓, grind =]
theorem coe_fixedSubgroupRestrictEndMulEquiv_symm_apply (S : Subgroup G) (F : G →* G)
    (hS : ∀ x ∈ S, F x ∈ S) (y : ↥(S ⊓ fixedSubgroup F)) :
    (((S.fixedSubgroupRestrictEndMulEquiv F hS).symm y : S) : G) = (y : G) := by
  rfl

end RestrictEnd

end Subgroup

namespace MonoidHom

open TauCeti

section KerIntertwining

variable {G H : Type*} [Group G] [Group H]

/-- The kernel `ψ.ker` of a group homomorphism `ψ : G →* H` intertwining `F : G →* G` with
`F' : H →* H` is `F`-invariant. -/
theorem mem_ker_of_intertwining (ψ : G →* H) {F : G →* G} {F' : H →* H}
    (hψ : ψ.comp F = F'.comp ψ) {x : G} (hx : x ∈ ψ.ker) :
    F x ∈ ψ.ker := by
  rw [mem_ker] at hx ⊢
  calc ψ (F x) = F' (ψ x) := DFunLike.congr_fun hψ x
    _ = F' 1 := by rw [hx]
    _ = 1 := map_one F'

/-- Canonical group isomorphism identifying the kernel of `ψ.fixedSubgroupMap hψ` with the fixed
subgroup of `F` restricted to `ψ.ker` (left exactness of taking fixed subgroups). -/
def kerFixedSubgroupMapMulEquiv (ψ : G →* H) {F : G →* G} {F' : H →* H}
    (hψ : ψ.comp F = F'.comp ψ) :
    ↥((ψ.fixedSubgroupMap hψ).ker) ≃*
      ↥(fixedSubgroup (ψ.ker.restrictEnd F fun _ hx ↦ ψ.mem_ker_of_intertwining hψ hx)) where
  toFun x :=
    ⟨⟨(x.val : G), by
      have hx : (ψ.fixedSubgroupMap hψ x.val : H) = 1 :=
          congrArg Subtype.val (mem_ker.mp x.property)
      rwa [mem_ker, ← coe_fixedSubgroupMap_apply ψ hψ]⟩,
      mem_fixedSubgroup.mpr <| Subtype.ext <| by
        rw [Subgroup.coe_restrictEnd_apply]
        exact mem_fixedSubgroup.mp x.val.property⟩
  invFun y :=
    ⟨⟨((y : ψ.ker) : G), mem_fixedSubgroup.mpr <| by
      rw [← Subgroup.coe_restrictEnd_apply ψ.ker F
        (fun _ hx ↦ ψ.mem_ker_of_intertwining hψ hx) (y : ψ.ker)]
      exact congrArg Subtype.val (mem_fixedSubgroup.mp y.property)⟩, by
      rw [mem_ker, Subtype.ext_iff, coe_fixedSubgroupMap_apply]
      exact mem_ker.mp (y : ψ.ker).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Structural unfolding equation for `MonoidHom.kerFixedSubgroupMapMulEquiv`. -/
theorem kerFixedSubgroupMapMulEquiv_def (ψ : G →* H) {F : G →* G} {F' : H →* H}
    (hψ : ψ.comp F = F'.comp ψ) :
    ψ.kerFixedSubgroupMapMulEquiv hψ =
      { toFun := fun x ↦
          ⟨⟨(x.val : G), by
            have hx : (ψ.fixedSubgroupMap hψ x.val : H) = 1 :=
              congrArg Subtype.val (mem_ker.mp x.property)
            rwa [mem_ker, ← coe_fixedSubgroupMap_apply ψ hψ]⟩,
            mem_fixedSubgroup.mpr <| Subtype.ext <| by
              rw [Subgroup.coe_restrictEnd_apply]
              exact mem_fixedSubgroup.mp x.val.property⟩
        invFun := fun y ↦
          ⟨⟨((y : ψ.ker) : G), mem_fixedSubgroup.mpr <| by
            rw [← Subgroup.coe_restrictEnd_apply ψ.ker F
              (fun _ hx ↦ ψ.mem_ker_of_intertwining hψ hx) (y : ψ.ker)]
            exact congrArg Subtype.val (mem_fixedSubgroup.mp y.property)⟩, by
            rw [mem_ker, Subtype.ext_iff, coe_fixedSubgroupMap_apply]
            exact mem_ker.mp (y : ψ.ker).property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl } := by
  rfl

/-- `MonoidHom.kerFixedSubgroupMapMulEquiv` preserves underlying elements of `G`. -/
@[simp↓, grind =]
theorem coe_kerFixedSubgroupMapMulEquiv_apply (ψ : G →* H) {F : G →* G} {F' : H →* H}
    (hψ : ψ.comp F = F'.comp ψ) (x : ↥((ψ.fixedSubgroupMap hψ).ker)) :
    (((ψ.kerFixedSubgroupMapMulEquiv hψ x : ↥ψ.ker) : G)) = ((x : ↥(fixedSubgroup F)) : G) := by
  rfl

/-- The inverse of `MonoidHom.kerFixedSubgroupMapMulEquiv` preserves underlying elements of `G`. -/
@[simp↓, grind =]
theorem coe_kerFixedSubgroupMapMulEquiv_symm_apply (ψ : G →* H) {F : G →* G} {F' : H →* H}
    (hψ : ψ.comp F = F'.comp ψ)
    (y : ↥(fixedSubgroup (ψ.ker.restrictEnd F fun _ hx ↦ ψ.mem_ker_of_intertwining hψ hx))) :
    ((((ψ.kerFixedSubgroupMapMulEquiv hψ).symm y : ↥(fixedSubgroup F)) : G)) =
      ((y : ↥ψ.ker) : G) := by
  rfl

end KerIntertwining

section CommutatorMulLeft

variable {G : Type*} [Group G]

/-- Left-multiplication cocycle rule for the Lang map in terms of twisted conjugation:
`commutatorMap F (k * g) = twistedConj F k (commutatorMap F g)`. -/
theorem commutatorMap_mul_left_eq_twistedConj (F : G →* G) (k g : G) :
    commutatorMap F (k * g) = twistedConj F k (commutatorMap F g) := by
  rw [commutatorMap_mul, twistedConj_def]

end CommutatorMulLeft

end MonoidHom

namespace QuotientGroup

open TauCeti

section DescendAndConnecting

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- Induced group endomorphism `G ⧸ N →* G ⧸ N` obtained by descending an endomorphism
`F : G →* G` preserving the normal subgroup `N`. -/
def descendEnd (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N) : G ⧸ N →* G ⧸ N :=
  QuotientGroup.map N N F hN

/-- Structural unfolding equation for `QuotientGroup.descendEnd`. -/
theorem descendEnd_def (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N) :
    QuotientGroup.descendEnd N F hN = QuotientGroup.map N N F hN := by
  rfl

/-- `QuotientGroup.descendEnd` sends the coset `QuotientGroup.mk g` to `QuotientGroup.mk (F g)`. -/
@[simp, grind =]
theorem descendEnd_mk (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N) (g : G) :
    QuotientGroup.descendEnd N F hN (QuotientGroup.mk g) = QuotientGroup.mk (F g) := by
  rfl

/-- The canonical quotient projection `QuotientGroup.mk' N : G →* G ⧸ N` intertwines `F` with
`QuotientGroup.descendEnd N F hN`. -/
theorem mk'_comp_eq_descendEnd_comp_mk' (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N) :
    (QuotientGroup.mk' N).comp F =
      (QuotientGroup.descendEnd N F hN).comp (QuotientGroup.mk' N) := by
  ext g
  rfl

/-- Descending the identity endomorphism `MonoidHom.id G` yields `MonoidHom.id (G ⧸ N)`. -/
@[simp]
theorem descendEnd_id (hN : ∀ x ∈ N, MonoidHom.id G x ∈ N) :
    QuotientGroup.descendEnd N (MonoidHom.id G) hN = MonoidHom.id (G ⧸ N) := by
  refine MonoidHom.ext fun q ↦ ?_
  induction q using QuotientGroup.induction_on
  rfl

/-- Functoriality of `QuotientGroup.descendEnd` under composition of `N`-preserving endomorphisms.
-/
theorem descendEnd_comp (F₁ F₂ : G →* G)
    (h₁ : ∀ x ∈ N, F₁ x ∈ N) (h₂ : ∀ x ∈ N, F₂ x ∈ N)
    (h₁₂ : ∀ x ∈ N, F₁ (F₂ x) ∈ N := fun x hx ↦ h₁ (F₂ x) (h₂ x hx)) :
    (QuotientGroup.descendEnd N F₁ h₁).comp (QuotientGroup.descendEnd N F₂ h₂) =
      QuotientGroup.descendEnd N (F₁.comp F₂) h₁₂ := by
  refine MonoidHom.ext fun q ↦ ?_
  induction q using QuotientGroup.induction_on
  rfl

/-- Induced homomorphism `↥(fixedSubgroup F) →* ↥(fixedSubgroup (QuotientGroup.descendEnd N F hN))`
on fixed subgroups along the quotient projection `QuotientGroup.mk' N`. -/
def fixedSubgroupMk (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N) :
    ↥(fixedSubgroup F) →* ↥(fixedSubgroup (QuotientGroup.descendEnd N F hN)) :=
  (QuotientGroup.mk' N).fixedSubgroupMap (mk'_comp_eq_descendEnd_comp_mk' N F hN)

/-- Structural unfolding equation for `QuotientGroup.fixedSubgroupMk`. -/
theorem fixedSubgroupMk_def (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N) :
    QuotientGroup.fixedSubgroupMk N F hN =
      (QuotientGroup.mk' N).fixedSubgroupMap (mk'_comp_eq_descendEnd_comp_mk' N F hN) := by
  rfl

/-- `QuotientGroup.fixedSubgroupMk` projects an `F`-fixed element `x` to its coset
`QuotientGroup.mk (x : G)`. -/
@[simp, grind =]
theorem coe_fixedSubgroupMk_apply (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N)
    (x : ↥(fixedSubgroup F)) :
    (QuotientGroup.fixedSubgroupMk N F hN x : G ⧸ N) = QuotientGroup.mk (x : G) := by
  rw [fixedSubgroupMk_def, MonoidHom.coe_fixedSubgroupMap_apply, QuotientGroup.mk'_apply]

/-- The kernel of `QuotientGroup.fixedSubgroupMk N F hN` is `N.subgroupOf (fixedSubgroup F)`. -/
theorem ker_fixedSubgroupMk (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N) :
    (QuotientGroup.fixedSubgroupMk N F hN).ker = N.subgroupOf (fixedSubgroup F) := by
  rw [fixedSubgroupMk_def, MonoidHom.ker_fixedSubgroupMap, QuotientGroup.ker_mk']

/-- A coset `QuotientGroup.mk g` lies in `fixedSubgroup (QuotientGroup.descendEnd N F hN)` if and
only if its Lang defect `MonoidHom.commutatorMap F g` belongs to `N`. -/
theorem mk_mem_fixedSubgroup_descendEnd_iff (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N) {g : G} :
    QuotientGroup.mk g ∈ fixedSubgroup (QuotientGroup.descendEnd N F hN) ↔
      MonoidHom.commutatorMap F g ∈ N := by
  rw [mem_fixedSubgroup, descendEnd_mk, eq_comm, QuotientGroup.eq_iff_div_mem,
    MonoidHom.commutatorMap_apply]

/-- A coset `QuotientGroup.mk g` lies in `fixedSubgroup (QuotientGroup.descendEnd N F hN)` if and
only if `g⁻¹ * F g ∈ N`. -/
theorem mk_mem_fixedSubgroup_descendEnd_iff_inv_mul_mem (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N)
    {g : G} :
    QuotientGroup.mk g ∈ fixedSubgroup (QuotientGroup.descendEnd N F hN) ↔ g⁻¹ * F g ∈ N := by
  rw [mem_fixedSubgroup, descendEnd_mk, eq_comm, QuotientGroup.eq]

private noncomputable def connectingLangAux (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N) :
    G ⧸ N → MonoidHom.TwistedConjClasses (N.restrictEnd F hN) :=
  Quotient.lift (s := QuotientGroup.leftRel N)
    (fun g ↦ by
      classical
      exact if h : MonoidHom.commutatorMap F g ∈ N then
        MonoidHom.TwistedConjClasses.mk (N.restrictEnd F hN) ⟨MonoidHom.commutatorMap F g, h⟩
      else 1)
    fun g₁ g₂ hrel ↦ by
      classical
      have hmk : (QuotientGroup.mk g₁ : G ⧸ N) = QuotientGroup.mk g₂ := Quotient.sound hrel
      have hk : g₂ * g₁⁻¹ ∈ N := by
        rw [← div_eq_mul_inv, ← QuotientGroup.eq_iff_div_mem]
        exact hmk.symm
      have hg₂ : g₂ = (g₂ * g₁⁻¹) * g₁ := by simp only [mul_assoc, inv_mul_cancel, mul_one]
      have hiff : MonoidHom.commutatorMap F g₁ ∈ N ↔ MonoidHom.commutatorMap F g₂ ∈ N := by
        rw [← mk_mem_fixedSubgroup_descendEnd_iff N F hN,
          ← mk_mem_fixedSubgroup_descendEnd_iff N F hN, hmk]
      by_cases h₁ : MonoidHom.commutatorMap F g₁ ∈ N
      · have h₂ : MonoidHom.commutatorMap F g₂ ∈ N := hiff.mp h₁
        rw [dite_eq_left h₁, dite_eq_left h₂, MonoidHom.TwistedConjClasses.mk_eq_mk_iff,
          MonoidHom.isTwistedConj_iff]
        refine ⟨⟨g₂ * g₁⁻¹, hk⟩, Subtype.ext ?_⟩
        rw [MonoidHom.twistedConj_def, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
          Subgroup.coe_restrictEnd_apply, ← MonoidHom.twistedConj_def,
          ← MonoidHom.commutatorMap_mul_left_eq_twistedConj, ← hg₂]
      · have h₂ : MonoidHom.commutatorMap F g₂ ∉ N := mt hiff.mpr h₁
        rw [dite_eq_right h₁, dite_eq_right h₂]

/-- Connecting Lang defect map `δ_F : ↥(fixedSubgroup (QuotientGroup.descendEnd N F hN)) →
MonoidHom.TwistedConjClasses (N.restrictEnd F hN)` sending a fixed coset `gN` to the
`F|_N`-twisted conjugacy class `[g * (F g)⁻¹]_{F|_N}` in `H¹(F|_N, N)`. -/
noncomputable def connectingLangClass (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N)
    (q : ↥(fixedSubgroup (QuotientGroup.descendEnd N F hN))) :
    MonoidHom.TwistedConjClasses (N.restrictEnd F hN) :=
  connectingLangAux N F hN (q : G ⧸ N)

/-- On a fixed coset `QuotientGroup.mk g`, `QuotientGroup.connectingLangClass` evaluates to the
twisted conjugacy class of `MonoidHom.commutatorMap F g` in `N`. -/
@[simp, grind =]
theorem connectingLangClass_mk (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N) (g : G)
    (hg : QuotientGroup.mk g ∈ fixedSubgroup (QuotientGroup.descendEnd N F hN)) :
    QuotientGroup.connectingLangClass N F hN ⟨QuotientGroup.mk g, hg⟩ =
      MonoidHom.TwistedConjClasses.mk (N.restrictEnd F hN)
        ⟨MonoidHom.commutatorMap F g,
          (QuotientGroup.mk_mem_fixedSubgroup_descendEnd_iff N F hN).mp hg⟩ :=
  dite_eq_left ((QuotientGroup.mk_mem_fixedSubgroup_descendEnd_iff N F hN).mp hg)

/-- `QuotientGroup.connectingLangClass` maps the identity fixed coset `1` to the distinguished
trivial class `1`. -/
@[simp, grind =]
theorem connectingLangClass_one (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N) :
    QuotientGroup.connectingLangClass N F hN 1 = 1 := by
  change QuotientGroup.connectingLangClass N F hN
      ⟨QuotientGroup.mk 1, (fixedSubgroup _).one_mem⟩ = 1
  rw [connectingLangClass_mk]
  have h1 : (⟨MonoidHom.commutatorMap F 1,
      (QuotientGroup.mk_mem_fixedSubgroup_descendEnd_iff N F hN).mp (fixedSubgroup _).one_mem⟩ :
      ↥N) = 1 := Subtype.ext (MonoidHom.commutatorMap_one F)
  rw [h1, MonoidHom.TwistedConjClasses.mk_one]

/-- Exactness of the nonabelian fixed-point sequence at `(G ⧸ N)^F̄`: a fixed coset `q` lifts to
an `F`-fixed element in `G` if and only if its connecting Lang class `connectingLangClass N F hN q`
is trivial (`= 1`). -/
theorem mem_range_fixedSubgroupMk_iff (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N)
    (q : ↥(fixedSubgroup (QuotientGroup.descendEnd N F hN))) :
    q ∈ (QuotientGroup.fixedSubgroupMk N F hN).range ↔
      QuotientGroup.connectingLangClass N F hN q = 1 := by
  rcases q with ⟨q, hq⟩
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [connectingLangClass_mk, MonoidHom.TwistedConjClasses.mk_eq_one_iff]
    constructor
    · rintro ⟨x, hx⟩
      have hmk : (QuotientGroup.mk (x : G) : G ⧸ N) = QuotientGroup.mk g := by
        rw [← coe_fixedSubgroupMk_apply N F hN x]
        exact congrArg Subtype.val hx
      have hn : g * (x : G)⁻¹ ∈ N := by
        rw [← div_eq_mul_inv, ← QuotientGroup.eq_iff_div_mem]
        exact hmk.symm
      refine ⟨⟨g * (x : G)⁻¹, hn⟩, Subtype.ext ?_⟩
      change (g * (x : G)⁻¹) / F (g * (x : G)⁻¹) = MonoidHom.commutatorMap F g
      rw [map_mul, map_inv, mem_fixedSubgroup.mp x.property, div_eq_mul_inv, mul_inv_rev, inv_inv,
        mul_assoc, inv_mul_cancel_left, ← div_eq_mul_inv, ← MonoidHom.commutatorMap_apply]
    · rintro ⟨n, hn⟩
      have hn' : (n : G) / F (n : G) = g / F g := by
        simpa only [MonoidHom.commutatorMap_apply, Subgroup.coe_div,
          Subgroup.coe_restrictEnd_apply] using congrArg Subtype.val hn
      have hfix : (n : G)⁻¹ * g ∈ fixedSubgroup F := by
        rw [mem_fixedSubgroup]
        apply mul_left_cancel (a := (n : G))
        calc (n : G) * F ((n : G)⁻¹ * g)
            = ((n : G) / F (n : G)) * F g := by
                simp only [map_mul, map_inv, div_eq_mul_inv, mul_assoc]
          _ = (g / F g) * F g := by rw [hn']
          _ = g := div_mul_cancel g (F g)
          _ = (n : G) * ((n : G)⁻¹ * g) := (mul_inv_cancel_left (n : G) g).symm
      refine ⟨⟨(n : G)⁻¹ * g, hfix⟩, Subtype.ext ?_⟩
      rw [coe_fixedSubgroupMk_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        (QuotientGroup.eq_one_iff (n : G)).mpr n.property, inv_one, one_mul]

end DescendAndConnecting

section SurjectiveLangIso

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- When `MonoidHom.TwistedConjClasses (N.restrictEnd F hN)` is a subsingleton, the induced map
`QuotientGroup.fixedSubgroupMk N F hN` on fixed subgroups is surjective. -/
theorem surjective_fixedSubgroupMk_of_subsingleton_twistedConjClasses (F : G →* G)
    (hN : ∀ x ∈ N, F x ∈ N)
    [Subsingleton (MonoidHom.TwistedConjClasses (N.restrictEnd F hN))] :
    Function.Surjective (QuotientGroup.fixedSubgroupMk N F hN) := fun q ↦
  (QuotientGroup.mem_range_fixedSubgroupMk_iff N F hN q).mpr
    (Subsingleton.elim (QuotientGroup.connectingLangClass N F hN q) 1)

/-- When the restricted Lang map `MonoidHom.commutatorMap (N.restrictEnd F hN)` is surjective, the
induced map `QuotientGroup.fixedSubgroupMk N F hN` on fixed subgroups is surjective. -/
theorem surjective_fixedSubgroupMk_of_surjective_commutatorMap (F : G →* G)
    (hN : ∀ x ∈ N, F x ∈ N)
    (hlang : Function.Surjective (MonoidHom.commutatorMap (N.restrictEnd F hN))) :
    Function.Surjective (QuotientGroup.fixedSubgroupMk N F hN) := by
  have hsub : Subsingleton (MonoidHom.TwistedConjClasses (N.restrictEnd F hN)) :=
    (MonoidHom.TwistedConjClasses.subsingleton_iff_surjective_commutatorMap
      (N.restrictEnd F hN)).mpr hlang
  exact surjective_fixedSubgroupMk_of_subsingleton_twistedConjClasses N F hN

/-- Canonical group isomorphism `↥(fixedSubgroup F) ⧸ N.subgroupOf (fixedSubgroup F) ≃*
↥(fixedSubgroup (QuotientGroup.descendEnd N F hN))` under surjectivity of the restricted Lang map
`MonoidHom.commutatorMap (N.restrictEnd F hN)`. -/
noncomputable def quotientFixedSubgroupMulEquivOfSurjectiveCommutatorMap (F : G →* G)
    (hN : ∀ x ∈ N, F x ∈ N)
    (hlang : Function.Surjective (MonoidHom.commutatorMap (N.restrictEnd F hN))) :
    ↥(fixedSubgroup F) ⧸ N.subgroupOf (fixedSubgroup F) ≃*
      ↥(fixedSubgroup (QuotientGroup.descendEnd N F hN)) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_fixedSubgroupMk N F hN).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (QuotientGroup.fixedSubgroupMk N F hN)
      (surjective_fixedSubgroupMk_of_surjective_commutatorMap N F hN hlang))

/-- Structural unfolding equation for
`QuotientGroup.quotientFixedSubgroupMulEquivOfSurjectiveCommutatorMap`. -/
theorem quotientFixedSubgroupMulEquivOfSurjectiveCommutatorMap_def (F : G →* G)
    (hN : ∀ x ∈ N, F x ∈ N)
    (hlang : Function.Surjective (MonoidHom.commutatorMap (N.restrictEnd F hN))) :
    QuotientGroup.quotientFixedSubgroupMulEquivOfSurjectiveCommutatorMap N F hN hlang =
      (QuotientGroup.quotientMulEquivOfEq (ker_fixedSubgroupMk N F hN).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective (QuotientGroup.fixedSubgroupMk N F hN)
          (surjective_fixedSubgroupMk_of_surjective_commutatorMap N F hN hlang)) := by
  rfl

/-- `QuotientGroup.quotientFixedSubgroupMulEquivOfSurjectiveCommutatorMap` sends the coset of
`x : ↥(fixedSubgroup F)` to the coset `QuotientGroup.mk (x : G)` in `G ⧸ N`. -/
@[simp, grind =]
theorem coe_quotientFixedSubgroupMulEquivOfSurjectiveCommutatorMap_mk (F : G →* G)
    (hN : ∀ x ∈ N, F x ∈ N)
    (hlang : Function.Surjective (MonoidHom.commutatorMap (N.restrictEnd F hN)))
    (x : ↥(fixedSubgroup F)) :
    (QuotientGroup.quotientFixedSubgroupMulEquivOfSurjectiveCommutatorMap N F hN hlang
        (QuotientGroup.mk x) : G ⧸ N) = QuotientGroup.mk (x : G) := by
  rw [quotientFixedSubgroupMulEquivOfSurjectiveCommutatorMap_def, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk,
    TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk, coe_fixedSubgroupMk_apply]

/-- Order product formula for `fixedSubgroup F` under surjectivity of the restricted Lang map on
`N`: `Nat.card ↥(fixedSubgroup F) = Nat.card ↥(N ⊓ fixedSubgroup F) *
Nat.card ↥(fixedSubgroup (QuotientGroup.descendEnd N F hN))`. -/
theorem natCard_fixedSubgroup_eq_mul_of_surjective_commutatorMap (F : G →* G)
    (hN : ∀ x ∈ N, F x ∈ N)
    (hlang : Function.Surjective (MonoidHom.commutatorMap (N.restrictEnd F hN))) :
    Nat.card ↥(fixedSubgroup F) =
      Nat.card ↥(N ⊓ fixedSubgroup F) *
        Nat.card ↥(fixedSubgroup (QuotientGroup.descendEnd N F hN)) := by
  have hsub : ↥(N.subgroupOf (fixedSubgroup F)) ≃* ↥(N ⊓ fixedSubgroup F) :=
    (MulEquiv.subgroupCongr (N.inf_subgroupOf_right (fixedSubgroup F))).symm.trans
      (Subgroup.subgroupOfEquivOfLe (inf_le_right : N ⊓ fixedSubgroup F ≤ fixedSubgroup F))
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf (fixedSubgroup F)),
    Nat.card_congr
      (QuotientGroup.quotientFixedSubgroupMulEquivOfSurjectiveCommutatorMap N F hN hlang).toEquiv,
    Nat.card_congr hsub.toEquiv, mul_comm]

end SurjectiveLangIso

section Witnesses

/-- Non-vacuity witness for surjective quotient fixed-point descent: on the nontrivial cyclic
group `Multiplicative (ZMod 9)` with the subgroup `N = Subgroup.zpowers (Multiplicative.ofAdd 3)`
of order `3`, inversion `invMonoidHom` restricts to a fixed-point-free endomorphism of `N`, so
`MonoidHom.commutatorMap (N.restrictEnd invMonoidHom _)` and
`QuotientGroup.fixedSubgroupMk N invMonoidHom _` are both surjective. -/
theorem surjective_fixedSubgroupMk_multiplicative_zmod_nine_witness :
    let N : Subgroup (Multiplicative (ZMod 9)) := Subgroup.zpowers (Multiplicative.ofAdd 3)
    let hN : ∀ x ∈ N,
        (invMonoidHom : Multiplicative (ZMod 9) →* Multiplicative (ZMod 9)) x ∈ N :=
      fun _ hx ↦ inv_mem hx
    Nontrivial (Multiplicative (ZMod 9)) ∧
      N ≠ ⊥ ∧
      Function.Surjective (MonoidHom.commutatorMap (N.restrictEnd invMonoidHom hN)) ∧
      Function.Surjective (QuotientGroup.fixedSubgroupMk N invMonoidHom hN) := by
  intro N hN
  have hlang : Function.Surjective (MonoidHom.commutatorMap (N.restrictEnd invMonoidHom hN)) := by
    have hfpf : MonoidHom.FixedPointFree (N.restrictEnd invMonoidHom hN) := by
      have key : ∀ a : ZMod 9, -a = a → a = 0 := by decide
      intro x hx
      apply Subtype.ext
      have hx' : (x : Multiplicative (ZMod 9))⁻¹ = (x : Multiplicative (ZMod 9)) := by
        have hval := congrArg Subtype.val hx
        rwa [Subgroup.coe_restrictEnd_apply, invMonoidHom_apply] at hval
      exact Multiplicative.toAdd.injective
        (key (Multiplicative.toAdd (x : Multiplicative (ZMod 9)))
          (congrArg Multiplicative.toAdd hx'))
    exact hfpf.commutatorMap_surjective
  refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩, ?_, hlang,
    QuotientGroup.surjective_fixedSubgroupMk_of_surjective_commutatorMap N invMonoidHom hN hlang⟩
  intro hbot
  have hmem : Multiplicative.ofAdd (3 : ZMod 9) ∈ N := Subgroup.mem_zpowers _
  have hone : Multiplicative.ofAdd (3 : ZMod 9) = 1 := Subgroup.mem_bot.mp (hbot ▸ hmem)
  exact absurd (congrArg Multiplicative.toAdd hone) (by decide)

/-- Non-vacuity witness for obstructed quotient fixed-point descent: on the nontrivial cyclic
group `Multiplicative (ZMod 4)` with the unique subgroup
`N = Subgroup.zpowers (Multiplicative.ofAdd 2)` of order `2` (`{1, Multiplicative.ofAdd 2}`),
inversion `invMonoidHom` induces a quotient endomorphism admitting a fixed coset with non-trivial
connecting Lang class (`≠ 1`), so `QuotientGroup.fixedSubgroupMk N invMonoidHom _` is not
surjective. -/
theorem obstructed_fixedSubgroupMk_multiplicative_zmod_four_witness :
    let N : Subgroup (Multiplicative (ZMod 4)) := Subgroup.zpowers (Multiplicative.ofAdd 2)
    let hN : ∀ x ∈ N,
        (invMonoidHom : Multiplicative (ZMod 4) →* Multiplicative (ZMod 4)) x ∈ N :=
      fun _ hx ↦ inv_mem hx
    Nontrivial (Multiplicative (ZMod 4)) ∧
      (∃ q : ↥(fixedSubgroup (QuotientGroup.descendEnd N invMonoidHom hN)),
        QuotientGroup.connectingLangClass N invMonoidHom hN q ≠ 1) ∧
      ¬ Function.Surjective (QuotientGroup.fixedSubgroupMk N invMonoidHom hN) := by
  intro N hN
  have hfixN : ∀ n : N, (n : Multiplicative (ZMod 4))⁻¹ = (n : Multiplicative (ZMod 4)) := by
    have hle : N ≤ fixedSubgroup
        (invMonoidHom : Multiplicative (ZMod 4) →* Multiplicative (ZMod 4)) := by
      rw [Subgroup.zpowers_le, mem_fixedSubgroup]
      exact Multiplicative.toAdd.injective (by decide)
    intro n
    exact mem_fixedSubgroup.mp (hle n.property)
  have hcomm_mem : MonoidHom.commutatorMap
      (invMonoidHom : Multiplicative (ZMod 4) →* Multiplicative (ZMod 4))
      (Multiplicative.ofAdd 1) ∈ N := by
    have heq : MonoidHom.commutatorMap
        (invMonoidHom : Multiplicative (ZMod 4) →* Multiplicative (ZMod 4))
        (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 2 := by
      rw [MonoidHom.commutatorMap_apply]
      exact Multiplicative.toAdd.injective (by decide)
    rw [heq]
    exact Subgroup.mem_zpowers _
  let q : ↥(fixedSubgroup (QuotientGroup.descendEnd N invMonoidHom hN)) :=
    ⟨QuotientGroup.mk (Multiplicative.ofAdd 1),
      (QuotientGroup.mk_mem_fixedSubgroup_descendEnd_iff N invMonoidHom hN).mpr hcomm_mem⟩
  have hne : QuotientGroup.connectingLangClass N invMonoidHom hN q ≠ 1 := by
    intro h1
    rw [QuotientGroup.connectingLangClass_mk,
      MonoidHom.TwistedConjClasses.mk_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have hn' : (n : Multiplicative (ZMod 4)) / (n : Multiplicative (ZMod 4))⁻¹ =
        MonoidHom.commutatorMap invMonoidHom (Multiplicative.ofAdd 1) := by
      have hval := congrArg Subtype.val hn
      rwa [MonoidHom.commutatorMap_apply, Subgroup.coe_div, Subgroup.coe_restrictEnd_apply,
        invMonoidHom_apply] at hval
    rw [hfixN n, div_self', MonoidHom.commutatorMap_apply] at hn'
    exact absurd (congrArg Multiplicative.toAdd hn') (by decide)
  refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩, ⟨q, hne⟩, ?_⟩
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj q
  exact hne ((QuotientGroup.mem_range_fixedSubgroupMk_iff N invMonoidHom hN q).mp ⟨x, hx⟩)

end Witnesses

end QuotientGroup
