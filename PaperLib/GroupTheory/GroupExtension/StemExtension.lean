module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.Commutator.Basic
public import TauCeti.GroupTheory.GroupExtension.UniversalCentralExtension

import Mathlib.Algebra.Module.CharacterModule
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Commutator.Map
import TauCeti.GroupTheory.Commutator.Product
import TauCeti.GroupTheory.Commutator.Subgroup
import TauCeti.GroupTheory.DerivedCentralQuotient

/-!
# Stem Central Extensions, Quasisimple Groups, and Universal Central Extensions

A central extension $p \colon E \to G$ (`MonoidHom.IsCentralExtension`) is a **stem central
extension** (`MonoidHom.IsStemExtension`) if $\ker(p) \le Z(E) \cap [E, E]$. A group $E$ is
**quasisimple** (`Group.IsQuasisimple`) if $E = [E, E]$ is perfect and $E / Z(E)$ is simple.
Building on `TauCeti.GroupTheory.GroupExtension.UniversalCentralExtension` and
`TauCeti.GroupTheory.Commutator` (where `MonoidHom.commutatorElement_eq_of_ker_le_center` and
`MonoidHom.eq_of_comp_eq_of_ker_le_center` already appear), we formalize stem extensions,
quasisimple groups, derived subgroups of central extensions, uniqueness of universal central
extensions up to unique isomorphism over $G$, and the classification of stem central extensions as
quotients of universal central extensions.

## Main declarations

* `MonoidHom.IsStemExtension`, `MonoidHom.isStemExtension_iff`,
  `MonoidHom.IsStemExtension.ker_le_inf`, `MonoidHom.IsUniversalCentralExtension.isStemExtension`
* `Group.IsQuasisimple`, `Group.isQuasisimple_iff`, `Group.IsQuasisimple.nontrivial`,
  `Group.IsQuasisimple.not_isMulCommutative_quotient_center`,
  `Group.IsQuasisimple.of_isSimpleGroup`, `MonoidHom.IsStemExtension.isQuasisimple_of_isSimpleGroup`
* `MonoidHom.IsCentralExtension.map_commutator_eq_top`,
  `MonoidHom.IsCentralExtension.isPerfect_commutator`,
  `MonoidHom.IsCentralExtension.isStemExtension_comp_commutator_subtype`,
  `MonoidHom.IsCentralExtension.eq_commutator_of_isPerfect_of_map_eq_top`
* `MonoidHom.IsUniversalCentralExtension.lift`, `MonoidHom.IsUniversalCentralExtension.mulEquiv`,
  `MonoidHom.IsUniversalCentralExtension.existsUnique_mulEquiv_comp_eq`
* `MonoidHom.IsStemExtension.isPerfect`,
  `MonoidHom.IsUniversalCentralExtension.lift_surjective_of_isStemExtension`,
  `MonoidHom.IsUniversalCentralExtension.quotientKerLiftEquiv`,
  `MonoidHom.IsUniversalCentralExtension.existsUnique_ker_quotientEquiv_of_isStemExtension`
-/

public section

open Subgroup
open scoped commutatorElement

universe u v w u₁ u₂

/-! ## 1. Stem Central Extensions and Quasisimple Groups -/

namespace MonoidHom

section StemDefs
variable {E G : Type*} [Group E] [Group G]

/-- A group homomorphism $p \colon E \to G$ is a **stem central extension** if it is a central
extension whose kernel also lies in the derived subgroup $[E, E]$. -/
structure IsStemExtension (p : E →* G) : Prop extends p.IsCentralExtension where
  /-- The kernel of a stem central extension lies in $[E, E]$. -/
  ker_le_commutator : p.ker ≤ commutator E

@[simp, grind =]
theorem isStemExtension_iff {p : E →* G} :
    p.IsStemExtension ↔ Function.Surjective p ∧ p.ker ≤ center E ∧ p.ker ≤ commutator E :=
  ⟨fun hp ↦ ⟨hp.surjective, hp.ker_le_center, hp.ker_le_commutator⟩,
    fun ⟨hsurj, hcen, hcomm⟩ ↦ ⟨⟨hsurj, hcen⟩, hcomm⟩⟩

/-- Every stem central extension is a central extension. -/
theorem IsStemExtension.isCentralExtension {p : E →* G} (hp : p.IsStemExtension) :
    p.IsCentralExtension :=
  hp.toIsCentralExtension

/-- The kernel of a stem central extension lies in $Z(E) \cap [E, E]$. -/
theorem IsStemExtension.ker_le_inf {p : E →* G} (hp : p.IsStemExtension) :
    p.ker ≤ center E ⊓ commutator E :=
  le_inf hp.ker_le_center hp.ker_le_commutator

/-- Characterization of stem central extensions via $\ker(p) \le Z(E) \cap [E, E]$. -/
theorem isStemExtension_iff_ker_le_inf {p : E →* G} :
    p.IsStemExtension ↔ Function.Surjective p ∧ p.ker ≤ center E ⊓ commutator E := by
  rw [isStemExtension_iff, le_inf_iff]

/-- In a central extension of a centerless group $G$, $\ker(p) = Z(E)$. -/
theorem IsCentralExtension.ker_eq_center_of_center_eq_bot {p : E →* G}
    (hp : p.IsCentralExtension) (hG : center G = ⊥) : p.ker = center E :=
  le_antisymm hp.ker_le_center (MonoidHom.center_le_ker p hp.surjective hG)

end StemDefs

section StemCongr
variable {E₁ E₂ G₁ G₂ : Type*} [Group E₁] [Group E₂] [Group G₁] [Group G₂]

/-- Group isomorphisms preserve `MonoidHom.IsCentralExtension`. -/
theorem IsCentralExtension.congr {p₁ : E₁ →* G₁} {p₂ : E₂ →* G₂} (hp₁ : p₁.IsCentralExtension)
    (eE : E₁ ≃* E₂) (eG : G₁ ≃* G₂) (h : p₂.comp eE.toMonoidHom = eG.toMonoidHom.comp p₁) :
    p₂.IsCentralExtension where
  surjective := by
    have hcomp : Function.Surjective (p₂.comp eE.toMonoidHom) := by
      rw [h]; exact eG.surjective.comp hp₁.surjective
    exact Function.Surjective.of_comp hcomp
  ker_le_center y hy := by
    obtain ⟨x, rfl⟩ := eE.surjective y
    have hx : x ∈ p₁.ker :=
      (map_eq_one_iff eG eG.injective).mp ((DFunLike.congr_fun h x).symm.trans hy)
    exact MulEquivClass.apply_mem_center eE (hp₁.ker_le_center hx)

/-- Group isomorphisms preserve `MonoidHom.IsStemExtension`. -/
theorem IsStemExtension.congr {p₁ : E₁ →* G₁} {p₂ : E₂ →* G₂} (hp₁ : p₁.IsStemExtension)
    (eE : E₁ ≃* E₂) (eG : G₁ ≃* G₂) (h : p₂.comp eE.toMonoidHom = eG.toMonoidHom.comp p₁) :
    p₂.IsStemExtension where
  toIsCentralExtension := hp₁.toIsCentralExtension.congr eE eG h
  ker_le_commutator y hy := by
    obtain ⟨x, rfl⟩ := eE.surjective y
    have hx : x ∈ p₁.ker :=
      (map_eq_one_iff eG eG.injective).mp ((DFunLike.congr_fun h x).symm.trans hy)
    have hmem : eE x ∈ (commutator E₁).map eE.toMonoidHom := ⟨x, hp₁.ker_le_commutator hx, rfl⟩
    rwa [map_commutator_of_surjective eE.surjective] at hmem

end StemCongr

/-- Every universal central extension is a stem central extension. -/
theorem IsUniversalCentralExtension.isStemExtension {U : Type v} [Group U] {G : Type u} [Group G]
    {u : U →* G} (hu : u.IsUniversalCentralExtension.{max u v}) : u.IsStemExtension :=
  have := hu.isPerfect
  ⟨hu.isCentralExtension, Group.IsPerfect.commutator_eq_top (G := U) ▸ le_top⟩

end MonoidHom

namespace Group

/-- A group $E$ is **quasisimple** if $E = [E, E]$ is perfect and $E / Z(E)$ is simple. -/
class IsQuasisimple (E : Type*) [Group E] : Prop where
  /-- A quasisimple group equals its commutator subgroup. -/
  isPerfect : IsPerfect E
  /-- The central quotient $E / Z(E)$ of a quasisimple group is simple. -/
  isSimpleGroup_quotient_center : IsSimpleGroup (E ⧸ center E)

attribute [instance 100] IsQuasisimple.isPerfect IsQuasisimple.isSimpleGroup_quotient_center

section QuasisimpleAPI
variable {E : Type*} [Group E]

@[simp, grind =]
theorem isQuasisimple_iff : IsQuasisimple E ↔ IsPerfect E ∧ IsSimpleGroup (E ⧸ center E) :=
  ⟨fun h ↦ ⟨h.isPerfect, h.isSimpleGroup_quotient_center⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every quasisimple group is nontrivial, since its simple central quotient is nontrivial. -/
theorem IsQuasisimple.nontrivial [IsQuasisimple E] : Nontrivial E :=
  let ⟨x, y, hxy⟩ := exists_pair_ne (E ⧸ center E)
  Quotient.inductionOn₂ x y (fun a b hne ↦ ⟨a, b, fun h ↦ hne (h ▸ rfl)⟩) hxy

attribute [instance 100] IsQuasisimple.nontrivial

/-- The central quotient $E / Z(E)$ of a quasisimple group $E$ is nonabelian. -/
theorem IsQuasisimple.not_isMulCommutative_quotient_center [IsQuasisimple E] :
    ¬ IsMulCommutative (E ⧸ center E) :=
  IsPerfect.not_isMulCommutative (E ⧸ center E)

/-- Every nonabelian simple group is quasisimple, with trivial center. -/
theorem IsQuasisimple.of_isSimpleGroup [IsSimpleGroup E] (h : ¬ IsMulCommutative E) :
    IsQuasisimple E where
  isPerfect := TauCeti.IsSimpleGroup.isPerfect_of_not_isMulCommutative h
  isSimpleGroup_quotient_center := by
    have hcen := TauCeti.IsSimpleGroup.center_eq_bot_of_not_isMulCommutative h
    exact ((QuotientGroup.quotientMulEquivOfEq hcen).trans QuotientGroup.quotientBot).isSimpleGroup

/-- Group isomorphisms preserve quasisimplicity. -/
theorem IsQuasisimple.of_mulEquiv {E' : Type*} [Group E'] [IsQuasisimple E] (e : E ≃* E') :
    IsQuasisimple E' where
  isPerfect := IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective
  isSimpleGroup_quotient_center :=
    (QuotientGroup.congr (center E) (center E') e (Subgroup.map_center_eq e)).symm.isSimpleGroup

end QuasisimpleAPI
end Group

/-- Two isomorphic groups are simultaneously quasisimple. -/
theorem MulEquiv.isQuasisimple_iff {E₁ E₂ : Type*} [Group E₁] [Group E₂] (e : E₁ ≃* E₂) :
    Group.IsQuasisimple E₁ ↔ Group.IsQuasisimple E₂ :=
  ⟨fun h ↦ @Group.IsQuasisimple.of_mulEquiv _ _ _ _ h e,
    fun h ↦ @Group.IsQuasisimple.of_mulEquiv _ _ _ _ h e.symm⟩

/-! ## 2. Commutator Lifting, Derived Subgroups, and Uniqueness of Universal Central Extensions -/

namespace MonoidHom

section CommutatorLifting
variable {E G : Type*} [Group E] [Group G]

namespace IsCentralExtension
section PerfectBase
variable [Group.IsPerfect G] {p : E →* G}

/-- In a central extension $p \colon E \to G$ of a perfect group $G$, $[E, E]$ maps onto $G$. -/
theorem map_commutator_eq_top (hp : p.IsCentralExtension) : (commutator E).map p = ⊤ := by
  rw [map_commutator_of_surjective hp.surjective, Group.IsPerfect.commutator_eq_top]

/-- In a central extension $p \colon E \to G$ of a perfect group $G$, $[E, E]$ is perfect. -/
theorem isPerfect_commutator (hp : p.IsCentralExtension) : Group.IsPerfect ↥(commutator E) := by
  rw [Subgroup.isPerfect_iff]
  refine le_antisymm (commutator_mono le_top le_top) ?_
  have hmap : (commutator E).map p = ⊤ := hp.map_commutator_eq_top
  let C : Subgroup E := commutator E
  have hsub : commutatorSet E ≤ (⁅C, C⁆ : Subgroup E) := by
    rintro _ ⟨x, y, rfl⟩
    obtain ⟨x', hx', hpx⟩ : p x ∈ C.map p := hmap ▸ mem_top (p x)
    obtain ⟨y', hy', hpy⟩ : p y ∈ C.map p := hmap ▸ mem_top (p y)
    rw [commutatorElement_eq_of_ker_le_center hp.ker_le_center hpx.symm hpy.symm]
    exact Subgroup.commutator_mem_commutator hx' hy'
  simpa only [C, ← commutator_eq_closure] using (closure_le (K := ⁅C, C⁆)).mpr hsub

/-- Restricting a central extension of a perfect group $G$ to $[E, E]$ gives a stem extension. -/
theorem isStemExtension_comp_commutator_subtype (hp : p.IsCentralExtension) :
    (p.comp (commutator E).subtype).IsStemExtension := by
  have := hp.isPerfect_commutator
  refine ⟨⟨?_, fun x hx ↦ mem_center_iff.mpr fun y ↦ Subtype.ext ?_⟩, ?_⟩
  · rw [← range_eq_top, range_comp, subtype_range]; exact hp.map_commutator_eq_top
  · exact mem_center_iff.mp (hp.ker_le_center hx) y.val
  · rw [Group.IsPerfect.commutator_eq_top (G := ↥(commutator E))]; exact le_top

end PerfectBase

section UniquePerfectSubgroup
variable {p : E →* G}

/-- In a central extension $p \colon E \to G$, any perfect subgroup $L \le E$ mapping onto $G$
equals $[E, E]$. -/
theorem eq_commutator_of_isPerfect_of_map_eq_top (hp : p.IsCentralExtension) {L : Subgroup E}
    [Group.IsPerfect ↥L] (hL : L.map p = ⊤) : L = commutator E := by
  refine le_antisymm (Subgroup.commutator_eq_self (H := L) ▸ commutator_mono le_top le_top) ?_
  rw [commutator_eq_closure, closure_le]
  rintro _ ⟨x, y, rfl⟩
  obtain ⟨x₀, hx₀, hpx⟩ : p x ∈ L.map p := hL ▸ mem_top (p x)
  obtain ⟨y₀, hy₀, hpy⟩ : p y ∈ L.map p := hL ▸ mem_top (p y)
  rw [commutatorElement_eq_of_ker_le_center hp.ker_le_center hpx.symm hpy.symm,
    SetLike.mem_coe, ← Subgroup.commutator_eq_self (H := L)]
  exact Subgroup.commutator_mem_commutator hx₀ hy₀

end UniquePerfectSubgroup
end IsCentralExtension
end CommutatorLifting

namespace IsStemExtension
section PerfectAndQuasisimple

variable {E G : Type*} [Group E] [Group G] {p : E →* G}

/-- Every stem central extension of a perfect group has a perfect total group. -/
theorem isPerfect (hp : p.IsStemExtension) [Group.IsPerfect G] : Group.IsPerfect E := by
  rw [Group.isPerfect_def, eq_top_iff]
  intro x _
  obtain ⟨y, hy, hpy⟩ : p x ∈ (commutator E).map p :=
    hp.toIsCentralExtension.map_commutator_eq_top ▸ mem_top (p x)
  have hxy : x * y⁻¹ ∈ p.ker := by rw [mem_ker, map_mul, map_inv, hpy, mul_inv_cancel]
  simpa only [inv_mul_cancel_right] using mul_mem (hp.ker_le_commutator hxy) hy

/-- Every stem central extension of a nonabelian simple group is quasisimple. -/
theorem isQuasisimple_of_isSimpleGroup (hp : p.IsStemExtension) [IsSimpleGroup G]
    (hG : ¬ IsMulCommutative G) : Group.IsQuasisimple E := by
  have : Group.IsPerfect G := TauCeti.IsSimpleGroup.isPerfect_of_not_isMulCommutative hG
  have hcenG : center G = ⊥ := TauCeti.IsSimpleGroup.center_eq_bot_of_not_isMulCommutative hG
  have hker : p.ker = center E := hp.toIsCentralExtension.ker_eq_center_of_center_eq_bot hcenG
  exact ⟨hp.isPerfect, ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective p hp.surjective)).isSimpleGroup⟩

end PerfectAndQuasisimple
end IsStemExtension

section Witnesses

/-- The alternating group $A_5$ is a nontrivial quasisimple group. -/
theorem _root_.Group.isQuasisimple_alternatingGroup_fin_five :
    Group.IsQuasisimple ↥(alternatingGroup (Fin 5)) := by
  have : IsSimpleGroup ↥(alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have : Group.IsPerfect ↥(alternatingGroup (Fin 5)) :=
    ⟨commutator_alternatingGroup_eq_top (by simp)⟩
  exact Group.IsQuasisimple.of_isSimpleGroup
    (Group.IsPerfect.not_isMulCommutative ↥(alternatingGroup (Fin 5)))

/-- The nontrivial cyclic group $\mathbb{Z}/2\mathbb{Z}$ is not quasisimple. -/
theorem _root_.Group.not_isQuasisimple_multiplicative_zmod_two :
    ¬ Group.IsQuasisimple (Multiplicative (ZMod 2)) :=
  fun _ ↦ Group.IsPerfect.not_isMulCommutative (Multiplicative (ZMod 2)) inferInstance

/-- The nontrivial perfect group $A_5 \times A_5$ is not quasisimple. -/
theorem _root_.Group.not_isQuasisimple_prod_alternatingGroup_fin_five :
    ¬ Group.IsQuasisimple (↥(alternatingGroup (Fin 5)) × ↥(alternatingGroup (Fin 5))) := by
  let A := ↥(alternatingGroup (Fin 5))
  have : Group.IsQuasisimple A := Group.isQuasisimple_alternatingGroup_fin_five
  have : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
  have hcenA : center A = ⊥ := TauCeti.IsSimpleGroup.center_eq_bot_of_not_isMulCommutative
    (Group.IsPerfect.not_isMulCommutative A)
  intro hprod
  have hcenP : center (A × A) = ⊥ := by
    ext ⟨x, y⟩
    simp only [mem_bot, Prod.ext_iff, Prod.fst_one, Prod.snd_one]
    refine ⟨fun hxy ↦ ?_, by rintro ⟨rfl, rfl⟩; exact one_mem _⟩
    have hx : x ∈ center A := mem_center_iff.mpr fun a ↦
      congrArg Prod.fst (mem_center_iff.mp hxy (a, 1))
    have hy : y ∈ center A := mem_center_iff.mpr fun b ↦
      congrArg Prod.snd (mem_center_iff.mp hxy (1, b))
    rw [hcenA] at hx hy; exact ⟨hx, hy⟩
  have hSP : IsSimpleGroup (A × A) :=
    ((QuotientGroup.quotientMulEquivOfEq hcenP).trans QuotientGroup.quotientBot).symm.isSimpleGroup
  rcases hSP.eq_bot_or_eq_top_of_normal (MonoidHom.snd A A).ker with hbot | htop
  · obtain ⟨a, ha⟩ := exists_ne (1 : A)
    have hmem : (a, (1 : A)) ∈ (MonoidHom.snd A A).ker := rfl
    rw [hbot, mem_bot, Prod.ext_iff] at hmem; exact ha hmem.1
  · obtain ⟨b, hb⟩ := exists_ne (1 : A)
    have hmem : ((1 : A), b) ∈ (MonoidHom.snd A A).ker := htop ▸ mem_top _
    exact hb hmem

/-- The central cover of the canonical free presentation of $A_5$ is a stem central extension. -/
theorem isStemExtension_centralCover_alternatingGroup_fin_five :
    (CentralCover.projection (FreeGroup.prod : FreeGroup ↥(alternatingGroup (Fin 5)) →*
      ↥(alternatingGroup (Fin 5)))).IsStemExtension := by
  have : Group.IsQuasisimple ↥(alternatingGroup (Fin 5)) :=
    Group.isQuasisimple_alternatingGroup_fin_five
  exact (CentralCover.isUniversalCentralExtension_projection
    FreeGroup.prod FreeGroup.prod_surjective).isStemExtension

/-- For any group $G$ and commutative group $A$, $\mathrm{fst} \colon G \times A \to G$ is a
central extension. -/
theorem isCentralExtension_fst_of_commGroup (G A : Type*) [Group G] [CommGroup A] :
    (fst G A).IsCentralExtension :=
  ⟨Prod.fst_surjective, fun x hx ↦ mem_center_iff.mpr fun y ↦ by
    rw [mem_ker, coe_fst] at hx; exact Prod.ext (by simp [hx]) (mul_comm _ _)⟩

/-- For any group $G$ and nontrivial commutative group $A$, $\mathrm{fst} \colon G \times A \to G$
is **not** a stem central extension (e.g. $A_5 \times \mathbb{Z}/2\mathbb{Z} \to A_5$). -/
theorem not_isStemExtension_fst_of_nontrivial_commGroup (G A : Type*) [Group G] [CommGroup A]
    [Nontrivial A] : ¬ (fst G A).IsStemExtension := fun hp ↦ by
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  have hsnd : commutator (G × A) ≤ (snd G A).ker := by
    rw [commutator_eq_closure, closure_le]
    rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  exact ha (hsnd (hp.ker_le_commutator (rfl : ((1 : G), a) ∈ (fst G A).ker)))

end Witnesses

namespace IsUniversalCentralExtension
private theorem isPerfect_of_isCentralExtension {U : Type u₁} [Group U] {G : Type u} [Group G]
    {E : Type u₂} [Group E] {u : U →* G} {p : E →* G}
    (hu : u.IsUniversalCentralExtension.{u₂}) (hp : p.IsCentralExtension) : Group.IsPerfect U := by
  let B : Type u₂ := ULift.{u₂} (Multiplicative (AddCircle (1 : ℚ)))
  let q : E × B →* G := p.comp (fst E B)
  have hq : q.IsCentralExtension := ⟨hp.surjective.comp Prod.fst_surjective, fun x hx ↦
    mem_center_iff.mpr fun y ↦
      Prod.ext (mem_center_iff.mp (hp.ker_le_center hx) y.1) (mul_comm _ _)⟩
  obtain ⟨φ₀, hφ₀, -⟩ := hu.existsUnique_comp_eq hp
  obtain ⟨_, -, huniq⟩ := hu.existsUnique_comp_eq hq
  have htriv (χ : U →* B) : χ = 1 := by
    have hf₁ : q.comp (φ₀.prod 1) = u := MonoidHom.ext fun x ↦ DFunLike.congr_fun hφ₀ x
    have hf₂ : q.comp (φ₀.prod χ) = u := MonoidHom.ext fun x ↦ DFunLike.congr_fun hφ₀ x
    have heq := (huniq (φ₀.prod χ) hf₂).trans (huniq (φ₀.prod 1) hf₁).symm
    simpa only [snd_comp_prod] using congrArg ((snd E B).comp ·) heq
  rw [Group.isPerfect_def, ← Group.Abelianization.ker_of]
  have hof : (Group.Abelianization.of : U →* Group.Abelianization U) = 1 := by
    ext x; apply Additive.ofMul.injective; rw [MonoidHom.one_apply, ofMul_one]
    refine CharacterModule.eq_zero_of_character_apply fun c ↦ ?_
    let cHom : Group.Abelianization U →* B :=
      { toFun z := ULift.up (Multiplicative.ofAdd (c (Additive.ofMul z)))
        map_one' := by change ULift.up (Multiplicative.ofAdd (c 0)) = 1; rw [map_zero]; rfl
        map_mul' z₁ z₂ := by
          change ULift.up (Multiplicative.ofAdd (c (Additive.ofMul z₁ + Additive.ofMul z₂))) = _
          rw [map_add, ofAdd_add]; rfl }
    exact Multiplicative.ofAdd.injective
      (ULift.up_injective (DFunLike.congr_fun (htriv (cHom.comp Group.Abelianization.of)) x))
  rw [hof]; exact ker_one

section Lift
variable {U : Type u₁} [Group U] {G : Type u} [Group G] {E : Type u₂} [Group E]
  {u : U →* G} {p : E →* G}

/-- The unique homomorphism from a universal central extension $(U, u)$ to $(E, p)$ over $G$. -/
noncomputable def lift (hu : u.IsUniversalCentralExtension.{u₂}) (hp : p.IsCentralExtension) :
    U →* E :=
  (hu.existsUnique_comp_eq hp).choose

@[simp]
theorem comp_lift (hu : u.IsUniversalCentralExtension.{u₂}) (hp : p.IsCentralExtension) :
    p.comp (hu.lift hp) = u :=
  (hu.existsUnique_comp_eq hp).choose_spec.1

@[simp]
theorem apply_lift (hu : u.IsUniversalCentralExtension.{u₂}) (hp : p.IsCentralExtension) (x : U) :
    p (hu.lift hp x) = u x :=
  DFunLike.congr_fun (hu.comp_lift hp) x

/-- Uniqueness of the homomorphism over $G$ out of a universal central extension. -/
theorem lift_unique (hu : u.IsUniversalCentralExtension.{u₂}) (hp : p.IsCentralExtension)
    {f : U →* E} (hf : p.comp f = u) : f = hu.lift hp :=
  (hu.existsUnique_comp_eq hp).choose_spec.2 f hf

/-- The kernel of `hu.lift hp : U →* E` lies inside $\ker(u)$. -/
theorem ker_lift_le_ker (hu : u.IsUniversalCentralExtension.{u₂}) (hp : p.IsCentralExtension) :
    (hu.lift hp).ker ≤ u.ker := fun x hx ↦ by
  rw [mem_ker, ← hu.apply_lift hp x, mem_ker.mp hx, map_one]

end Lift

section Uniqueness
variable {G : Type u} [Group G] {U₁ : Type u₁} [Group U₁] {U₂ : Type u₂} [Group U₂]
  {u₁ : U₁ →* G} {u₂ : U₂ →* G}

/-- **Uniqueness of universal central extensions**: any two universal central extensions
$(U_1, u_1)$ and $(U_2, u_2)$ of $G$ are canonically isomorphic over $G$. -/
noncomputable def mulEquiv (hu₁ : u₁.IsUniversalCentralExtension.{u₂})
    (hu₂ : u₂.IsUniversalCentralExtension.{u₁}) : U₁ ≃* U₂ :=
  have := hu₁.isPerfect_of_isCentralExtension hu₂.isCentralExtension
  have := hu₂.isPerfect_of_isCentralExtension hu₁.isCentralExtension
  (hu₁.lift hu₂.isCentralExtension).toMulEquiv (hu₂.lift hu₁.isCentralExtension)
    (eq_of_comp_eq_of_ker_le_center hu₁.isCentralExtension.ker_le_center <|
      by rw [← comp_assoc, comp_lift, comp_lift, comp_id])
    (eq_of_comp_eq_of_ker_le_center hu₂.isCentralExtension.ker_le_center <|
      by rw [← comp_assoc, comp_lift, comp_lift, comp_id])

/-- Underlying group homomorphism of `MonoidHom.IsUniversalCentralExtension.mulEquiv`. -/
theorem mulEquiv_def (hu₁ : u₁.IsUniversalCentralExtension.{u₂})
    (hu₂ : u₂.IsUniversalCentralExtension.{u₁}) :
    (hu₁.mulEquiv hu₂).toMonoidHom = hu₁.lift hu₂.isCentralExtension := by rfl

@[simp]
theorem mulEquiv_apply (hu₁ : u₁.IsUniversalCentralExtension.{u₂})
    (hu₂ : u₂.IsUniversalCentralExtension.{u₁}) (x : U₁) :
    hu₁.mulEquiv hu₂ x = hu₁.lift hu₂.isCentralExtension x := by rfl

@[simp]
theorem mulEquiv_symm (hu₁ : u₁.IsUniversalCentralExtension.{u₂})
    (hu₂ : u₂.IsUniversalCentralExtension.{u₁}) :
    (hu₁.mulEquiv hu₂).symm = hu₂.mulEquiv hu₁ := by rfl

@[simp]
theorem comp_mulEquiv (hu₁ : u₁.IsUniversalCentralExtension.{u₂})
    (hu₂ : u₂.IsUniversalCentralExtension.{u₁}) :
    u₂.comp (hu₁.mulEquiv hu₂ : U₁ →* U₂) = u₁ :=
  hu₁.comp_lift hu₂.isCentralExtension

/-- **Universal central extensions are unique up to unique isomorphism over $G$**. -/
theorem existsUnique_mulEquiv_comp_eq (hu₁ : u₁.IsUniversalCentralExtension.{u₂})
    (hu₂ : u₂.IsUniversalCentralExtension.{u₁}) :
    ∃! e : U₁ ≃* U₂, u₂.comp e.toMonoidHom = u₁ :=
  ⟨hu₁.mulEquiv hu₂, hu₁.comp_mulEquiv hu₂, fun _ he ↦
    MulEquiv.toMonoidHom_injective (hu₁.lift_unique hu₂.isCentralExtension he)⟩

end Uniqueness

/-! ## 3. Stem Central Extensions as Quotients of Universal Central Extensions -/

section StemQuotients
variable {G : Type u} [Group G] {U : Type w} [Group U] {E : Type v} [Group E]
  {u : U →* G} {p : E →* G}

/-- The unique lift $\varphi \colon U \to E$ from a universal central extension $(U, u)$ to a stem
central extension $(E, p)$ over $G$ is surjective. -/
theorem lift_surjective_of_isStemExtension (hu : u.IsUniversalCentralExtension.{v})
    (hp : p.IsStemExtension) : Function.Surjective (hu.lift hp.toIsCentralExtension) := by
  have hU : Group.IsPerfect U := hu.isPerfect_of_isCentralExtension hp.toIsCentralExtension
  have hG : Group.IsPerfect G := Group.IsPerfect.ofSurjective hu.isCentralExtension.surjective
  have hE : Group.IsPerfect E := hp.isPerfect
  let φ := hu.lift hp.toIsCentralExtension
  have hφ_perf : Group.IsPerfect ↥φ.range := Group.IsPerfect.range φ
  have hmap : φ.range.map p = ⊤ := by
    rw [← range_comp, hu.comp_lift hp.toIsCentralExtension,
      range_eq_top_of_surjective u hu.isCentralExtension.surjective]
  exact range_eq_top.mp
    ((hp.toIsCentralExtension.eq_commutator_of_isPerfect_of_map_eq_top hmap).trans
      Group.IsPerfect.commutator_eq_top)

/-- Every stem central extension $(E, p)$ of $G$ is canonically isomorphic over $G$ to
$U / \ker(\mathrm{lift}(u, p))$. -/
noncomputable def quotientKerLiftEquiv (hu : u.IsUniversalCentralExtension.{v})
    (hp : p.IsStemExtension) : (U ⧸ (hu.lift hp.toIsCentralExtension).ker) ≃* E :=
  QuotientGroup.quotientKerEquivOfSurjective (hu.lift hp.toIsCentralExtension)
    (hu.lift_surjective_of_isStemExtension hp)

/-- Defining expression for `MonoidHom.IsUniversalCentralExtension.quotientKerLiftEquiv`. -/
theorem quotientKerLiftEquiv_def (hu : u.IsUniversalCentralExtension.{v})
    (hp : p.IsStemExtension) :
    hu.quotientKerLiftEquiv hp =
      QuotientGroup.quotientKerEquivOfSurjective (hu.lift hp.toIsCentralExtension)
        (hu.lift_surjective_of_isStemExtension hp) := by rfl

@[simp]
theorem quotientKerLiftEquiv_mk (hu : u.IsUniversalCentralExtension.{v})
    (hp : p.IsStemExtension) (x : U) :
    hu.quotientKerLiftEquiv hp (x : U ⧸ (hu.lift hp.toIsCentralExtension).ker) =
      hu.lift hp.toIsCentralExtension x := by rfl

@[simp]
theorem comp_quotientKerLiftEquiv (hu : u.IsUniversalCentralExtension.{v})
    (hp : p.IsStemExtension) :
    p.comp (hu.quotientKerLiftEquiv hp : (U ⧸ (hu.lift hp.toIsCentralExtension).ker) →* E) =
      QuotientGroup.lift (hu.lift hp.toIsCentralExtension).ker u
        (hu.ker_lift_le_ker hp.toIsCentralExtension) := by
  refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x ↦ ?_)
  change p (hu.quotientKerLiftEquiv hp (x : U ⧸ (hu.lift hp.toIsCentralExtension).ker)) = u x
  rw [quotientKerLiftEquiv_mk, hu.apply_lift hp.toIsCentralExtension]

/-- If $N \trianglelefteq U$ satisfies $N \le \ker(u)$ and $\psi \colon U / N \simeq^* E$ is an
isomorphism over $G$, then $N = \ker(\mathrm{lift}(u, p))$. -/
theorem eq_ker_lift_of_quotientEquiv (hu : u.IsUniversalCentralExtension.{v})
    (hp : p.IsStemExtension) {N : Subgroup U} [N.Normal] (hN : N ≤ u.ker) (ψ : (U ⧸ N) ≃* E)
    (hψ : p.comp ψ.toMonoidHom = QuotientGroup.lift N u hN) :
    N = (hu.lift hp.toIsCentralExtension).ker := by
  have hcomp : p.comp (ψ.toMonoidHom.comp (QuotientGroup.mk' N)) = u := by
    rw [← comp_assoc, hψ]; ext x; rfl
  rw [← hu.lift_unique hp.toIsCentralExtension hcomp, ker_comp_of_injective _ _ ψ.injective,
    QuotientGroup.ker_mk']

/-- **Classification of stem central extensions as quotients of a universal central extension**. -/
theorem existsUnique_ker_quotientEquiv_of_isStemExtension (hu : u.IsUniversalCentralExtension.{v})
    (hp : p.IsStemExtension) :
    ∃! N : Subgroup U, ∃ (_ : N.Normal) (hN : N ≤ u.ker) (ψ : (U ⧸ N) ≃* E),
      p.comp ψ.toMonoidHom = QuotientGroup.lift N u hN :=
  ⟨(hu.lift hp.toIsCentralExtension).ker,
    ⟨inferInstance, hu.ker_lift_le_ker hp.toIsCentralExtension, hu.quotientKerLiftEquiv hp,
      hu.comp_quotientKerLiftEquiv hp⟩,
    fun _ ⟨_, hN, ψ, hψ⟩ ↦ hu.eq_ker_lift_of_quotientEquiv hp hN ψ hψ⟩

end StemQuotients
end IsUniversalCentralExtension
end MonoidHom
