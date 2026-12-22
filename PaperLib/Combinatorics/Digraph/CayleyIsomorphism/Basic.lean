module

public import PaperLib.Combinatorics.Digraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Cayley

import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Sylow

/-!
# Cayley Isomorphism Foundations: CI- and DCI-Groups, Babai's Criterion, and Subgroup Heredity

1. **Automorphism, complement, and loopless Cayley digraph isomorphisms**:
   `Digraph.cayleyMulAutIso`, `Digraph.cayleyMulEquivIso`, `Digraph.cayleyComplIso`,
   `Digraph.one_mem_iff_of_cayleyIso`, `Digraph.cayleySdiffSingletonOneIso`,
   `Digraph.cayleyIsoOfSdiffSingletonOne`, and `SimpleGraph.mulCayley` identification.
2. **CI- and DCI-groups**: `Group.IsDCIGroup`, `Group.IsCIGroup`, `MulEquiv.isDCIGroup_iff`,
   `MulEquiv.isCIGroup_iff`, `Group.isDCIGroup_iff_loopless`, `Group.isCIGroup_iff_loopless`,
   and `Group.isCIGroup_iff_mulCayley`.
3. **Babai's criterion and prime-order DCI**: `Digraph.cayleyAutSubgroup`,
   `Group.leftMulSubgroup`, `Group.isDCIGroup_iff_forall_conj_leftMulSubgroup`,
   `Group.isDCIGroup_of_forall_conj_in_cayleyAutSubgroup`, `Group.isDCIGroup_of_subsingleton`,
   `Group.babai_isDCIGroup_of_natCard_prime`, and `Group.isDCIGroup_multiplicative_zmod_prime`.
4. **Singleton inversion, equal-order subgroups, hereditary closure, and Klein-four switching**:
   `Digraph.cayleySingletonInvIso`, `Group.IsDCIGroup.exists_mulAut_apply_eq_inv`,
   `Group.IsCIGroup.exists_mulAut_map_subgroup_eq_of_natCard_eq`, `Group.IsDCIGroup.subgroup`,
   `Group.IsCIGroup.subgroup`, and `Digraph.cayleyKleinFourSwitchIso`.

## Main declarations

`Digraph.cayleyMulAutIso`, `Digraph.cayleyComplIso`, `Digraph.one_mem_iff_of_cayleyIso`,
`Digraph.cayleySdiffSingletonOneIso`, `Digraph.cayleyIsoOfSdiffSingletonOne`,
`Digraph.cayleySingletonInvIso`, `Digraph.cayleyKleinFourSwitchIso`, `Digraph.cayleyAutSubgroup`,
`Group.IsDCIGroup`, `Group.IsDCIGroup.cayley_iso_iff_exists_mulAut`, `Group.IsCIGroup`,
`Group.IsDCIGroup.isCIGroup`, `MulEquiv.isDCIGroup_iff`, `MulEquiv.isCIGroup_iff`,
`Group.isDCIGroup_iff_loopless`, `Group.isCIGroup_iff_loopless`, `Group.isCIGroup_iff_mulCayley`,
`Group.mulLeftPermHom`, `Group.leftMulSubgroup`, `Group.mulEquivLeftMulSubgroup`,
`Group.isDCIGroup_iff_forall_conj_leftMulSubgroup`,
`Group.isDCIGroup_of_forall_conj_in_cayleyAutSubgroup`, `Group.isDCIGroup_of_subsingleton`,
`Group.babai_isDCIGroup_of_natCard_prime`, `Group.isDCIGroup_multiplicative_zmod_prime`,
`Group.IsDCIGroup.exists_mulAut_apply_eq_inv`,
`Group.IsCIGroup.exists_mulAut_map_subgroup_eq_of_natCard_eq`,
`Group.IsDCIGroup.exists_mulAut_map_subgroup_eq_of_natCard_eq`,
`Group.IsCIGroup.nonempty_mulEquiv_of_natCard_eq`,
`Group.IsDCIGroup.nonempty_mulEquiv_of_natCard_eq`, `Group.IsDCIGroup.subgroup`,
`Group.IsCIGroup.subgroup`

## References

* Péter P. Pálfy, *On the isomorphism problem of Cayley digraphs*, arXiv:2610.33692 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Digraph
section AutomorphismAndLoopless

/-- Every `α : MulAut G` induces a Cayley digraph isomorphism `cayley G S ≃ cayley G (α '' S)`
sending `x ↦ α x`. -/
@[expose] def cayleyMulAutIso {G : Type*} [Group G] (α : MulAut G) (S : Set G) :
    (cayley G S).Iso (cayley G (α '' S)) where
  toFun := α; invFun := α.symm
  left_inv := α.symm_apply_apply; right_inv := α.apply_symm_apply
  map_rel_iff' := fun {x y} ↦ by
    simp only [Equiv.coe_fn_mk, cayley_adj]
    rw [← map_inv, ← map_mul]; exact α.injective.mem_set_image

lemma cayleyMulAutIso_def {G : Type*} [Group G] (α : MulAut G) (S : Set G) :
    (cayleyMulAutIso α S).toEquiv = α.toEquiv := rfl

@[simp] theorem cayleyMulAutIso_apply {G : Type*} [Group G] (α : MulAut G) (S : Set G) (x : G) :
    cayleyMulAutIso α S x = α x := rfl

@[simp] theorem cayleyMulAutIso_symm_apply {G : Type*} [Group G] (α : MulAut G) (S : Set G)
    (x : G) : (cayleyMulAutIso α S).symm x = α.symm x := rfl

@[simp] theorem cayleyMulAutIso_refl {G : Type*} [Group G] (S : Set G) :
    (cayleyMulAutIso (1 : MulAut G) S).toEquiv = Equiv.refl G := rfl

/-- Composition of Cayley automorphism isomorphisms corresponds to multiplication in `MulAut G`. -/
theorem cayleyMulAutIso_trans {G : Type*} [Group G] (α β : MulAut G) (S : Set G) :
    ((cayleyMulAutIso α S).trans (cayleyMulAutIso β (α '' S))).toEquiv =
      (cayleyMulAutIso (β * α) S).toEquiv := rfl

/-- Any group isomorphism `e : G ≃* H` induces `(cayley G S).Iso (cayley H (e '' S))`. -/
@[expose] def cayleyMulEquivIso {G H : Type*} [Group G] [Group H] (e : G ≃* H) (S : Set G) :
    (cayley G S).Iso (cayley H (e '' S)) where
  toFun := e; invFun := e.symm
  left_inv := e.symm_apply_apply; right_inv := e.apply_symm_apply
  map_rel_iff' := fun {x y} ↦ by
    simp only [Equiv.coe_fn_mk, cayley_adj]
    rw [← map_inv, ← map_mul]; exact e.injective.mem_set_image

lemma cayleyMulEquivIso_def {G H : Type*} [Group G] [Group H] (e : G ≃* H) (S : Set G) :
    (cayleyMulEquivIso e S).toEquiv = e.toEquiv := rfl

@[simp] theorem cayleyMulEquivIso_apply {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (S : Set G) (x : G) : cayleyMulEquivIso e S x = e x := rfl

@[simp] theorem cayleyMulEquivIso_symm_apply {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (S : Set G) (y : H) : (cayleyMulEquivIso e S).symm y = e.symm y := rfl

/-- An isomorphism between Cayley digraphs induces an isomorphism on complement sets. -/
@[expose] def cayleyComplIso {G : Type*} [Group G] {S T : Set G}
    (φ : (cayley G S).Iso (cayley G T)) : (cayley G Sᶜ).Iso (cayley G Tᶜ) where
  toEquiv := φ.toEquiv
  map_rel_iff' := fun {x y} ↦ by
    simp only [RelIso.coe_fn_toEquiv, cayley_adj, Set.mem_compl_iff]; exact not_congr φ.map_rel_iff

lemma cayleyComplIso_def {G : Type*} [Group G] {S T : Set G}
    (φ : (cayley G S).Iso (cayley G T)) : (cayleyComplIso φ).toEquiv = φ.toEquiv := rfl

@[simp] theorem cayleyComplIso_apply {G : Type*} [Group G] {S T : Set G}
    (φ : (cayley G S).Iso (cayley G T)) (x : G) : cayleyComplIso φ x = φ x := rfl

@[simp] theorem cayleyComplIso_symm_apply {G : Type*} [Group G] {S T : Set G}
    (φ : (cayley G S).Iso (cayley G T)) (x : G) : (cayleyComplIso φ).symm x = φ.symm x := rfl

/-- Isomorphic Cayley digraphs agree on whether `1` belongs to their connection sets. -/
theorem one_mem_iff_of_cayleyIso {G : Type*} [Group G] {S T : Set G}
    (φ : (cayley G S).Iso (cayley G T)) : (1 : G) ∈ S ↔ (1 : G) ∈ T := by
  rw [← isReflexive_cayley_iff S, ← isReflexive_cayley_iff T]; exact φ.isReflexive_iff

/-- Restricting a Cayley digraph isomorphism to loopless connection sets `S \ {1}` and `T \ {1}`.
-/
@[expose] def cayleySdiffSingletonOneIso {G : Type*} [Group G] {S T : Set G}
    (φ : (cayley G S).Iso (cayley G T)) : (cayley G (S \ {1})).Iso (cayley G (T \ {1})) where
  toEquiv := φ.toEquiv
  map_rel_iff' := fun {x y} ↦ by
    simp only [← loopless_cayley, loopless_adj, RelIso.coe_fn_toEquiv]
    exact and_congr φ.map_rel_iff φ.injective.ne_iff

lemma cayleySdiffSingletonOneIso_def {G : Type*} [Group G] {S T : Set G}
    (φ : (cayley G S).Iso (cayley G T)) :
    (cayleySdiffSingletonOneIso φ).toEquiv = φ.toEquiv := rfl

@[simp] theorem cayleySdiffSingletonOneIso_apply {G : Type*} [Group G] {S T : Set G}
    (φ : (cayley G S).Iso (cayley G T)) (x : G) : cayleySdiffSingletonOneIso φ x = φ x := rfl

@[simp] theorem cayleySdiffSingletonOneIso_symm_apply {G : Type*} [Group G] {S T : Set G}
    (φ : (cayley G S).Iso (cayley G T)) (x : G) :
    (cayleySdiffSingletonOneIso φ).symm x = φ.symm x := rfl

/-- Lifting an isomorphism between loopless Cayley digraphs `cayley G (S \ {1})` and
`cayley G (T \ {1})` to `cayley G S` and `cayley G T` whenever `(1 : G) ∈ S ↔ (1 : G) ∈ T`. -/
@[expose] def cayleyIsoOfSdiffSingletonOne {G : Type*} [Group G] {S T : Set G}
    (φ : (cayley G (S \ {1})).Iso (cayley G (T \ {1}))) (h1 : (1 : G) ∈ S ↔ (1 : G) ∈ T) :
    (cayley G S).Iso (cayley G T) where
  toEquiv := φ.toEquiv
  map_rel_iff' := fun {x y} ↦ by
    by_cases hxy : x = y
    · subst hxy; simpa only [RelIso.coe_fn_toEquiv, cayley_adj, inv_mul_cancel] using h1.symm
    · have hxy' : φ x ≠ φ y := fun h ↦ hxy (φ.injective h)
      have hx : x⁻¹ * y ≠ 1 := fun h ↦ hxy (inv_mul_eq_one.mp h)
      have hfx : (φ x)⁻¹ * φ y ≠ 1 := fun h ↦ hxy' (inv_mul_eq_one.mp h)
      simpa only [RelIso.coe_fn_toEquiv, cayley_adj, Set.mem_sdiff, Set.mem_singleton_iff,
        hx, hfx, not_false_eq_true, and_true] using φ.map_rel_iff (a := x) (b := y)

lemma cayleyIsoOfSdiffSingletonOne_def {G : Type*} [Group G] {S T : Set G}
    (φ : (cayley G (S \ {1})).Iso (cayley G (T \ {1}))) (h1 : (1 : G) ∈ S ↔ (1 : G) ∈ T) :
    (cayleyIsoOfSdiffSingletonOne φ h1).toEquiv = φ.toEquiv := rfl

@[simp] theorem cayleyIsoOfSdiffSingletonOne_apply {G : Type*} [Group G] {S T : Set G}
    (φ : (cayley G (S \ {1})).Iso (cayley G (T \ {1}))) (h1 : (1 : G) ∈ S ↔ (1 : G) ∈ T)
    (x : G) : cayleyIsoOfSdiffSingletonOne φ h1 x = φ x := rfl

@[simp] theorem cayleyIsoOfSdiffSingletonOne_symm_apply {G : Type*} [Group G] {S T : Set G}
    (φ : (cayley G (S \ {1})).Iso (cayley G (T \ {1}))) (h1 : (1 : G) ∈ S ↔ (1 : G) ∈ T)
    (x : G) : (cayleyIsoOfSdiffSingletonOne φ h1).symm x = φ.symm x := rfl

/-- For loopless symmetric `S`, adjacency in `Digraph.cayley G S` coincides with
`SimpleGraph.mulCayley S`. -/
theorem cayley_adj_iff_mulCayley_adj {G : Type*} [Group G] {S : Set G}
    (h1 : (1 : G) ∉ S) (hinv : S⁻¹ = S) (u v : G) :
    (cayley G S).Adj u v ↔ (SimpleGraph.mulCayley S).Adj u v := by
  rw [cayley_adj, SimpleGraph.mulCayley_adj]
  refine ⟨fun huv ↦ ⟨fun h ↦ h1 (by simpa [h] using huv), .inl huv⟩, fun ⟨_, h⟩ ↦ ?_⟩
  exact h.elim id fun hvu ↦ by simpa [hinv, mul_inv_rev] using Set.inv_mem_inv.mpr hvu

/-- For loopless symmetric `S`, `Digraph.cayley G S = (SimpleGraph.mulCayley S).toDigraph`. -/
theorem cayley_eq_mulCayley_toDigraph {G : Type*} [Group G] {S : Set G}
    (h1 : (1 : G) ∉ S) (hinv : S⁻¹ = S) :
    cayley G S = (SimpleGraph.mulCayley S).toDigraph := by
  ext u v; exact cayley_adj_iff_mulCayley_adj h1 hinv u v

end AutomorphismAndLoopless
end Digraph

namespace Group
section DefinitionsAndCharacterizations

/-- A group `G` is a *DCI-group* if every Cayley digraph isomorphism `cayley G S ≃ cayley G T`
arises from a group automorphism `α : MulAut G` mapping `S` onto `T`. -/
@[expose] def IsDCIGroup (G : Type*) [Group G] : Prop :=
  ∀ S T : Set G,
    Nonempty ((Digraph.cayley G S).Iso (Digraph.cayley G T)) → ∃ α : MulAut G, α '' S = T

lemma isDCIGroup_def (G : Type*) [Group G] :
    IsDCIGroup G = ∀ S T : Set G,
      Nonempty ((Digraph.cayley G S).Iso (Digraph.cayley G T)) → ∃ α : MulAut G, α '' S = T := rfl

@[simp, grind =] theorem isDCIGroup_iff (G : Type*) [Group G] :
    IsDCIGroup G ↔ ∀ S T : Set G,
      Nonempty ((Digraph.cayley G S).Iso (Digraph.cayley G T)) → ∃ α : MulAut G, α '' S = T :=
  .rfl

/-- In a DCI-group `G`, two Cayley digraphs are isomorphic iff their connection sets lie in the
same `MulAut G`-orbit. -/
theorem IsDCIGroup.cayley_iso_iff_exists_mulAut {G : Type*} [Group G] (hG : IsDCIGroup G)
    (S T : Set G) :
    Nonempty ((Digraph.cayley G S).Iso (Digraph.cayley G T)) ↔ ∃ α : MulAut G, α '' S = T :=
  ⟨fun h ↦ hG S T h, fun ⟨α, hα⟩ ↦ ⟨hα ▸ Digraph.cayleyMulAutIso α S⟩⟩

/-- A group `G` is a *CI-group* if every Cayley digraph isomorphism between inverse-closed
connection sets `S⁻¹ = S` and `T⁻¹ = T` arises from a group automorphism `α : MulAut G`. -/
@[expose] def IsCIGroup (G : Type*) [Group G] : Prop :=
  ∀ S T : Set G, S⁻¹ = S → T⁻¹ = T →
    Nonempty ((Digraph.cayley G S).Iso (Digraph.cayley G T)) → ∃ α : MulAut G, α '' S = T

lemma isCIGroup_def (G : Type*) [Group G] :
    IsCIGroup G = ∀ S T : Set G, S⁻¹ = S → T⁻¹ = T →
      Nonempty ((Digraph.cayley G S).Iso (Digraph.cayley G T)) → ∃ α : MulAut G, α '' S = T := rfl

@[simp, grind =] theorem isCIGroup_iff (G : Type*) [Group G] :
    IsCIGroup G ↔ ∀ S T : Set G, S⁻¹ = S → T⁻¹ = T →
      Nonempty ((Digraph.cayley G S).Iso (Digraph.cayley G T)) → ∃ α : MulAut G, α '' S = T :=
  .rfl

/-- Every DCI-group is a CI-group. -/
theorem IsDCIGroup.isCIGroup {G : Type*} [Group G] (hG : IsDCIGroup G) : IsCIGroup G :=
  fun S T _ _ h ↦ hG S T h

/-- In a CI-group `G`, two Cayley digraphs with inverse-closed connection sets are isomorphic iff
their connection sets lie in the same `MulAut G`-orbit. -/
theorem IsCIGroup.cayley_iso_iff_exists_mulAut {G : Type*} [Group G] (hG : IsCIGroup G)
    {S T : Set G} (hS : S⁻¹ = S) (hT : T⁻¹ = T) :
    Nonempty ((Digraph.cayley G S).Iso (Digraph.cayley G T)) ↔ ∃ α : MulAut G, α '' S = T :=
  ⟨fun h ↦ hG S T hS hT h, fun ⟨α, hα⟩ ↦ ⟨hα ▸ Digraph.cayleyMulAutIso α S⟩⟩

private lemma mulEquiv_image_inv_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {S : Set G} (hS : S⁻¹ = S) : (e '' S)⁻¹ = e '' S := by
  ext y; refine ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x⁻¹, hS ▸ Set.inv_mem_inv.mpr hx, by rw [map_inv, hy, inv_inv]⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨x⁻¹, hS ▸ Set.inv_mem_inv.mpr hx, by simp [← hxy]⟩⟩

private lemma mulAut_congr_image_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (α : MulAut G) {S T : Set H} (hα : α '' (e.symm '' S) = e.symm '' T) :
    (MulAut.congr e α) '' S = T := by
  calc (MulAut.congr e α) '' S = e '' (α '' (e.symm '' S)) := by ext y; simp [MulAut.congr_apply]
    _ = T := by rw [hα]; exact e.image_symm_image T

private lemma isDCIGroup_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : IsDCIGroup G) : IsDCIGroup H := fun S T ⟨φ⟩ ↦ by
  obtain ⟨α, hα⟩ := hG (e.symm '' S) (e.symm '' T)
    ⟨(Digraph.cayleyMulEquivIso e.symm S).symm.trans (φ.trans (Digraph.cayleyMulEquivIso e.symm T))⟩
  exact ⟨MulAut.congr e α, mulAut_congr_image_eq e α hα⟩

private lemma isCIGroup_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : IsCIGroup G) : IsCIGroup H := fun S T hS hT ⟨φ⟩ ↦ by
  obtain ⟨α, hα⟩ := hG (e.symm '' S) (e.symm '' T)
    (mulEquiv_image_inv_eq e.symm hS) (mulEquiv_image_inv_eq e.symm hT)
    ⟨(Digraph.cayleyMulEquivIso e.symm S).symm.trans (φ.trans (Digraph.cayleyMulEquivIso e.symm T))⟩
  exact ⟨MulAut.congr e α, mulAut_congr_image_eq e α hα⟩

end DefinitionsAndCharacterizations
end Group

namespace MulEquiv

/-- Being a DCI-group is invariant under group isomorphism. -/
theorem isDCIGroup_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsDCIGroup G ↔ Group.IsDCIGroup H :=
  ⟨Group.isDCIGroup_of_mulEquiv e, Group.isDCIGroup_of_mulEquiv e.symm⟩

/-- Being a CI-group is invariant under group isomorphism. -/
theorem isCIGroup_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsCIGroup G ↔ Group.IsCIGroup H :=
  ⟨Group.isCIGroup_of_mulEquiv e, Group.isCIGroup_of_mulEquiv e.symm⟩

end MulEquiv

namespace Group

private lemma mulAut_image_eq_of_sdiff_singleton_one {G : Type*} [Group G]
    {S T : Set G} (α : MulAut G) (hα : α '' (S \ {1}) = T \ {1})
    (h1 : (1 : G) ∈ S ↔ (1 : G) ∈ T) : α '' S = T := by
  have himg : (α '' S) \ {1} = T \ {1} := by
    rw [← hα, Set.image_sdiff α.injective, Set.image_singleton, map_one]
  have h1img : (1 : G) ∈ α '' S ↔ (1 : G) ∈ T :=
    ⟨fun ⟨x, hx, hx1⟩ ↦ h1.mp ((α.injective (hx1.trans (map_one α).symm)) ▸ hx),
      fun ht ↦ ⟨1, h1.mpr ht, map_one α⟩⟩
  ext x; by_cases hx : x = 1
  · subst hx; exact h1img
  · simpa [Set.mem_sdiff, Set.mem_singleton_iff, hx] using congrArg (x ∈ ·) himg

private lemma inv_sdiff_singleton_one {G : Type*} [Group G] {S : Set G} (hS : S⁻¹ = S) :
    (S \ {1})⁻¹ = S \ {1} := by
  ext x; simp only [Set.mem_inv, Set.mem_sdiff, Set.mem_singleton_iff, inv_eq_one]
  rw [← Set.mem_inv, hS]

/-- A group `G` is a DCI-group if and only if the DCI property holds for all loopless connection
sets `S, T` not containing `1`. -/
theorem isDCIGroup_iff_loopless (G : Type*) [Group G] :
    IsDCIGroup G ↔ ∀ S T : Set G, (1 : G) ∉ S → (1 : G) ∉ T →
      Nonempty ((Digraph.cayley G S).Iso (Digraph.cayley G T)) → ∃ α : MulAut G, α '' S = T := by
  refine ⟨fun hG S T _ _ hφ ↦ hG S T hφ, fun h S T ⟨φ⟩ ↦ ?_⟩
  obtain ⟨α, hα⟩ := h (S \ {1}) (T \ {1}) (by simp) (by simp) ⟨Digraph.cayleySdiffSingletonOneIso φ⟩
  exact ⟨α, mulAut_image_eq_of_sdiff_singleton_one α hα (Digraph.one_mem_iff_of_cayleyIso φ)⟩

/-- A group `G` is a CI-group if and only if the CI property holds for all loopless inverse-closed
connection sets `S, T`. -/
theorem isCIGroup_iff_loopless (G : Type*) [Group G] :
    IsCIGroup G ↔ ∀ S T : Set G, (1 : G) ∉ S → (1 : G) ∉ T → S⁻¹ = S → T⁻¹ = T →
      Nonempty ((Digraph.cayley G S).Iso (Digraph.cayley G T)) → ∃ α : MulAut G, α '' S = T := by
  refine ⟨fun hG S T _ _ hS hT hφ ↦ hG S T hS hT hφ, fun h S T hS hT ⟨φ⟩ ↦ ?_⟩
  obtain ⟨α, hα⟩ := h (S \ {1}) (T \ {1}) (by simp) (by simp)
    (inv_sdiff_singleton_one hS) (inv_sdiff_singleton_one hT) ⟨Digraph.cayleySdiffSingletonOneIso φ⟩
  exact ⟨α, mulAut_image_eq_of_sdiff_singleton_one α hα (Digraph.one_mem_iff_of_cayleyIso φ)⟩

/-- A group `G` is a CI-group if and only if every undirected simple-graph isomorphism between
`SimpleGraph.mulCayley S` and `SimpleGraph.mulCayley T` (for loopless inverse-closed `S, T`) is
induced by a group automorphism of `G`. -/
theorem isCIGroup_iff_mulCayley (G : Type*) [Group G] :
    IsCIGroup G ↔ ∀ S T : Set G, (1 : G) ∉ S → (1 : G) ∉ T → S⁻¹ = S → T⁻¹ = T →
      Nonempty (SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley T) →
      ∃ α : MulAut G, α '' S = T := by
  rw [isCIGroup_iff_loopless]
  refine forall₄_congr fun S T h1S h1T ↦ forall₂_congr fun hS hT ↦ ⟨fun h ⟨ψ⟩ ↦ ?_, fun h ⟨φ⟩ ↦ ?_⟩
  · refine h ⟨⟨ψ.toEquiv, fun {a b} ↦ ?_⟩⟩
    rw [Digraph.cayley_adj_iff_mulCayley_adj h1S hS, Digraph.cayley_adj_iff_mulCayley_adj h1T hT]
    exact ψ.map_rel_iff
  · refine h ⟨⟨φ.toEquiv, fun {a b} ↦ ?_⟩⟩
    rw [← Digraph.cayley_adj_iff_mulCayley_adj h1S hS,
      ← Digraph.cayley_adj_iff_mulCayley_adj h1T hT]
    exact φ.map_rel_iff

end Group

namespace Digraph
section BabaiAutSubgroup

/-- The automorphism subgroup of the Cayley digraph `cayley G S` inside `Equiv.Perm G`. -/
@[expose] def cayleyAutSubgroup (G : Type*) [Group G] (S : Set G) : Subgroup (Equiv.Perm G) where
  carrier := {f : Equiv.Perm G | ∀ x y : G, (cayley G S).Adj (f x) (f y) ↔ (cayley G S).Adj x y}
  one_mem' _ _ := .rfl
  mul_mem' hf hg x y := (hf _ _).trans (hg x y)
  inv_mem' {f} hf x y := by
    simpa only [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] using
      (hf (f⁻¹ x) (f⁻¹ y)).symm

lemma cayleyAutSubgroup_def (G : Type*) [Group G] (S : Set G) :
    (cayleyAutSubgroup G S : Set (Equiv.Perm G)) =
      {f : Equiv.Perm G | ∀ x y : G, (cayley G S).Adj (f x) (f y) ↔ (cayley G S).Adj x y} := rfl

@[simp, grind =] theorem mem_cayleyAutSubgroup_iff {G : Type*} [Group G] {S : Set G}
    {f : Equiv.Perm G} :
    f ∈ cayleyAutSubgroup G S ↔ ∀ x y : G, (cayley G S).Adj (f x) (f y) ↔ (cayley G S).Adj x y :=
  .rfl

end BabaiAutSubgroup
end Digraph

namespace Group
section BabaiCriterion

/-- The left regular representation `G →* Equiv.Perm G` sending `g` to `Equiv.mulLeft g`. -/
@[expose] def mulLeftPermHom (G : Type*) [Group G] : G →* Equiv.Perm G where
  toFun := Equiv.mulLeft; map_one' := Equiv.mulLeft_one; map_mul' := Equiv.mulLeft_mul

lemma mulLeftPermHom_def (G : Type*) [Group G] :
    mulLeftPermHom G =
      { toFun := Equiv.mulLeft, map_one' := Equiv.mulLeft_one, map_mul' := Equiv.mulLeft_mul } :=
  rfl

@[simp] theorem mulLeftPermHom_apply {G : Type*} [Group G] (g : G) :
    mulLeftPermHom G g = Equiv.mulLeft g := rfl

/-- The left regular homomorphism `Group.mulLeftPermHom` is injective. -/
theorem mulLeftPermHom_injective (G : Type*) [Group G] : Function.Injective (mulLeftPermHom G) := by
  intro a b h; simpa using DFunLike.congr_fun h 1

/-- The left-regular permutation subgroup `L(G) ≤ Equiv.Perm G` of left translations. -/
@[expose] def leftMulSubgroup (G : Type*) [Group G] : Subgroup (Equiv.Perm G) :=
  (mulLeftPermHom G).range

lemma leftMulSubgroup_def (G : Type*) [Group G] :
    leftMulSubgroup G = (mulLeftPermHom G).range := rfl

@[simp, grind =] theorem mem_leftMulSubgroup_iff {G : Type*} [Group G] {f : Equiv.Perm G} :
    f ∈ leftMulSubgroup G ↔ ∃ g : G, Equiv.mulLeft g = f := .rfl

/-- `leftMulSubgroup G` is contained in `Digraph.cayleyAutSubgroup G S` for every `S`. -/
theorem leftMulSubgroup_le_cayleyAutSubgroup (G : Type*) [Group G] (S : Set G) :
    leftMulSubgroup G ≤ Digraph.cayleyAutSubgroup G S := by
  rintro _ ⟨g, rfl⟩ x y; exact (Digraph.cayleyLeftMulIso G S g).map_rel_iff

/-- Canonical group isomorphism `G ≃* leftMulSubgroup G`. -/
@[expose] def mulEquivLeftMulSubgroup (G : Type*) [Group G] : G ≃* leftMulSubgroup G where
  toFun g := ⟨Equiv.mulLeft g, g, rfl⟩; invFun f := f.val 1
  left_inv g := by simp
  right_inv := fun ⟨_, g, rfl⟩ ↦ by ext x; simp
  map_mul' a b := Subtype.ext (Equiv.mulLeft_mul a b)

@[simp] theorem mulEquivLeftMulSubgroup_apply_coe {G : Type*} [Group G] (g : G) :
    (mulEquivLeftMulSubgroup G g : Equiv.Perm G) = Equiv.mulLeft g := rfl

private lemma leftMulSubgroup_map_conj_mulAut_eq {G : Type*} [Group G] (α : MulAut G) :
    (leftMulSubgroup G).map (MulAut.conj (MulAut.toPerm G α)).toMonoidHom = leftMulSubgroup G := by
  ext σ; simp only [Subgroup.mem_map, mem_leftMulSubgroup_iff]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    refine ⟨α g, Equiv.Perm.ext fun x ↦ ?_⟩
    change α g * x = α (g * α.symm x); simp
  · rintro ⟨h, rfl⟩
    refine ⟨Equiv.mulLeft (α.symm h), ⟨α.symm h, rfl⟩, Equiv.Perm.ext fun x ↦ ?_⟩
    change α (α.symm h * α.symm x) = h * x; simp [← map_mul]

private lemma leftMulSubgroup_map_conj_mulLeft_eq {G : Type*} [Group G] (c : G) :
    (leftMulSubgroup G).map (MulAut.conj (Equiv.mulLeft c)).toMonoidHom = leftMulSubgroup G := by
  ext σ; simp only [Subgroup.mem_map, mem_leftMulSubgroup_iff]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨c * g * c⁻¹, Equiv.Perm.ext fun x ↦ by
      simp [MulAut.conj_apply, Equiv.Perm.mul_apply, mul_assoc]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨Equiv.mulLeft (c⁻¹ * h * c), ⟨c⁻¹ * h * c, rfl⟩, Equiv.Perm.ext fun x ↦ by
      simp [MulAut.conj_apply, Equiv.Perm.mul_apply, mul_assoc]⟩

/-- **Babai's regular-subgroup conjugacy criterion**: a group `G` is a DCI-group if and only if
for every connection set `S` and every permutation `φ : Equiv.Perm G` conjugating
`leftMulSubgroup G` into `Digraph.cayleyAutSubgroup G S`, some automorphism
`ψ ∈ Digraph.cayleyAutSubgroup G S` conjugates `φ⁻¹ * L(G) * φ` back to `L(G)`. -/
theorem isDCIGroup_iff_forall_conj_leftMulSubgroup (G : Type*) [Group G] :
    IsDCIGroup G ↔
      ∀ (S : Set G) (φ : Equiv.Perm G),
        (leftMulSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤ Digraph.cayleyAutSubgroup G S →
        ∃ ψ ∈ Digraph.cayleyAutSubgroup G S,
          (leftMulSubgroup G).map (MulAut.conj (ψ * φ⁻¹)).toMonoidHom = leftMulSubgroup G := by
  constructor
  · intro hG S φ hsub
    let T : Set G := {s : G | (Digraph.cayley G S).Adj (φ⁻¹ 1) (φ⁻¹ s)}
    have hΦ (x y : G) : (Digraph.cayley G T).Adj (φ x) (φ y) ↔ (Digraph.cayley G S).Adj x y := by
      have hrel := hsub ⟨Equiv.mulLeft (φ x), ⟨φ x, rfl⟩, rfl⟩ (φ⁻¹ 1) (φ⁻¹ ((φ x)⁻¹ * φ y))
      have h1 : φ (φ⁻¹ 1) = 1 := by simp [Equiv.Perm.inv_def]
      have h2 : φ (φ⁻¹ ((φ x)⁻¹ * φ y)) = (φ x)⁻¹ * φ y := by simp [Equiv.Perm.inv_def]
      have h3 (z : G) : φ⁻¹ (φ z) = z := by simp [Equiv.Perm.inv_def]
      change (Digraph.cayley G S).Adj (φ⁻¹ (φ x * φ (φ⁻¹ 1)))
          (φ⁻¹ (φ x * φ (φ⁻¹ ((φ x)⁻¹ * φ y)))) ↔
        (Digraph.cayley G S).Adj (φ⁻¹ 1) (φ⁻¹ ((φ x)⁻¹ * φ y)) at hrel
      rw [h1, h2, mul_one, mul_inv_cancel_left, h3, h3] at hrel
      simpa only [Digraph.cayley_adj, T, Set.mem_ofPred_eq] using hrel.symm
    obtain ⟨α, hα⟩ := hG S T ⟨⟨φ, hΦ _ _⟩⟩
    refine ⟨(MulAut.toPerm G α)⁻¹ * φ, fun x y ↦ ?_, ?_⟩
    · have h1 : (Digraph.cayley G S).Adj (α.symm (φ x)) (α.symm (φ y)) ↔
          (Digraph.cayley G (α '' S)).Adj (φ x) (φ y) := by
        simpa [Equiv.Perm.mul_apply, MulAut.toPerm] using ((Digraph.cayleyMulAutIso α S).map_rel_iff
          (a := α.symm (φ x)) (b := α.symm (φ y))).symm
      change (Digraph.cayley G S).Adj (α.symm (φ x)) (α.symm (φ y)) ↔ (Digraph.cayley G S).Adj x y
      rw [hα] at h1; exact h1.trans (hΦ x y)
    · rw [mul_assoc, mul_inv_cancel, mul_one, ← map_inv]
      exact leftMulSubgroup_map_conj_mulAut_eq α⁻¹
  · intro h S T ⟨Φ⟩
    let φ : Equiv.Perm G := Φ.toEquiv
    have hsub :
        (leftMulSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤ Digraph.cayleyAutSubgroup G S := by
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩ x y
      have hm := (Φ.map_rel_iff (a := φ⁻¹ (g * φ x)) (b := φ⁻¹ (g * φ y))).symm
      change (Digraph.cayley G S).Adj (φ⁻¹ (g * φ x)) (φ⁻¹ (g * φ y)) ↔
        (Digraph.cayley G T).Adj (φ (φ⁻¹ (g * φ x))) (φ (φ⁻¹ (g * φ y))) at hm
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hm
      exact hm.trans (((Digraph.cayleyLeftMulIso G T g).map_rel_iff).trans Φ.map_rel_iff)
    obtain ⟨ψ, hψ_mem, hψ_conj⟩ := h S φ hsub
    let τ : Equiv.Perm G := φ * ψ⁻¹
    have hτ_conj : (leftMulSubgroup G).map (MulAut.conj τ).toMonoidHom = leftMulSubgroup G := by
      have hc : (leftMulSubgroup G).map (MulAut.conj τ).toMonoidHom =
          (leftMulSubgroup G).map (MulAut.conj (τ * (ψ * φ⁻¹))).toMonoidHom := by
        conv_lhs => rw [← hψ_conj]
        rw [Subgroup.map_map]; rfl
      rw [hc, show τ * (ψ * φ⁻¹) = 1 by simp [τ, mul_assoc], map_one]; ext; simp
    let c : G := (τ 1)⁻¹; let σ : Equiv.Perm G := Equiv.mulLeft c * τ
    have hσ_one : σ 1 = 1 := by simp [σ, c]
    have hσ_iso (x y : G) : (Digraph.cayley G T).Adj (σ x) (σ y) ↔ (Digraph.cayley G S).Adj x y :=
      ((Digraph.cayleyLeftMulIso G T c).map_rel_iff).trans
        (Φ.map_rel_iff.trans ((Digraph.cayleyAutSubgroup G S).inv_mem hψ_mem x y))
    have hσ_conj : (leftMulSubgroup G).map (MulAut.conj σ).toMonoidHom = leftMulSubgroup G := by
      rw [show σ = Equiv.mulLeft c * τ from rfl, map_mul]
      change (leftMulSubgroup G).map ((MulAut.conj (Equiv.mulLeft c)).toMonoidHom.comp
        (MulAut.conj τ).toMonoidHom) = leftMulSubgroup G
      rw [← Subgroup.map_map, hτ_conj]; exact leftMulSubgroup_map_conj_mulLeft_eq c
    let α : MulAut G := ⟨σ, fun g h ↦ by
      obtain ⟨b, hb⟩ := show MulAut.conj σ (Equiv.mulLeft g) ∈ leftMulSubgroup G from
        hσ_conj ▸ ⟨Equiv.mulLeft g, ⟨g, rfl⟩, rfl⟩
      have hb1 : b = σ g := by
        simpa [Equiv.Perm.mul_apply, σ.symm_apply_eq.mpr hσ_one.symm] using DFunLike.congr_fun hb 1
      subst hb1; simpa [Equiv.Perm.mul_apply] using (DFunLike.congr_fun hb (σ h)).symm⟩
    refine ⟨α, ?_⟩; ext t
    refine ⟨fun ⟨s, hs, hst⟩ ↦ hst ▸ ?_, fun ht ↦ ⟨σ⁻¹ t, ?_, σ.apply_symm_apply t⟩⟩
    · have hadj : (Digraph.cayley G T).Adj (σ 1) (σ s) :=
        (hσ_iso 1 s).mpr (by simpa [Digraph.cayley_adj] using hs)
      rw [hσ_one] at hadj; change (Digraph.cayley G T).Adj 1 (α s) at hadj
      simpa [Digraph.cayley_adj] using hadj
    · simpa [Digraph.cayley_adj] using
        (hσ_iso 1 (σ⁻¹ t)).mp (by simpa [hσ_one, Digraph.cayley_adj] using ht)

/-- Sufficient subgroup-conjugacy form of Babai's criterion inside `Digraph.cayleyAutSubgroup G S`.
-/
theorem isDCIGroup_of_forall_conj_in_cayleyAutSubgroup {G : Type*} [Group G]
    (h : ∀ (S : Set G) (φ : Equiv.Perm G),
      (leftMulSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤ Digraph.cayleyAutSubgroup G S →
      ∃ ψ : Digraph.cayleyAutSubgroup G S,
        (((leftMulSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom).subgroupOf
            (Digraph.cayleyAutSubgroup G S)).map (MulAut.conj ψ).toMonoidHom =
          (leftMulSubgroup G).subgroupOf (Digraph.cayleyAutSubgroup G S)) :
    IsDCIGroup G := by
  rw [isDCIGroup_iff_forall_conj_leftMulSubgroup]
  intro S φ hle; obtain ⟨ψ, hψ⟩ := h S φ hle; refine ⟨ψ.val, ψ.property, ?_⟩
  ext σ; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hgR : φ⁻¹ * g * φ ∈ (leftMulSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom := ⟨g, hg, rfl⟩
    have hmem : MulAut.conj ψ ⟨φ⁻¹ * g * φ, hle hgR⟩ ∈
        (leftMulSubgroup G).subgroupOf (Digraph.cayleyAutSubgroup G S) := by
      rw [← hψ]; exact ⟨⟨φ⁻¹ * g * φ, hle hgR⟩, hgR, rfl⟩
    have hmem' : (ψ.val * (φ⁻¹ * g * φ) * ψ.val⁻¹) ∈ leftMulSubgroup G := hmem
    simpa [mul_assoc] using hmem'
  · intro hσ
    have hσ' : ⟨σ, leftMulSubgroup_le_cayleyAutSubgroup G S hσ⟩ ∈
        (leftMulSubgroup G).subgroupOf (Digraph.cayleyAutSubgroup G S) := hσ
    rw [← hψ] at hσ'; obtain ⟨⟨r, _⟩, ⟨l, hl, rfl⟩, hreq⟩ := hσ'
    exact ⟨l, hl, by simpa [mul_assoc] using congrArg Subtype.val hreq⟩

/-- Every subsingleton (trivial) group is a DCI-group. -/
theorem isDCIGroup_of_subsingleton {G : Type*} [Group G] [Subsingleton G] : IsDCIGroup G := by
  intro S T ⟨φ⟩; refine ⟨1, ?_⟩; ext x; rw [Subsingleton.elim x 1]
  simpa using Digraph.one_mem_iff_of_cayleyIso φ

/-- **Babai's prime-order DCI theorem**: every finite group of prime order is a DCI-group. -/
theorem babai_isDCIGroup_of_natCard_prime {G : Type*} [Group G] [Finite G]
    (hp : (Nat.card G).Prime) : IsDCIGroup G := by
  classical
  have : Fact (Nat.card G).Prime := ⟨hp⟩
  let p := Nat.card G
  apply isDCIGroup_of_forall_conj_in_cayleyAutSubgroup
  intro S φ hle
  let A := Digraph.cayleyAutSubgroup G S
  let R := (leftMulSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom
  have hcardL : Nat.card ((leftMulSubgroup G).subgroupOf A) = p :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (leftMulSubgroup_le_cayleyAutSubgroup G S)).toEquiv).trans
      (Nat.card_congr (mulEquivLeftMulSubgroup G).symm.toEquiv)
  have hcardR : Nat.card (R.subgroupOf A) = p := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,
      Subgroup.card_map_of_injective (MulAut.conj φ⁻¹).injective]
    exact Nat.card_congr (mulEquivLeftMulSubgroup G).symm.toEquiv
  have hnotdvdA : ¬ p ^ 2 ∣ Nat.card A := fun hdvd ↦ by
    have hperm := hdvd.trans (Subgroup.card_subgroup_dvd_card A)
    rw [Nat.card_perm, ← Nat.mul_factorial_pred hp.ne_zero, sq] at hperm
    exact Nat.not_le_of_lt (Nat.sub_lt hp.pos Nat.one_pos)
      (hp.dvd_factorial.mp ((Nat.mul_dvd_mul_iff_left hp.pos).mp hperm))
  have hfac_eq : (Nat.card A).factorization p = 1 := by
    have hge1 : 1 ≤ (Nat.card A).factorization p := (hp.dvd_iff_one_le_factorization
      Nat.card_pos.ne').mp (by simpa [hcardL] using
      Subgroup.card_subgroup_dvd_card ((leftMulSubgroup G).subgroupOf A))
    have hlt2 : (Nat.card A).factorization p < 2 := by
      by_contra hge2; push Not at hge2
      exact hnotdvdA ((pow_dvd_pow p hge2).trans (Nat.ordProj_dvd (Nat.card A) p))
    omega
  have hpow : p ^ (Nat.card A).factorization p = p := by rw [hfac_eq, pow_one]
  let P₁ : Sylow p A := Sylow.ofCard (R.subgroupOf A) (hcardR.trans hpow.symm)
  let P₂ : Sylow p A := Sylow.ofCard ((leftMulSubgroup G).subgroupOf A) (hcardL.trans hpow.symm)
  have : Finite (Sylow p A) :=
    Finite.of_injective (fun P : Sylow p A ↦ (P : Set A)) SetLike.coe_injective
  obtain ⟨ψ, hψ⟩ := MulAction.exists_smul_eq A P₁ P₂
  refine ⟨ψ, ?_⟩
  have hsub := congrArg (fun P : Sylow p A ↦ (P : Subgroup A)) hψ
  rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hsub
  change Subgroup.map (MulAut.conj ψ).toMonoidHom (R.subgroupOf A) =
    (leftMulSubgroup G).subgroupOf A at hsub
  exact hsub

/-- For every prime `p`, `Multiplicative (ZMod p)` is a DCI-group. -/
theorem isDCIGroup_multiplicative_zmod_prime {p : ℕ} (hp : p.Prime) :
    IsDCIGroup (Multiplicative (ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card (Multiplicative (ZMod p)) = p :=
    (Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod p) ≃ ZMod p)).trans
      (Nat.card_zmod p)
  exact babai_isDCIGroup_of_natCard_prime (by rwa [hcard])

end BabaiCriterion
end Group

section CosetHelpers

private lemma quotientGroup_mk_out_inv_mul_mem {G : Type*} [Group G] (K : Subgroup G) (x : G) :
    (QuotientGroup.mk (s := K) x).out⁻¹ * x ∈ K := by
  rw [← QuotientGroup.eq, QuotientGroup.out_eq']

private noncomputable def cosetRem {G : Type*} [Group G] (K : Subgroup G) (x : G) : K :=
  ⟨(QuotientGroup.mk (s := K) x).out⁻¹ * x, quotientGroup_mk_out_inv_mul_mem K x⟩

private noncomputable def cosetSwapFun {G : Type*} [Group G] (K₁ K₂ : Subgroup G)
    (eQ : (G ⧸ K₁) ≃ (G ⧸ K₂)) (eK : K₁ ≃ K₂) (x : G) : G :=
  (eQ (QuotientGroup.mk x)).out * (eK (cosetRem K₁ x)).val

private lemma cosetSwapFun_mk {G : Type*} [Group G] (K₁ K₂ : Subgroup G)
    (eQ : (G ⧸ K₁) ≃ (G ⧸ K₂)) (eK : K₁ ≃ K₂) (x : G) :
    QuotientGroup.mk (s := K₂) (cosetSwapFun K₁ K₂ eQ eK x) = eQ (QuotientGroup.mk x) := by
  dsimp only [cosetSwapFun]; rw [QuotientGroup.mk_mul_of_mem _
      (eK _).property, QuotientGroup.out_eq']

private lemma cosetSwapFun_left_inv {G : Type*} [Group G] (K₁ K₂ : Subgroup G)
    (eQ : (G ⧸ K₁) ≃ (G ⧸ K₂)) (eK : K₁ ≃ K₂) (x : G) :
    cosetSwapFun K₂ K₁ eQ.symm eK.symm (cosetSwapFun K₁ K₂ eQ eK x) = x := by
  have hmk := cosetSwapFun_mk K₁ K₂ eQ eK x
  have hsub : cosetRem K₂ (cosetSwapFun K₁ K₂ eQ eK x) = eK (cosetRem K₁ x) := by
    apply Subtype.ext; dsimp only [cosetRem, cosetSwapFun] at *; rw [hmk, inv_mul_cancel_left]
  change (eQ.symm (QuotientGroup.mk (cosetSwapFun K₁ K₂ eQ eK x))).out *
    (eK.symm (cosetRem K₂ (cosetSwapFun K₁ K₂ eQ eK x))).val = x
  rw [hmk, hsub, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact mul_inv_cancel_left _ x

private noncomputable def cosetSwapEquiv {G : Type*} [Group G] (K₁ K₂ : Subgroup G)
    (eQ : (G ⧸ K₁) ≃ (G ⧸ K₂)) (eK : K₁ ≃ K₂) : G ≃ G where
  toFun := cosetSwapFun K₁ K₂ eQ eK; invFun := cosetSwapFun K₂ K₁ eQ.symm eK.symm
  left_inv := cosetSwapFun_left_inv K₁ K₂ eQ eK
  right_inv := cosetSwapFun_left_inv K₂ K₁ eQ.symm eK.symm

private lemma cosetSwapEquiv_inv_mul_mem_iff {G : Type*} [Group G] (K₁ K₂ : Subgroup G)
    (eQ : (G ⧸ K₁) ≃ (G ⧸ K₂)) (eK : K₁ ≃ K₂) (x y : G) :
    (cosetSwapEquiv K₁ K₂ eQ eK x)⁻¹ * cosetSwapEquiv K₁ K₂ eQ eK y ∈ K₂ ↔ x⁻¹ * y ∈ K₁ := by
  change (cosetSwapFun K₁ K₂ eQ eK x)⁻¹ * cosetSwapFun K₁ K₂ eQ eK y ∈ K₂ ↔ x⁻¹ * y ∈ K₁
  rw [← QuotientGroup.eq, ← QuotientGroup.eq, cosetSwapFun_mk, cosetSwapFun_mk]
  exact eQ.apply_eq_iff_eq

private lemma cosetSwapEquiv_inv_mul_of_mem {G : Type*} [Group G] (K₁ K₂ : Subgroup G)
    (eQ : (G ⧸ K₁) ≃ (G ⧸ K₂)) (eK : K₁ ≃ K₂) {x y : G} (hxy : x⁻¹ * y ∈ K₁) :
    (cosetSwapEquiv K₁ K₂ eQ eK x)⁻¹ * cosetSwapEquiv K₁ K₂ eQ eK y =
      ((eK (cosetRem K₁ x))⁻¹ * eK (cosetRem K₁ y)).val := by
  have h1 : (eQ (QuotientGroup.mk x)).out = (eQ (QuotientGroup.mk y)).out := by
    rw [QuotientGroup.eq.mpr hxy]
  change (cosetSwapFun K₁ K₂ eQ eK x)⁻¹ * cosetSwapFun K₁ K₂ eQ eK y = _
  dsimp only [cosetSwapFun]
  rw [mul_inv_rev, mul_assoc, ← mul_assoc _ (eQ _).out, h1, inv_mul_cancel, one_mul]; rfl

private lemma cosetRem_inv_mul_cancel {G : Type*} [Group G] (K : Subgroup G) {x y : G}
    (hxy : x⁻¹ * y ∈ K) : ((cosetRem K x)⁻¹ * cosetRem K y : K).val = x⁻¹ * y := by
  change ((QuotientGroup.mk (s := K) x).out⁻¹ * x)⁻¹ *
    ((QuotientGroup.mk (s := K) y).out⁻¹ * y) = x⁻¹ * y
  rw [QuotientGroup.eq.mpr hxy, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

end CosetHelpers

namespace Digraph

/-- For every element `b : G`, `cayley G {b}` is isomorphic to `cayley G {b⁻¹}`. -/
noncomputable def cayleySingletonInvIso (G : Type*) [Group G] (b : G) :
    (cayley G {b}).Iso (cayley G {b⁻¹}) where
  toEquiv := cosetSwapEquiv (Subgroup.zpowers b) (Subgroup.zpowers b) (Equiv.refl _)
    (Equiv.inv (Subgroup.zpowers b))
  map_rel_iff' := fun {x y} ↦ by
    simp only [cayley_adj, Set.mem_singleton_iff]
    by_cases hmem : x⁻¹ * y ∈ Subgroup.zpowers b
    · have hinv := cosetSwapEquiv_inv_mul_of_mem (Subgroup.zpowers b) (Subgroup.zpowers b)
        (Equiv.refl _) (Equiv.inv (Subgroup.zpowers b)) hmem
      have hcomm : (((cosetRem (Subgroup.zpowers b) x)⁻¹)⁻¹ *
          (cosetRem (Subgroup.zpowers b) y)⁻¹ : Subgroup.zpowers b) =
          ((cosetRem (Subgroup.zpowers b) x)⁻¹ * cosetRem (Subgroup.zpowers b) y)⁻¹ := by
        rw [inv_inv, mul_inv_rev, inv_inv, mul_comm']
      have hEq : (cosetSwapEquiv (Subgroup.zpowers b) (Subgroup.zpowers b) (Equiv.refl _)
          (Equiv.inv (Subgroup.zpowers b)) x)⁻¹ *
          cosetSwapEquiv (Subgroup.zpowers b) (Subgroup.zpowers b) (Equiv.refl _)
          (Equiv.inv (Subgroup.zpowers b)) y = (x⁻¹ * y)⁻¹ := by
        rw [hinv, ← cosetRem_inv_mul_cancel (Subgroup.zpowers b) hmem]
        exact congrArg Subtype.val hcomm
      change _ = b⁻¹ ↔ _; rw [hEq, inv_inj]
    · have hmem' : (cosetSwapEquiv (Subgroup.zpowers b) (Subgroup.zpowers b) (Equiv.refl _)
          (Equiv.inv (Subgroup.zpowers b)) x)⁻¹ *
          cosetSwapEquiv (Subgroup.zpowers b) (Subgroup.zpowers b) (Equiv.refl _)
          (Equiv.inv (Subgroup.zpowers b)) y ∉ Subgroup.zpowers b := by
        rwa [cosetSwapEquiv_inv_mul_mem_iff]
      exact iff_of_false (fun h ↦ hmem' (h ▸ Subgroup.inv_mem _ (Subgroup.mem_zpowers b)))
        (fun h ↦ hmem (h ▸ Subgroup.mem_zpowers b))

/-- `Digraph.cayleySingletonInvIso` is its own inverse on `G`. -/
@[simp] theorem cayleySingletonInvIso_symm_apply (G : Type*) [Group G] (b x : G) :
    (cayleySingletonInvIso G b).symm x = cayleySingletonInvIso G b x := by rfl

end Digraph

namespace Group
section EqualOrderAndSingleton

/-- In a DCI-group `G`, every element `b : G` can be mapped to `b⁻¹` by a group automorphism. -/
theorem IsDCIGroup.exists_mulAut_apply_eq_inv {G : Type*} [Group G] (hG : IsDCIGroup G)
    (b : G) : ∃ α : MulAut G, α b = b⁻¹ := by
  obtain ⟨α, hα⟩ := hG {b} {b⁻¹} ⟨Digraph.cayleySingletonInvIso G b⟩
  rw [Set.image_singleton, Set.singleton_eq_singleton_iff] at hα; exact ⟨α, hα⟩

/-- In a finite CI-group `G`, any two subgroups of equal cardinality lie in the same
`MulAut G`-orbit. -/
theorem IsCIGroup.exists_mulAut_map_subgroup_eq_of_natCard_eq {G : Type*} [Group G] [Finite G]
    (hG : IsCIGroup G) {H₁ H₂ : Subgroup G} (hcard : Nat.card H₁ = Nat.card H₂) :
    ∃ α : MulAut G, H₁.map α.toMonoidHom = H₂ := by
  classical
  cases nonempty_fintype G
  have hQcard : Nat.card (G ⧸ H₁) = Nat.card (G ⧸ H₂) := by
    have h2 := H₂.card_eq_card_quotient_mul_card_subgroup
    rw [H₁.card_eq_card_quotient_mul_card_subgroup, hcard] at h2
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h2
  let eQ : (G ⧸ H₁) ≃ (G ⧸ H₂) :=
    Fintype.equivOfCardEq (by simpa only [← Nat.card_eq_fintype_card] using hQcard)
  let eK : H₁ ≃ H₂ :=
    Fintype.equivOfCardEq (by simpa only [← Nat.card_eq_fintype_card] using hcard)
  let φ : (Digraph.cayley G (H₁ : Set G)).Iso (Digraph.cayley G (H₂ : Set G)) :=
    { toEquiv := cosetSwapEquiv H₁ H₂ eQ eK
      map_rel_iff' := fun {x y} ↦ by
        simpa only [RelIso.coe_fn_toEquiv, Digraph.cayley_adj, SetLike.mem_coe] using
          cosetSwapEquiv_inv_mul_mem_iff H₁ H₂ eQ eK x y }
  obtain ⟨α, hα⟩ := hG (H₁ : Set G) (H₂ : Set G) (by ext x; simp) (by ext x; simp) ⟨φ⟩
  exact ⟨α, SetLike.coe_injective (by simpa [Subgroup.coe_map] using hα)⟩

/-- In a finite DCI-group `G`, any two subgroups of equal cardinality lie in the same
`MulAut G`-orbit. -/
theorem IsDCIGroup.exists_mulAut_map_subgroup_eq_of_natCard_eq {G : Type*} [Group G] [Finite G]
    (hG : IsDCIGroup G) {H₁ H₂ : Subgroup G} (hcard : Nat.card H₁ = Nat.card H₂) :
    ∃ α : MulAut G, H₁.map α.toMonoidHom = H₂ :=
  hG.isCIGroup.exists_mulAut_map_subgroup_eq_of_natCard_eq hcard

/-- In a finite CI-group `G`, any two subgroups of equal cardinality are isomorphic. -/
theorem IsCIGroup.nonempty_mulEquiv_of_natCard_eq {G : Type*} [Group G] [Finite G]
    (hG : IsCIGroup G) {H₁ H₂ : Subgroup G} (hcard : Nat.card H₁ = Nat.card H₂) :
    Nonempty (H₁ ≃* H₂) := by
  obtain ⟨α, hα⟩ := hG.exists_mulAut_map_subgroup_eq_of_natCard_eq hcard
  exact ⟨(α.subgroupMap H₁).trans (MulEquiv.subgroupCongr hα)⟩

/-- In a finite DCI-group `G`, any two subgroups of equal cardinality are isomorphic. -/
theorem IsDCIGroup.nonempty_mulEquiv_of_natCard_eq {G : Type*} [Group G] [Finite G]
    (hG : IsDCIGroup G) {H₁ H₂ : Subgroup G} (hcard : Nat.card H₁ = Nat.card H₂) :
    Nonempty (H₁ ≃* H₂) :=
  hG.isCIGroup.nonempty_mulEquiv_of_natCard_eq hcard

end EqualOrderAndSingleton

section SubgroupHeredity

private lemma subgroup_closure_or_compl_eq_top {H : Type*} [Group H] (S : Set H) :
    Subgroup.closure S = ⊤ ∨ Subgroup.closure Sᶜ = ⊤ := by
  by_contra h; push Not at h
  have h1 : ∃ x : H, x ∉ Subgroup.closure S := by
    by_contra hx; push Not at hx; exact h.1 ((Subgroup.eq_top_iff' _).mpr hx)
  have h2 : ∃ y : H, y ∉ Subgroup.closure Sᶜ := by
    by_contra hy; push Not at hy; exact h.2 ((Subgroup.eq_top_iff' _).mpr hy)
  obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2
  have hx' : x ∈ Subgroup.closure Sᶜ :=
    Subgroup.subset_closure fun hs ↦ hx (Subgroup.subset_closure hs)
  have hy' : y ∈ Subgroup.closure S := Subgroup.subset_closure (by
    by_contra hys; exact hy (Subgroup.subset_closure hys))
  by_cases hxy : x * y ∈ Subgroup.closure S
  · exact hx ((Subgroup.mul_mem_cancel_right _ hy').mp hxy)
  · exact hy ((Subgroup.mul_mem_cancel_left _ hx').mp
      (Subgroup.subset_closure fun hs ↦ hxy (Subgroup.subset_closure hs)))

private lemma closure_eq_top_of_cayleyIso {H : Type*} [Group H] [Finite H] {S T : Set H}
    (hS : Subgroup.closure S = ⊤) (φ : (Digraph.cayley H S).Iso (Digraph.cayley H T)) :
    Subgroup.closure T = ⊤ := by
  have hleft (a x y : H) (hxy : Relation.ReflTransGen (Digraph.cayley H S).Adj x y) :
      Relation.ReflTransGen (Digraph.cayley H S).Adj (a * x) (a * y) :=
    hxy.lift (a * ·) fun _ _ hadj ↦ (Digraph.cayleyLeftMulIso H S a).map_rel_iff.mpr hadj
  let R : Set H := {x : H | Relation.ReflTransGen (Digraph.cayley H S).Adj 1 x}
  have hmul (a b : H) (ha : a ∈ R) (hb : b ∈ R) : a * b ∈ R :=
    ha.trans (by simpa using hleft a 1 b hb)
  have hpow (a : H) (ha : a ∈ R) (n : ℕ) : a ^ n ∈ R := by
    induction n with
    | zero => rw [pow_zero]; exact Relation.ReflTransGen.refl
    | succ n ih => rw [pow_succ]; exact hmul _ a ih ha
  let Rsub : Subgroup H :=
    { carrier := R, one_mem' := .refl, mul_mem' := @hmul, inv_mem' := fun {a} ha ↦ by
        have h1 : a ^ (orderOf a - 1) * a = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
        rw [(eq_inv_of_mul_eq_one_left h1).symm]; exact hpow a ha (orderOf a - 1) }
  have htop : Rsub = ⊤ := top_le_iff.mp (hS ▸ (Subgroup.closure_le Rsub).mpr fun s hs ↦
    Relation.ReflTransGen.single (by simpa [Digraph.cayley_adj] using hs))
  have himp : ∀ {a b : H}, Relation.ReflTransGen (Digraph.cayley H T).Adj a b →
      a ∈ Subgroup.closure T → b ∈ Subgroup.closure T := by
    intro a b hab ha; induction hab with
    | refl => exact ha
    | @tail x y _ hxy ih =>
      rw [← mul_inv_cancel_left x y]
      exact Subgroup.mul_mem _ ih
        (Subgroup.subset_closure (by simpa [Digraph.cayley_adj] using hxy))
  rw [Subgroup.eq_top_iff']; intro v
  have hconn1 : Relation.ReflTransGen (Digraph.cayley H S).Adj (φ.symm 1) (φ.symm v) := by
    have hmem : (φ.symm 1)⁻¹ * φ.symm v ∈ Rsub := htop ▸ Subgroup.mem_top _
    simpa using hleft (φ.symm 1) 1 ((φ.symm 1)⁻¹ * φ.symm v) hmem
  have hr := hconn1.lift φ fun _ _ hadj ↦ φ.map_rel_iff.mpr hadj
  dsimp only [Function.onFun] at hr; simp only [RelIso.apply_symm_apply] at hr
  exact himp hr (Subgroup.one_mem _)

private noncomputable def extendSubgroupCayleyIso {G : Type*} [Group G] (H : Subgroup G)
    {S T : Set H} (φ : (Digraph.cayley H S).Iso (Digraph.cayley H T)) :
    (Digraph.cayley G (Subtype.val '' S)).Iso (Digraph.cayley G (Subtype.val '' T)) where
  toEquiv := cosetSwapEquiv H H (Equiv.refl _) φ.toEquiv
  map_rel_iff' := fun {x y} ↦ by
    simp only [Digraph.cayley_adj]
    by_cases hmem : x⁻¹ * y ∈ H
    · have hinv := cosetSwapEquiv_inv_mul_of_mem H H (Equiv.refl _) φ.toEquiv hmem
      have h1 : x⁻¹ * y ∈ Subtype.val '' S ↔
          (Digraph.cayley H S).Adj (cosetRem H x) (cosetRem H y) := by
        change x⁻¹ * y ∈ Subtype.val '' S ↔ (cosetRem H x)⁻¹ * cosetRem H y ∈ S
        rw [← cosetRem_inv_mul_cancel H hmem]
        exact Subtype.val_injective.mem_set_image
      have h2 : (cosetSwapEquiv H H (Equiv.refl _) φ.toEquiv x)⁻¹ *
          cosetSwapEquiv H H (Equiv.refl _) φ.toEquiv y ∈ Subtype.val '' T ↔
          (Digraph.cayley H T).Adj (φ (cosetRem H x)) (φ (cosetRem H y)) := by
        change _ ∈ Subtype.val '' T ↔ (φ (cosetRem H x))⁻¹ * φ (cosetRem H y) ∈ T
        rw [hinv]
        change ((φ (cosetRem H x))⁻¹ * φ (cosetRem H y) : H).val ∈ Subtype.val '' T ↔ _
        exact Subtype.val_injective.mem_set_image
      rw [h1, h2]; exact φ.map_rel_iff
    · have hmem' : (cosetSwapEquiv H H (Equiv.refl _) φ.toEquiv x)⁻¹ *
          cosetSwapEquiv H H (Equiv.refl _) φ.toEquiv y ∉ H := by
        rwa [cosetSwapEquiv_inv_mul_mem_iff]
      exact iff_of_false (fun ⟨t, _, ht⟩ ↦ hmem' (ht ▸ t.property)) (fun ⟨s, _, hs⟩ ↦ hmem
          (hs ▸ s.property))

private lemma restrict_mulAut_of_image_generating {G : Type*} [Group G] (H : Subgroup G)
    {S T : Set H} (hS : Subgroup.closure S = ⊤) (hT : Subgroup.closure T = ⊤)
    (α : MulAut G) (hα : α '' (Subtype.val '' S) = Subtype.val '' T) :
    ∃ β : MulAut H, β '' S = T := by
  have hcl (U : Set H) (hU : Subgroup.closure U = ⊤) : H = Subgroup.closure (Subtype.val '' U) := by
    have hm := congrArg (Subgroup.map H.subtype) hU
    rw [MonoidHom.map_closure, Subgroup.map_top, H.range_subtype] at hm; exact hm.symm
  have hmap : H.map α.toMonoidHom = H := by
    conv_lhs => rw [hcl S hS]
    rw [MonoidHom.map_closure, MulEquiv.coe_toMonoidHom, hα, ← hcl T hT]
  have hmem : ∀ h : H, α h.val ∈ H := fun h ↦ by
    have hm := Subgroup.mem_map_of_mem α.toMonoidHom h.property; rwa [hmap] at hm
  have hmem_inv : ∀ h : H, α.symm h.val ∈ H := fun h ↦ by
    have hm : h.val ∈ H.map α.toMonoidHom := by rw [hmap]; exact h.property
    obtain ⟨x, hx, hxy⟩ := hm; simpa [← hxy] using hx
  let β : MulAut H :=
    { toFun := fun h ↦ ⟨α h.val, hmem h⟩, invFun := fun h ↦ ⟨α.symm h.val, hmem_inv h⟩
      left_inv := fun h ↦ Subtype.ext (α.symm_apply_apply h.val)
      right_inv := fun h ↦ Subtype.ext (α.apply_symm_apply h.val)
      map_mul' := fun a b ↦ Subtype.ext (map_mul α a.val b.val) }
  refine ⟨β, Set.image_injective.mpr Subtype.coe_injective ?_⟩
  ext g; simpa [β, Set.image_image] using congrArg (g ∈ ·) hα

private lemma subgroup_cayley_hereditary_step {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (P : Set H → Prop) (hPc : ∀ {U : Set H}, P U → P Uᶜ)
    (hG : ∀ S T : Set H, P S → P T →
      Nonempty ((Digraph.cayley G (Subtype.val '' S)).Iso (Digraph.cayley G (Subtype.val '' T))) →
      ∃ α : MulAut G, α '' (Subtype.val '' S) = Subtype.val '' T)
    {S T : Set H} (hPS : P S) (hPT : P T) (φ : (Digraph.cayley H S).Iso (Digraph.cayley H T)) :
    ∃ β : MulAut H, β '' S = T := by
  rcases subgroup_closure_or_compl_eq_top S with hS | hSc
  · have hT := closure_eq_top_of_cayleyIso hS φ
    obtain ⟨α, hα⟩ := hG S T hPS hPT ⟨extendSubgroupCayleyIso H φ⟩
    exact restrict_mulAut_of_image_generating H hS hT α hα
  · have hTc := closure_eq_top_of_cayleyIso hSc (Digraph.cayleyComplIso φ)
    obtain ⟨α, hα⟩ := hG Sᶜ Tᶜ (hPc hPS) (hPc hPT)
      ⟨extendSubgroupCayleyIso H (Digraph.cayleyComplIso φ)⟩
    obtain ⟨β, hβ⟩ := restrict_mulAut_of_image_generating H hSc hTc α hα
    exact ⟨β, by rwa [Set.image_compl_eq β.bijective, compl_inj_iff] at hβ⟩

private lemma image_val_inv_eq {G : Type*} [Group G] (H : Subgroup G) {S : Set H}
    (hS : S⁻¹ = S) : (Subtype.val '' S)⁻¹ = Subtype.val '' S := by
  ext g; refine ⟨fun ⟨s, hs, hgs⟩ ↦ ⟨s⁻¹, hS ▸ Set.inv_mem_inv.mpr hs,
    by rw [← inv_inv g, ← hgs]; simp⟩, fun ⟨s, hs, hgs⟩ ↦ ⟨s⁻¹, hS ▸ Set.inv_mem_inv.mpr hs,
    by rw [← inv_inv s, ← hgs]; simp⟩⟩

/-- Every subgroup of a finite DCI-group is a DCI-group. -/
theorem IsDCIGroup.subgroup {G : Type*} [Group G] [Finite G] (hG : IsDCIGroup G)
    (H : Subgroup G) : IsDCIGroup H := fun _ _ ⟨φ⟩ ↦
  subgroup_cayley_hereditary_step H (fun _ ↦ True) (fun _ ↦ trivial)
    (fun S T _ _ h ↦ hG (Subtype.val '' S) (Subtype.val '' T) h) trivial trivial φ

/-- Every subgroup of a finite CI-group is a CI-group. -/
theorem IsCIGroup.subgroup {G : Type*} [Group G] [Finite G] (hG : IsCIGroup G)
    (H : Subgroup G) : IsCIGroup H := fun _ _ hS hT ⟨φ⟩ ↦
  subgroup_cayley_hereditary_step H (fun U ↦ U⁻¹ = U)
    (fun {U} hU ↦ by ext x; simp only [Set.mem_inv, Set.mem_compl_iff]; rw [← Set.mem_inv, hU])
    (fun S T hUS hUT h ↦ hG (Subtype.val '' S) (Subtype.val '' T)
      (image_val_inv_eq H hUS) (image_val_inv_eq H hUT) h) hS hT φ

end SubgroupHeredity
end Group

namespace Digraph
section KleinFourSwitch

private lemma inv_eq_self_of_orderOf_two {G : Type*} [Group G] {a : G} (ha : orderOf a = 2) :
    a⁻¹ = a :=
  (eq_inv_of_mul_eq_one_left (by simpa [sq, ha] using pow_orderOf_eq_one a)).symm

private lemma kleinFour_identities {G : Type*} [Group G] {u t : G}
    (hu : orderOf u = 2) (ht : orderOf t = 2) (hut : Commute u t) :
    u * u = 1 ∧ t * t = 1 ∧ t * u = u * t ∧ u * (u * t) = t ∧ t * (u * t) = u ∧
      (u * t) * u = t ∧ (u * t) * t = u ∧ (u * t) * (u * t) = 1 := by
  have hu2 : u * u = 1 := by simpa [sq, hu] using pow_orderOf_eq_one u
  have ht2 : t * t = 1 := by simpa [sq, ht] using pow_orderOf_eq_one t
  have htu : t * u = u * t := hut.symm
  have h_u_ut : u * (u * t) = t := by rw [← mul_assoc, hu2, one_mul]
  have h_t_ut : t * (u * t) = u := by rw [← mul_assoc, htu, mul_assoc, ht2, mul_one]
  exact ⟨hu2, ht2, htu, h_u_ut, h_t_ut, by rw [mul_assoc, htu, ← mul_assoc, hu2, one_mul],
    by rw [mul_assoc, ht2, mul_one], by rw [mul_assoc, h_t_ut, hu2]⟩

private lemma kleinFour_closure_mem {G : Type*} [Group G] {u t : G}
    (hu : orderOf u = 2) (ht : orderOf t = 2) (hut : Commute u t)
    {v : G} (hv : v ∈ Subgroup.closure ({u, t} : Set G)) :
    v = 1 ∨ v = u ∨ v = t ∨ v = u * t := by
  obtain ⟨hu2, ht2, htu, h_u_ut, h_t_ut, h_ut_u, h_ut_t, h_ut_ut⟩ := kleinFour_identities hu ht hut
  let V4 : Subgroup G :=
    { carrier := {x : G | x = 1 ∨ x = u ∨ x = t ∨ x = u * t}, one_mem' := .inl rfl
      mul_mem' := fun {a b} ha hb ↦ by
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with hb | hb | hb | hb <;>
          simp only [Set.mem_ofPred_eq, hb, mul_one, one_mul, hu2, ht2, htu, h_u_ut, h_t_ut,
            h_ut_u, h_ut_t, h_ut_ut, true_or, or_true]
      inv_mem' := fun {a} ha ↦ by
        rcases ha with ha | ha | ha | ha <;>
          simp [ha, inv_eq_self_of_orderOf_two hu, inv_eq_self_of_orderOf_two ht,
            (eq_inv_of_mul_eq_one_left h_ut_ut).symm] }
  refine (Subgroup.closure_le V4).mpr ?_ hv
  rintro x (rfl | rfl)
  · simp [V4]
  · simp [V4]

private def kleinFourSwitchFun {G : Type*} [Group G] [DecidableEq G] (u t v : G) : G :=
  if v = t ∨ v = u * t then u * v else v

private lemma kleinFourSwitchFun_eval {G : Type*} [Group G] [DecidableEq G] {u t : G}
    (hu : orderOf u = 2) (ht : orderOf t = 2) (hne : u ≠ t) :
    kleinFourSwitchFun u t 1 = 1 ∧ kleinFourSwitchFun u t u = u ∧
      kleinFourSwitchFun u t t = u * t ∧ kleinFourSwitchFun u t (u * t) = t := by
  have hu1 : u ≠ 1 := fun h ↦ by simp [h] at hu
  have ht1 : t ≠ 1 := fun h ↦ by simp [h] at ht
  have hu2 : u * u = 1 := by simpa [sq, hu] using pow_orderOf_eq_one u
  have hut1 : u * t ≠ 1 := fun h ↦
    hne ((eq_inv_of_mul_eq_one_left h).trans (inv_eq_self_of_orderOf_two ht))
  have hutu : u * t ≠ u := fun h ↦ ht1 (mul_left_cancel (h.trans (mul_one u).symm))
  have hutt : u * t ≠ t := fun h ↦ hu1 (mul_right_cancel (h.trans (one_mul t).symm))
  exact ⟨by simp [kleinFourSwitchFun, ht1.symm, hut1.symm],
    by simp [kleinFourSwitchFun, hne, hutu.symm], by simp [kleinFourSwitchFun],
    by simp [kleinFourSwitchFun, hutt, ← mul_assoc, hu2]⟩

private lemma kleinFourSwitchFun_invol {G : Type*} [Group G] [DecidableEq G] {u t : G}
    (hu : orderOf u = 2) (ht : orderOf t = 2) (hut : Commute u t) (hne : u ≠ t)
    {v : G} (hv : v ∈ Subgroup.closure ({u, t} : Set G)) :
    kleinFourSwitchFun u t (kleinFourSwitchFun u t v) = v := by
  obtain ⟨h1, hu', ht', hut'⟩ := kleinFourSwitchFun_eval hu ht hne
  rcases kleinFour_closure_mem hu ht hut hv with hv | hv | hv | hv <;>
    simp only [hv, h1, hu', ht', hut']

private lemma kleinFourSwitchFun_mul {G : Type*} [Group G] [DecidableEq G] {u t : G}
    (hu : orderOf u = 2) (ht : orderOf t = 2) (hut : Commute u t) (hne : u ≠ t)
    {v₁ v₂ : G} (hv₁ : v₁ ∈ Subgroup.closure ({u, t} : Set G))
    (hv₂ : v₂ ∈ Subgroup.closure ({u, t} : Set G)) :
    kleinFourSwitchFun u t (v₁ * v₂) = kleinFourSwitchFun u t v₁ * kleinFourSwitchFun u t v₂ := by
  obtain ⟨hu2, ht2, htu, h_u_ut, h_t_ut, h_ut_u, h_ut_t, h_ut_ut⟩ := kleinFour_identities hu ht hut
  obtain ⟨h1, hu', ht', hut'⟩ := kleinFourSwitchFun_eval hu ht hne
  rcases kleinFour_closure_mem hu ht hut hv₁ with hv1 | hv1 | hv1 | hv1 <;>
    rcases kleinFour_closure_mem hu ht hut hv₂ with hv2 | hv2 | hv2 | hv2 <;>
    simp only [hv1, hv2, mul_one, one_mul, hu2, ht2, htu, h_u_ut, h_t_ut, h_ut_u, h_ut_t,
      h_ut_ut, h1, hu', ht', hut']

/-- **Klein-four double-coset switching**: if `u, t ∈ G` are distinct commuting involutions
(`orderOf u = 2`, `orderOf t = 2`) and `D` is disjoint from `⟨u, t⟩` and `(⟨u⟩, ⟨u⟩)`-bi-invariant,
then `cayley G (D ∪ {t})` is isomorphic to `cayley G (D ∪ {u * t})`. -/
noncomputable def cayleyKleinFourSwitchIso {G : Type*} [Group G] {u t : G}
    (hu : orderOf u = 2) (ht : orderOf t = 2) (hut : Commute u t) (hne : u ≠ t)
    {D : Set G} (hdisj : Disjoint D (Subgroup.closure ({u, t} : Set G) : Set G))
    (hleft : ∀ d ∈ D, u * d ∈ D) (hright : ∀ d ∈ D, d * u ∈ D) :
    (cayley G (D ∪ {t})).Iso (cayley G (D ∪ {u * t})) := by
  classical
  let V : Subgroup G := Subgroup.closure ({u, t} : Set G)
  have huV : u ∈ V := Subgroup.subset_closure (by simp)
  have htV : t ∈ V := Subgroup.subset_closure (by simp)
  have hutV : u * t ∈ V := V.mul_mem huV htV
  have hmem_sw : ∀ v ∈ V, kleinFourSwitchFun u t v ∈ V := fun v hv ↦ by
    dsimp [kleinFourSwitchFun]; split_ifs; exacts [V.mul_mem huV hv, hv]
  let eV : V ≃ V :=
    { toFun := fun v ↦ ⟨kleinFourSwitchFun u t v.val, hmem_sw v.val v.property⟩
      invFun := fun v ↦ ⟨kleinFourSwitchFun u t v.val, hmem_sw v.val v.property⟩
      left_inv := fun v ↦ Subtype.ext (kleinFourSwitchFun_invol hu ht hut hne v.property)
      right_inv := fun v ↦ Subtype.ext (kleinFourSwitchFun_invol hu ht hut hne v.property) }
  let Φ : Equiv.Perm G := cosetSwapEquiv V V (Equiv.refl _) eV
  have hΦ_invol : ∀ x : G, Φ (Φ x) = x :=
    fun x ↦ (cosetSwapEquiv V V (Equiv.refl _) eV).symm_apply_apply x
  have hΦ_mul : ∀ x : G, Φ x = x ∨ Φ x = x * u := by
    intro x
    change (QuotientGroup.mk (s := V) x).out *
      kleinFourSwitchFun u t ((QuotientGroup.mk (s := V) x).out⁻¹ * x) = x ∨
      (QuotientGroup.mk (s := V) x).out *
        kleinFourSwitchFun u t ((QuotientGroup.mk (s := V) x).out⁻¹ * x) = x * u
    dsimp [kleinFourSwitchFun]; split_ifs with h
    · right; have hcomm : u * ((QuotientGroup.mk (s := V) x).out⁻¹ * x) =
          (QuotientGroup.mk (s := V) x).out⁻¹ * x * u := by
        rcases h with h | h <;> rw [h]; exacts [hut.eq, by rw [mul_assoc, hut.eq, ← mul_assoc]]
      rw [hcomm, ← mul_assoc, mul_inv_cancel_left]
    · left; rw [mul_inv_cancel_left]
  have hD_fwd : ∀ x y : G, x⁻¹ * y ∈ D → (Φ x)⁻¹ * Φ y ∈ D := by
    have hu_inv : u⁻¹ = u := inv_eq_self_of_orderOf_two hu
    intro x y hxy; rcases hΦ_mul x with hx | hx <;> rcases hΦ_mul y with hy | hy
    · rw [hx, hy]; exact hxy
    · rw [hx, hy, ← mul_assoc]; exact hright _ hxy
    · rw [hx, hy, mul_inv_rev, hu_inv, mul_assoc]; exact hleft _ hxy
    · rw [hx, hy, mul_inv_rev, hu_inv]; simpa only [mul_assoc] using hright _ (hleft _ hxy)
  refine ⟨Φ, fun {x y} ↦ ?_⟩
  simp only [cayley_adj, Set.mem_union, Set.mem_singleton_iff]
  by_cases hmem : x⁻¹ * y ∈ V
  · have hmem' : (Φ x)⁻¹ * Φ y ∈ V :=
      (cosetSwapEquiv_inv_mul_mem_iff V V (Equiv.refl _) eV x y).mpr hmem
    obtain ⟨h1, _, ht', _⟩ := kleinFourSwitchFun_eval hu ht hne
    have h_inv_sw : (kleinFourSwitchFun u t (cosetRem V x).val)⁻¹ =
        kleinFourSwitchFun u t (cosetRem V x).val⁻¹ := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← kleinFourSwitchFun_mul hu ht hut hne (V.inv_mem (cosetRem V x).property)
          (cosetRem V x).property,
        inv_mul_cancel, h1]
    have hΦ_diff : (Φ x)⁻¹ * Φ y = kleinFourSwitchFun u t (x⁻¹ * y) := by
      change (cosetSwapEquiv V V (Equiv.refl _) eV x)⁻¹ *
        cosetSwapEquiv V V (Equiv.refl _) eV y = kleinFourSwitchFun u t (x⁻¹ * y)
      rw [cosetSwapEquiv_inv_mul_of_mem V V (Equiv.refl _) eV hmem]
      change (kleinFourSwitchFun u t (cosetRem V x).val)⁻¹ *
          kleinFourSwitchFun u t (cosetRem V y).val = kleinFourSwitchFun u t (x⁻¹ * y)
      rw [h_inv_sw, ← kleinFourSwitchFun_mul hu ht hut hne (V.inv_mem (cosetRem V x).property)
        (cosetRem V y).property, show (cosetRem V x).val⁻¹ * (cosetRem V y).val = x⁻¹ * y from
        cosetRem_inv_mul_cancel V hmem]
    have ht_iff : kleinFourSwitchFun u t (x⁻¹ * y) = u * t ↔ x⁻¹ * y = t :=
      ⟨fun heq ↦ by
        have h' := congrArg (kleinFourSwitchFun u t) heq
        rwa [kleinFourSwitchFun_invol hu ht hut hne hmem, ← ht',
          kleinFourSwitchFun_invol hu ht hut hne htV] at h', fun heq ↦ by rw [heq, ht']⟩
    rw [eq_false (Set.disjoint_right.mp hdisj hmem),
      eq_false (Set.disjoint_right.mp hdisj hmem'), false_or, false_or, hΦ_diff, ht_iff]
  · have hmem' : (Φ x)⁻¹ * Φ y ∉ V := by
      rwa [cosetSwapEquiv_inv_mul_mem_iff V V (Equiv.refl _) eV x y]
    simp only [show x⁻¹ * y ≠ t from fun h ↦ hmem (h ▸ htV),
      show (Φ x)⁻¹ * Φ y ≠ u * t from fun h ↦ hmem' (h ▸ hutV), or_false]
    exact ⟨fun h ↦ by have h' := hD_fwd (Φ x) (Φ y) h; rwa [hΦ_invol, hΦ_invol] at h', hD_fwd x y⟩

/-- `Digraph.cayleyKleinFourSwitchIso` is its own inverse on `G`. -/
@[simp] theorem cayleyKleinFourSwitchIso_symm_apply {G : Type*} [Group G] {u t : G}
    (hu : orderOf u = 2) (ht : orderOf t = 2) (hut : Commute u t) (hne : u ≠ t)
    {D : Set G} (hdisj : Disjoint D (Subgroup.closure ({u, t} : Set G) : Set G))
    (hleft : ∀ d ∈ D, u * d ∈ D) (hright : ∀ d ∈ D, d * u ∈ D) (x : G) :
    (cayleyKleinFourSwitchIso hu ht hut hne hdisj hleft hright).symm x =
      cayleyKleinFourSwitchIso hu ht hut hne hdisj hleft hright x := by rfl

end KleinFourSwitch
end Digraph
