module

public import PaperLib.Algebra.Group.Subgroup.RatLocalizedSubgroup
public import PaperLib.GroupTheory.Quotient.Hopfian
public import PaperLib.GroupTheory.Torsion.PrimaryDecomposition
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Data.Rat.Encodable
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Co-Hopfian Groups, Product Splitting, Prüfer $p^\infty$-Subgroups, and Direct Indecomposability

Co-Hopfian groups (`Group.IsCoHopfian`, `AddGroup.IsCoHopfian`) complementing `Group.IsHopfian`
and `AddGroup.IsHopfian` (`PaperLib.GroupTheory.Quotient.Hopfian`), quotient/subgroup
characterizations, product obstructions and coprime/torsion-free splitting, Prüfer $p^\infty$-group
subgroup dichotomy (`H = ⊤ ∨ Finite H`), co-Hopficity, and non-Hopficity, and directly
indecomposable groups (`Group.IsDirectlyIndecomposable`, `AddGroup.IsDirectlyIndecomposable`)
bridged to `TauCeti.IsIndecomposableModule ℤ` with essential intersection and cyclic $p$-socle
criteria applied to `ℚ`, `Rat.PruferGroup p`, and `ZMod (p ^ k)`.

## Main declarations
- `Group.IsCoHopfian`, `AddGroup.IsCoHopfian`, `Group.isHopfian_iff_quotient`,
  `Group.isCoHopfian_iff_subgroup`, `Group.instIsCoHopfianOfFinite`: co-Hopfian mixins, quotient
  and subgroup characterizations, and finite co-Hopfian instance.
- `Group.not_isHopfian_of_mulEquiv_prod`, `Group.not_isCoHopfian_of_mulEquiv_prod`,
  `Group.isHopfian_prod_iff_of_areCoprimeMulTorsion`,
  `Group.isCoHopfian_prod_iff_of_areCoprimeMulTorsion`,
  `AddGroup.isHopfian_directSum_iff_of_isPairwiseCoprimeAddTorsion`,
  `AddGroup.isCoHopfian_directSum_iff_of_isPairwiseCoprimeAddTorsion`,
  `AddGroup.isCoHopfian_prod_iff_of_isAddTorsion_of_isAddTorsionFree`: product obstructions,
  direct-factor descent, and coprime/torsion-by-torsion-free splitting.
- `Rat.pruferEquivPrimaryComponent`, `Rat.pruferGen`, `Rat.PruferGroup.instCountable`,
  `Rat.PruferGroup.eq_top_or_finite_addSubgroup`, `Rat.PruferGroup.isCoHopfian`,
  `Rat.PruferGroup.not_isHopfian`: Prüfer $p^\infty$-group structure, subgroup dichotomy,
  co-Hopficity, and non-Hopficity.
- `Group.IsDirectlyIndecomposable`, `AddGroup.IsDirectlyIndecomposable`,
  `Group.isDirectlyIndecomposable_iff_forall_mulEquiv_prod`,
  `AddCommGroup.isDirectlyIndecomposable_iff_isIndecomposableModule_int`,
  `AddCommGroup.isDirectlyIndecomposable_of_inf_ne_bot`,
  `AddCommGroup.isDirectlyIndecomposable_of_pSocle_eq_zmultiples`: direct indecomposability,
  product and `ℤ`-module characterizations, and essential/socle criteria (`ℚ`,
  `Rat.PruferGroup p`, `ZMod (p ^ k)`).

## References

* Sabri Najafi, Shaban Ghalandarzadeh, Arezou Ranjbar Nejad Esfahani, Fateme Olia,
  *$\phi$-$\delta$-$S$-primary submodule*, arXiv:2307.16175 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped DirectSum
universe u

section HopfianAndCoHopfian
/-- Mixin class asserting that an additive group $G$ is *co-Hopfian* (every injective additive
endomorphism is surjective). -/
class AddGroup.IsCoHopfian (G : Type*) [AddGroup G] : Prop where
  /-- Every injective additive endomorphism of $G$ is surjective. -/
  surjective_of_injective : ∀ f : G →+ G, Function.Injective f → Function.Surjective f

namespace Group
/-- Mixin class asserting that a group $G$ is *co-Hopfian* (every injective endomorphism is
surjective). -/
@[to_additive] class IsCoHopfian (G : Type*) [Group G] : Prop where
  /-- Every injective endomorphism of $G$ is surjective. -/
  surjective_of_injective : ∀ f : G →* G, Function.Injective f → Function.Surjective f

/-- A group $G$ is co-Hopfian if and only if every injective endomorphism of $G$ is surjective. -/
@[to_additive (attr := simp, grind =)
  /-- An additive group $G$ is co-Hopfian if and only if every injective additive endomorphism of
  $G$ is surjective. -/]
theorem isCoHopfian_iff (G : Type*) [Group G] :
    IsCoHopfian G ↔ ∀ f : G →* G, Function.Injective f → Function.Surjective f :=
  ⟨fun h ↦ h.surjective_of_injective, fun h ↦ ⟨h⟩⟩

section CongruenceAndCharacterizations
variable {G H : Type*} [Group G] [Group H]
/-- Co-Hopficity is invariant under multiplicative group isomorphisms. -/
@[to_additive /-- Co-Hopficity is invariant under additive group isomorphisms. -/]
theorem isCoHopfian_congr (e : G ≃* H) : IsCoHopfian G ↔ IsCoHopfian H := by
  simp only [isCoHopfian_iff]; refine ⟨fun hG f hf y ↦ ?_, fun hH f hf y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hG (e.symm.toMonoidHom.comp (f.comp e.toMonoidHom))
      (e.symm.injective.comp (hf.comp e.injective)) (e.symm y)
    exact ⟨e x, e.symm.injective hx⟩
  · obtain ⟨x, hx⟩ := hH (e.toMonoidHom.comp (f.comp e.symm.toMonoidHom))
      (e.injective.comp (hf.comp e.symm.injective)) (e y)
    exact ⟨e.symm x, e.injective hx⟩

/-- Normal-quotient characterization of Hopficity ($G / N \simeq^* G \implies N = \bot$). -/
@[to_additive /-- Quotient characterization of additive Hopficity. -/]
theorem isHopfian_iff_quotient :
    IsHopfian G ↔ ∀ (N : Subgroup G) [N.Normal], Nonempty (G ⧸ N ≃* G) → N = ⊥ := by
  rw [isHopfian_iff]
  refine ⟨fun hG N _ ⟨e⟩ ↦ eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr ?_, fun hq f hf ↦
    (MonoidHom.ker_eq_bot_iff f).mp (hq f.ker ⟨QuotientGroup.quotientKerEquivOfSurjective f hf⟩)⟩
  exact hG (e.toMonoidHom.comp (QuotientGroup.mk' N))
    (e.surjective.comp (QuotientGroup.mk'_surjective N))
    (by simp [(QuotientGroup.eq_one_iff x).mpr hx])

/-- Subgroup characterization of co-Hopficity: $G$ is co-Hopfian iff every subgroup $K \le G$
isomorphic to $G$ satisfies $K = \top$. -/
@[to_additive AddGroup.isCoHopfian_iff_subgroup
  /-- Subgroup characterization of additive co-Hopficity. -/]
theorem isCoHopfian_iff_subgroup :
    IsCoHopfian G ↔ ∀ K : Subgroup G, Nonempty (G ≃* K) → K = ⊤ := by
  rw [isCoHopfian_iff]
  refine ⟨fun hG K ⟨e⟩ ↦ (Subgroup.eq_top_iff' K).mpr fun x ↦ ?_, fun hs f hf ↦
    MonoidHom.range_eq_top.mp (hs f.range ⟨MulEquiv.ofBijective f.rangeRestrict
      ⟨fun _ _ hxy ↦ hf (congrArg Subtype.val hxy), f.rangeRestrict_surjective⟩⟩)⟩
  obtain ⟨y, hy⟩ := hG (K.subtype.comp e.toMonoidHom) (K.subtype_injective.comp e.injective) x
  exact hy ▸ (e y).property
end CongruenceAndCharacterizations
/-- Every finite group is co-Hopfian. -/
@[to_additive /-- Every finite additive group is co-Hopfian. -/]
instance (priority := 100) instIsCoHopfianOfFinite (G : Type*) [Group G] [Finite G] :
    IsCoHopfian G where
  surjective_of_injective _ hf := Finite.injective_iff_surjective.mp hf

section ObstructionsAndProducts
variable {G H : Type*} [Group G] [Group H]
/-- If $G \simeq^* H$ and $\varphi : G \to^* H$ is surjective and non-injective, then $G$ is not
Hopfian. -/
@[to_additive /-- Additive non-Hopficity from a surjective non-injective homomorphism. -/]
theorem not_isHopfian_of_surjective_not_injective (e : G ≃* H) {φ : G →* H}
    (hsurj : Function.Surjective φ) (hninj : ¬ Function.Injective φ) : ¬ IsHopfian G :=
  fun hG ↦ hninj fun _ _ hxy ↦
    hG.injective_of_surjective (φ := e.symm.toMonoidHom.comp φ)
      (e.symm.surjective.comp hsurj) (congrArg e.symm hxy)

/-- If $G \simeq^* H$ admits a surjective non-injective homomorphism $\varphi : G \to^* H$ and
$G \simeq^* \ker \varphi$, then $G$ is not co-Hopfian. -/
@[to_additive /-- Additive non-co-Hopficity when $G \simeq^+ H$ and $G \simeq^+ \ker \varphi$. -/]
theorem not_isCoHopfian_of_surjective_not_injective (e : G ≃* H) {φ : G →* H}
    (hsurj : Function.Surjective φ) (hninj : ¬ Function.Injective φ) (eker : G ≃* φ.ker) :
    ¬ IsCoHopfian G := fun hG ↦ by
  have htop : φ.ker = ⊤ := (isCoHopfian_iff_subgroup.mp hG) φ.ker ⟨eker⟩
  have : Subsingleton H := ⟨fun y₁ y₂ ↦ by
    obtain ⟨x₁, rfl⟩ := hsurj y₁; obtain ⟨x₂, rfl⟩ := hsurj y₂
    exact (MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top x₁)).trans
      (MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top x₂)).symm⟩
  have : Subsingleton G := e.toEquiv.subsingleton
  exact hninj fun x₁ x₂ _ ↦ Subsingleton.elim x₁ x₂

/-- If $G \simeq^* G \times H$ with $H$ nontrivial, then $G$ is not Hopfian. -/
@[to_additive AddGroup.not_isHopfian_of_addEquiv_prod
  /-- If $G \simeq^+ G \times H$ with $H$ nontrivial, then $G$ is not Hopfian. -/]
theorem not_isHopfian_of_mulEquiv_prod [Nontrivial H] (e : G ≃* G × H) : ¬ IsHopfian G :=
  fun hG ↦ by
    let f : G →* G := (MonoidHom.fst G H).comp e.toMonoidHom
    have hinj := hG.injective_of_surjective (φ := f) (Prod.fst_surjective.comp e.surjective)
    obtain ⟨y, hy⟩ := exists_ne (1 : H)
    exact hy (congrArg Prod.snd (e.symm.injective (hinj (a₁ := e.symm (1, y))
      (a₂ := e.symm (1, 1)) (by simp [f]))))

/-- If $G \simeq^* G \times H$ with $H$ nontrivial, then $G$ is not co-Hopfian. -/
@[to_additive AddGroup.not_isCoHopfian_of_addEquiv_prod
  /-- If $G \simeq^+ G \times H$ with $H$ nontrivial, then $G$ is not co-Hopfian. -/]
theorem not_isCoHopfian_of_mulEquiv_prod [Nontrivial H] (e : G ≃* G × H) : ¬ IsCoHopfian G :=
  fun hG ↦ by
    let f : G →* G := e.symm.toMonoidHom.comp (MonoidHom.inl G H)
    have hinj : Function.Injective f := e.symm.injective.comp (fun _ _ h ↦ congrArg Prod.fst h)
    obtain ⟨y, hy⟩ := exists_ne (1 : H)
    obtain ⟨x, hx⟩ := hG.surjective_of_injective f hinj (e.symm (1, y))
    exact hy (congrArg Prod.snd (e.symm.injective hx)).symm

/-- Left direct factor descent for `Group.IsHopfian`. -/
@[to_additive AddGroup.IsHopfian.of_prod_left
  /-- Left direct factor descent for `AddGroup.IsHopfian`. -/]
theorem IsHopfian.of_prod_left (h : IsHopfian (G × H)) : IsHopfian G where
  injective_of_surjective _ hf := ((MonoidHom.prodMap_injective_iff _ (.id H)).mp
    (h.injective_of_surjective (hf.prodMap Function.surjective_id))).1

/-- Right direct factor descent for `Group.IsHopfian`. -/
@[to_additive AddGroup.IsHopfian.of_prod_right
  /-- Right direct factor descent for `AddGroup.IsHopfian`. -/]
theorem IsHopfian.of_prod_right (h : IsHopfian (G × H)) : IsHopfian H where
  injective_of_surjective _ hf := ((MonoidHom.prodMap_injective_iff (.id G) _).mp
    (h.injective_of_surjective (Function.surjective_id.prodMap hf))).2

/-- Left direct factor descent for `Group.IsCoHopfian`. -/
@[to_additive AddGroup.IsCoHopfian.of_prod_left
  /-- Left direct factor descent for `AddGroup.IsCoHopfian`. -/]
theorem IsCoHopfian.of_prod_left (h : IsCoHopfian (G × H)) : IsCoHopfian G where
  surjective_of_injective f hf := ((MonoidHom.prodMap_surjective_iff f (.id H)).mp
    (h.surjective_of_injective _ (hf.prodMap Function.injective_id))).1

/-- Right direct factor descent for `Group.IsCoHopfian`. -/
@[to_additive AddGroup.IsCoHopfian.of_prod_right
  /-- Right direct factor descent for `AddGroup.IsCoHopfian`. -/]
theorem IsCoHopfian.of_prod_right (h : IsCoHopfian (G × H)) : IsCoHopfian H where
  surjective_of_injective f hf := ((MonoidHom.prodMap_surjective_iff (.id G) f).mp
    (h.surjective_of_injective _ (Function.injective_id.prodMap hf))).2

/-- For periodic groups $G, H$ of coprime element orders, $G \times H$ is Hopfian iff both $G$ and
$H$ are Hopfian. -/
@[to_additive /-- Additive coprime periodic product splitting for `AddGroup.IsHopfian`. -/]
theorem isHopfian_prod_iff_of_areCoprimeMulTorsion (hGH : AreCoprimeMulTorsion G H) :
    IsHopfian (G × H) ↔ IsHopfian G ∧ IsHopfian H := by
  refine ⟨fun h ↦ ⟨h.of_prod_left, h.of_prod_right⟩, fun ⟨hG, hH⟩ ↦ ⟨fun θ hθ ↦ ?_⟩⟩
  rw [MonoidHom.eq_prodMap_of_coprime_orderOf hGH hGH.symm θ] at hθ ⊢
  obtain ⟨h₁, h₂⟩ := (MonoidHom.prodMap_surjective_iff _ _).mp hθ
  exact (MonoidHom.prodMap_injective_iff _ _).mpr
    ⟨hG.injective_of_surjective h₁, hH.injective_of_surjective h₂⟩

/-- For periodic groups $G, H$ of coprime element orders, $G \times H$ is co-Hopfian iff both $G$
and $H$ are co-Hopfian. -/
@[to_additive /-- Additive coprime periodic product splitting for `AddGroup.IsCoHopfian`. -/]
theorem isCoHopfian_prod_iff_of_areCoprimeMulTorsion (hGH : AreCoprimeMulTorsion G H) :
    IsCoHopfian (G × H) ↔ IsCoHopfian G ∧ IsCoHopfian H := by
  refine ⟨fun h ↦ ⟨h.of_prod_left, h.of_prod_right⟩, fun ⟨hG, hH⟩ ↦ ⟨fun θ hθ ↦ ?_⟩⟩
  rw [MonoidHom.eq_prodMap_of_coprime_orderOf hGH hGH.symm θ] at hθ ⊢
  obtain ⟨h₁, h₂⟩ := (MonoidHom.prodMap_injective_iff _ _).mp hθ
  exact (MonoidHom.prodMap_surjective_iff _ _).mpr
    ⟨hG.surjective_of_injective _ h₁, hH.surjective_of_injective _ h₂⟩
end ObstructionsAndProducts
end Group

namespace AddGroup
/-- For a pairwise-coprime family $(A_i)_{i \in \iota}$ of periodic additive commutative groups,
$\bigoplus_{i \in \iota} A_i$ is Hopfian if and only if every summand $A_i$ is Hopfian. -/
theorem isHopfian_directSum_iff_of_isPairwiseCoprimeAddTorsion {ι : Type*} {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (hA : IsPairwiseCoprimeAddTorsion A) :
    IsHopfian (⨁ i, A i) ↔ ∀ i, IsHopfian (A i) := by
  classical
  have hAB : ∀ i j, i ≠ j → AreCoprimeAddTorsion (A i) (A j) :=
    fun i j hij ↦ ⟨hA.1 i, hA.1 j, hA.2 hij⟩
  refine ⟨fun h i ↦ ⟨fun f hf ↦ ?_⟩, fun h ↦ ⟨fun θ hθ ↦ ?_⟩⟩
  · let F : ∀ j, A j →+ A j := fun j ↦ if hji : j = i then hji ▸ f else .id (A j)
    have hsurj : Function.Surjective (DirectSum.map F) :=
      (DirectSum.map_surjective F).mpr fun j ↦ by
        dsimp only [F]; split_ifs with hji; · exact hji ▸ hf
        · exact Function.surjective_id
    simpa [F] using (DirectSum.map_injective F).mp (h.injective_of_surjective hsurj) i
  · rw [((directSumAddMonoidHomEquiv hAB).left_inv θ).symm] at hθ ⊢
    have hsurj := (DirectSum.map_surjective _).mp hθ
    exact (DirectSum.map_injective _).mpr fun i ↦ (h i).injective_of_surjective (hsurj i)

/-- For a pairwise-coprime family $(A_i)_{i \in \iota}$ of periodic additive commutative groups,
$\bigoplus_{i \in \iota} A_i$ is co-Hopfian if and only if every summand $A_i$ is co-Hopfian. -/
theorem isCoHopfian_directSum_iff_of_isPairwiseCoprimeAddTorsion {ι : Type*} {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (hA : IsPairwiseCoprimeAddTorsion A) :
    IsCoHopfian (⨁ i, A i) ↔ ∀ i, IsCoHopfian (A i) := by
  classical
  have hAB : ∀ i j, i ≠ j → AreCoprimeAddTorsion (A i) (A j) :=
    fun i j hij ↦ ⟨hA.1 i, hA.1 j, hA.2 hij⟩
  refine ⟨fun h i ↦ ⟨fun f hf ↦ ?_⟩, fun h ↦ ⟨fun θ hθ ↦ ?_⟩⟩
  · let F : ∀ j, A j →+ A j := fun j ↦ if hji : j = i then hji ▸ f else .id (A j)
    have hinj : Function.Injective (DirectSum.map F) :=
      (DirectSum.map_injective F).mpr fun j ↦ by
        dsimp only [F]; split_ifs with hji; · exact hji ▸ hf
        · exact Function.injective_id
    simpa [F] using (DirectSum.map_surjective F).mp (h.surjective_of_injective _ hinj) i
  · rw [((directSumAddMonoidHomEquiv hAB).left_inv θ).symm] at hθ ⊢
    have hinj := (DirectSum.map_injective _).mp hθ
    exact (DirectSum.map_surjective _).mpr fun i ↦ (h i).surjective_of_injective _ (hinj i)

/-- For any periodic additive commutative group $T$ and torsion-free additive commutative group $V$,
the direct product $T \times V$ is co-Hopfian if and only if both $T$ and $V$ are co-Hopfian. -/
theorem isCoHopfian_prod_iff_of_isAddTorsion_of_isAddTorsionFree {T V : Type*}
    [AddCommGroup T] [AddCommGroup V] (hT : IsAddTorsion T) [IsAddTorsionFree V] :
    IsCoHopfian (T × V) ↔ IsCoHopfian T ∧ IsCoHopfian V := by
  refine ⟨fun h ↦ ⟨h.of_prod_left, h.of_prod_right⟩, fun ⟨hcT, hcV⟩ ↦ ⟨fun θ hθ ↦ ?_⟩⟩
  have hθ_tor : ∀ t : T, (θ (t, 0)).2 = 0 := fun t ↦ (isOfFinAddOrder_iff_eq_zero _).mp
    (AddMonoidHom.isOfFinAddOrder ((AddMonoidHom.snd T V).comp (θ.comp (.inl T V))) (hT t))
  let α : T →+ T := (AddMonoidHom.fst T V).comp (θ.comp (.inl T V))
  have hθ_inl : ∀ t : T, θ (t, 0) = (α t, 0) := fun t ↦ Prod.ext rfl (hθ_tor t)
  have hα_inj : Function.Injective α := (injective_iff_map_eq_zero α).mpr fun t ht ↦
    congrArg Prod.fst ((injective_iff_map_eq_zero θ).mp hθ (t, 0) (by rw [hθ_inl, ht]; rfl))
  have hα_surj : Function.Surjective α := hcT.surjective_of_injective α hα_inj
  let δ : V →+ V := (AddMonoidHom.snd T V).comp (θ.comp (.inr T V))
  have hδ_inj : Function.Injective δ := (injective_iff_map_eq_zero δ).mpr fun v hv ↦ by
    obtain ⟨t₀, ht₀⟩ := hα_surj (θ (0, v)).1
    exact (congrArg Prod.snd (hθ ((hθ_inl t₀).trans (Prod.ext ht₀ hv.symm)))).symm
  rintro ⟨t, v⟩
  obtain ⟨v₀, hv₀⟩ := hcV.surjective_of_injective δ hδ_inj v
  obtain ⟨t₀, ht₀⟩ := hα_surj (t - (θ (0, v₀)).1)
  refine ⟨(t₀, v₀), ?_⟩
  have hdecomp : (t₀, v₀) = (t₀, (0 : V)) + ((0 : T), v₀) := by ext <;> simp
  rw [hdecomp, map_add, hθ_inl]
  exact Prod.ext (by dsimp; rw [ht₀, sub_add_cancel]) (by dsimp; rw [zero_add]; exact hv₀)
end AddGroup
end HopfianAndCoHopfian

section PruferAndStandardExamples
namespace Rat
/-- Canonical additive homomorphism from `Rat.PruferGroup p` into the $p$-primary component
$(\mathbb{Q}/\mathbb{Z})[p^\infty]$ induced by $\mathbb{Z}[1/p] \hookrightarrow \mathbb{Q}$. -/
def pruferToPrimaryComponent {p : ℕ} (hp : p.Prime) :
    PruferGroup p →+ AddCommGroup.primaryComponent (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) p :=
  (QuotientAddGroup.lift (intSubgroupInInvPrimes {p})
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp (addSubgroupInvPrime p).subtype)
    fun _ hx ↦ (QuotientAddGroup.eq_zero_iff _).mpr (mem_intSubgroupInInvPrimes.mp hx)).codRestrict
    (AddCommGroup.primaryComponent (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) p) fun z ↦ by
      obtain ⟨x, rfl⟩ := pruferQuotientMk_surjective p z
      obtain ⟨a, k, hx⟩ := (mem_addSubgroupInvPrime_iff_exists_div_pow hp).mp x.property
      refine ⟨k, ?_⟩
      change (p ^ k) • (QuotientAddGroup.mk (s := AddSubgroup.zmultiples (1 : ℚ)) (x : ℚ)) = 0
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      have hpk : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
      exact ⟨a, by rw [zsmul_one, hx, nsmul_eq_mul, Nat.cast_pow, mul_div_cancel₀ _ hpk]⟩

/-- Definitional unfolding of `Rat.pruferToPrimaryComponent` as the quotient lift from
$\mathbb{Z}[1/p]$ to $\mathbb{Q}/\mathbb{Z}$. -/
lemma pruferToPrimaryComponent_def {p : ℕ} (hp : p.Prime) (z : PruferGroup p) :
    (pruferToPrimaryComponent hp z : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) =
      QuotientAddGroup.lift (intSubgroupInInvPrimes {p})
        ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp
          (addSubgroupInvPrime p).subtype)
        (fun _ hx ↦ (QuotientAddGroup.eq_zero_iff _).mpr (mem_intSubgroupInInvPrimes.mp hx)) z :=
  rfl

/-- Evaluation of `Rat.pruferToPrimaryComponent` on a quotient class in `Rat.PruferGroup p`. -/
@[simp, grind =]
lemma coe_pruferToPrimaryComponent_pruferQuotientMk {p : ℕ} (hp : p.Prime)
    (x : addSubgroupInvPrime p) :
    (pruferToPrimaryComponent hp (pruferQuotientMk p x) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) =
      QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)) (x : ℚ) := rfl

/-- Canonical additive isomorphism
$\mathbb{Z}(p^\infty) \xrightarrow{\sim} (\mathbb{Q}/\mathbb{Z})[p^\infty]$ for prime $p$. -/
noncomputable def pruferEquivPrimaryComponent {p : ℕ} (hp : p.Prime) :
    PruferGroup p ≃+ AddCommGroup.primaryComponent (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) p :=
  AddEquiv.ofBijective (pruferToPrimaryComponent hp) <| by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_, fun ⟨y, k, hk⟩ ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := pruferQuotientMk_surjective p z
      rw [pruferQuotientMk_eq_zero_iff, mem_intSubgroupInInvPrimes]
      exact (QuotientAddGroup.eq_zero_iff (x : ℚ)).mp (congrArg Subtype.val hz)
    · obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_zmultiples_iff] at hk
      obtain ⟨a, ha⟩ := hk
      have hpk : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
      have ha' : (a : ℚ) = (p : ℚ) ^ k * q := by simpa [zsmul_one, nsmul_eq_mul] using ha
      exact ⟨pruferQuotientMk p ⟨q, (mem_addSubgroupInvPrime_iff_exists_div_pow hp).mpr
        ⟨a, k, by rw [ha', mul_div_cancel_left₀ _ hpk]⟩⟩, Subtype.ext rfl⟩

/-- The underlying additive homomorphism of `Rat.pruferEquivPrimaryComponent` is
`Rat.pruferToPrimaryComponent`. -/
lemma pruferEquivPrimaryComponent_def {p : ℕ} (hp : p.Prime) :
    (pruferEquivPrimaryComponent hp).toAddMonoidHom = pruferToPrimaryComponent hp := rfl

/-- Evaluation of `Rat.pruferEquivPrimaryComponent` on a quotient class in `Rat.PruferGroup p`. -/
@[simp, grind =]
theorem coe_pruferEquivPrimaryComponent_pruferQuotientMk {p : ℕ} (hp : p.Prime)
    (x : addSubgroupInvPrime p) :
    (pruferEquivPrimaryComponent hp (pruferQuotientMk p x) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) =
      QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)) (x : ℚ) := rfl

/-- Standard $p^k$-torsion generator $g_k = (1 / p^k) + \mathbb{Z}$ in `Rat.PruferGroup p` when $p$
is prime (and $0$ when $p$ is not prime). -/
def pruferGen (p k : ℕ) : PruferGroup p :=
  if hp : p.Prime then
    pruferQuotientMk p ⟨((p : ℚ) ^ k)⁻¹, inv_natCast_pow_mem_addSubgroupInvPrime hp k⟩
  else 0

/-- Definitional unfolding of `Rat.pruferGen p k`. -/
lemma pruferGen_def (p k : ℕ) :
    pruferGen p k = if hp : p.Prime then
      pruferQuotientMk p ⟨((p : ℚ) ^ k)⁻¹, inv_natCast_pow_mem_addSubgroupInvPrime hp k⟩
    else 0 := rfl

/-- Explicit quotient-class formula for `Rat.pruferGen p k` when $p$ is prime. -/
lemma pruferGen_of_prime {p : ℕ} (hp : p.Prime) (k : ℕ) :
    pruferGen p k =
      pruferQuotientMk p ⟨((p : ℚ) ^ k)⁻¹, inv_natCast_pow_mem_addSubgroupInvPrime hp k⟩ :=
  dite_eq_left hp

/-- The zeroth standard generator `Rat.pruferGen p 0` equals $0$. -/
@[simp, grind =]
lemma pruferGen_zero (p : ℕ) : pruferGen p 0 = 0 := by
  rw [pruferGen_def]; split_ifs with hp
  · rw [pruferQuotientMk_eq_zero_iff, mem_intSubgroupInInvPrimes, AddSubgroup.mem_zmultiples_iff]
    exact ⟨1, by simp⟩
  · rfl

/-- In `Rat.PruferGroup p`, $p^k \cdot g_k = 0$ for every $p, k \in \mathbb{N}$. -/
@[simp, grind =]
theorem pow_nsmul_pruferGen (p k : ℕ) : (p ^ k) • pruferGen p k = 0 := by
  rw [pruferGen_def]; split_ifs with hp
  · rw [← map_nsmul, pruferQuotientMk_eq_zero_iff, mem_intSubgroupInInvPrimes,
      AddSubgroup.mem_zmultiples_iff]
    have hpk : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
    exact ⟨1, by rw [one_zsmul, AddSubmonoidClass.coe_nsmul, nsmul_eq_mul, Nat.cast_pow,
      mul_inv_cancel₀ hpk]⟩
  · exact nsmul_zero _

/-- Compatibility relation $p \cdot g_{k+1} = g_k$ in `Rat.PruferGroup p` for prime $p$. -/
theorem p_nsmul_pruferGen_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    p • pruferGen p (k + 1) = pruferGen p k := by
  rw [pruferGen_of_prime hp, pruferGen_of_prime hp, ← map_nsmul]; congr 1; apply Subtype.ext
  change (p : ℚ) * ((p : ℚ) ^ (k + 1))⁻¹ = ((p : ℚ) ^ k)⁻¹
  rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), one_mul]

/-- Iterated compatibility $p^d \cdot g_{k+d} = g_k$ in `Rat.PruferGroup p` for prime $p$. -/
theorem pow_nsmul_pruferGen_add {p : ℕ} (hp : p.Prime) (k d : ℕ) :
    (p ^ d) • pruferGen p (k + d) = pruferGen p k := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, mul_nsmul', ← Nat.add_assoc, p_nsmul_pruferGen_succ hp, ih]

/-- For prime $p$, the socle generator $g_1 = (1/p) + \mathbb{Z}$ in `Rat.PruferGroup p` is
nonzero. -/
theorem pruferGen_one_ne_zero {p : ℕ} (hp : p.Prime) : pruferGen p 1 ≠ 0 := by
  rw [pruferGen_of_prime hp, Ne, pruferQuotientMk_eq_zero_iff, mem_intSubgroupInInvPrimes,
    AddSubgroup.mem_zmultiples_iff]
  rintro ⟨m, hm⟩
  have hm' : (m : ℚ) = (p : ℚ)⁻¹ := by simpa using hm
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpm : m * (p : ℤ) = 1 := by
    exact_mod_cast (by rw [hm', inv_mul_cancel₀ hp0] : (m : ℚ) * p = 1)
  have habs : (p : ℤ).natAbs = 1 :=
    Int.natAbs_eq_of_dvd_dvd ⟨m, by rw [mul_comm]; exact hpm.symm⟩ (one_dvd _)
  rw [Int.natAbs_natCast] at habs; exact hp.ne_one habs

/-- For prime $p$ and $k \in \mathbb{N}$, `Rat.pruferGen p k` has additive order $p^k$. -/
theorem addOrderOf_pruferGen {p : ℕ} (hp : p.Prime) (k : ℕ) :
    addOrderOf (pruferGen p k) = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  cases k with
  | zero => simp
  | succ k =>
    refine addOrderOf_eq_prime_pow (fun h0 ↦ pruferGen_one_ne_zero hp ?_)
      (pow_nsmul_pruferGen p (k + 1))
    rw [← pow_nsmul_pruferGen_add hp 1 k, Nat.add_comm 1 k, h0]
namespace PruferGroup
/-- For prime $p$, `Rat.PruferGroup p` is an additive $p$-group (`IsAddPGroup p`). -/
theorem isAddPGroup {p : ℕ} (hp : p.Prime) : IsAddPGroup p (PruferGroup p) :=
  fun x ↦ PruferGroup.exists_pow_smul_eq_zero hp x

/-- The Prüfer group `Rat.PruferGroup p` is countable for every $p \in \mathbb{N}$. -/
instance instCountable (p : ℕ) : Countable (PruferGroup p) :=
  (pruferQuotientMk_surjective p).countable

/-- For prime $p$, `Rat.PruferGroup p` is infinite. -/
theorem infinite {p : ℕ} (hp : p.Prime) : Infinite (PruferGroup p) :=
  Infinite.of_injective (fun k : ℕ ↦ pruferGen p k) fun j k hjk ↦
    Nat.pow_right_injective hp.two_le <|
      (addOrderOf_pruferGen hp j).symm.trans ((congrArg addOrderOf hjk).trans
        (addOrderOf_pruferGen hp k))

/-- Global `Infinite` instance on `Rat.PruferGroup p` under `[Fact p.Prime]`. -/
instance instInfinite (p : ℕ) [Fact p.Prime] : Infinite (PruferGroup p) :=
  infinite Fact.out
end PruferGroup
private lemma exists_nsmul_pruferGen_of_pow_nsmul_eq_zero {p : ℕ} (hp : p.Prime) {k : ℕ}
    {x : PruferGroup p} (hx : (p ^ k) • x = 0) :
    ∃ r : Fin (p ^ k), x = r.val • pruferGen p k := by
  obtain ⟨⟨q, hq⟩, rfl⟩ := pruferQuotientMk_surjective p x
  rw [← map_nsmul, pruferQuotientMk_eq_zero_iff, mem_intSubgroupInInvPrimes,
    AddSubgroup.mem_zmultiples_iff] at hx
  obtain ⟨a, ha⟩ := hx
  have ha_rat : (a : ℚ) = ((p : ℚ) ^ k) * q := by
    simpa [zsmul_one, AddSubmonoidClass.coe_nsmul, nsmul_eq_mul] using ha
  have hpk0 : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hq_eq : q = (a : ℚ) * ((p : ℚ) ^ k)⁻¹ := by
    rw [ha_rat, mul_right_comm, mul_inv_cancel₀ hpk0, one_mul]
  have hx_zsmul : pruferQuotientMk p ⟨q, hq⟩ = a • pruferGen p k := by
    rw [pruferGen_of_prime hp, ← map_zsmul]; congr 1; apply Subtype.ext
    simpa [zsmul_eq_mul] using hq_eq
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  let r : ℕ := (a % (p ^ k : ℕ)).toNat
  have hr_nonneg : 0 ≤ a % (p ^ k : ℕ) := Int.emod_nonneg a (Nat.cast_ne_zero.mpr hpk_pos.ne')
  have hr_lt : r < p ^ k :=
    (Int.toNat_lt hr_nonneg).mpr (Int.emod_lt_of_pos a (Nat.cast_pos.mpr hpk_pos))
  refine ⟨⟨r, hr_lt⟩, ?_⟩
  rw [hx_zsmul, ← Int.emod_add_mul_ediv a (p ^ k : ℕ), add_zsmul, mul_comm, mul_zsmul,
    natCast_zsmul, pow_nsmul_pruferGen, zsmul_zero, add_zero]
  change (a % (p ^ k : ℕ)) • pruferGen p k = r • pruferGen p k
  rw [← Int.toNat_of_nonneg hr_nonneg, natCast_zsmul]

/-- **Subgroup dichotomy for $\mathbb{Z}(p^\infty)$**: for prime $p$, every additive subgroup
$H \le \mathbb{Z}(p^\infty)$ is either all of $\mathbb{Z}(p^\infty)$ or finite. -/
theorem PruferGroup.eq_top_or_finite_addSubgroup {p : ℕ} (hp : p.Prime)
    (H : AddSubgroup (PruferGroup p)) : H = ⊤ ∨ Finite H := by
  by_cases h_all : ∀ k : ℕ, pruferGen p k ∈ H
  · left; rw [AddSubgroup.eq_top_iff']; intro x
    obtain ⟨k, hk⟩ := PruferGroup.exists_pow_smul_eq_zero hp x
    obtain ⟨r, rfl⟩ := exists_nsmul_pruferGen_of_pow_nsmul_eq_zero hp hk
    exact H.nsmul_mem (h_all k) r.val
  · right; push Not at h_all; obtain ⟨K, hK⟩ := h_all
    have hbound : ∀ x : H, (p ^ K) • (x : PruferGroup p) = 0 := by
      rintro ⟨x, hxH⟩; obtain ⟨r, hr⟩ := PruferGroup.exists_pow_smul_eq_zero hp x
      have hkill : ∀ s : ℕ, ∀ y ∈ H, (p ^ (K + s)) • y = 0 → (p ^ K) • y = 0 := by
        intro s; induction s with
        | zero => intro y _ hy; simpa using hy
        | succ s ih =>
          intro y hyH hy0
          obtain ⟨⟨m, _⟩, rfl⟩ := exists_nsmul_pruferGen_of_pow_nsmul_eq_zero hp hy0
          change (p ^ K) • (m • pruferGen p (K + s + 1)) = 0
          by_cases hdvd : p ∣ m
          · obtain ⟨q, hq⟩ := hdvd
            have hstep : m • pruferGen p (K + s + 1) = q • pruferGen p (K + s) := by
              rw [hq, mul_comm, mul_nsmul', p_nsmul_pruferGen_succ hp]
            rw [hstep]
            exact ih _ (hstep ▸ hyH) (by rw [nsmul_left_comm, pow_nsmul_pruferGen, nsmul_zero])
          · exfalso
            have hmem_mK : m • pruferGen p K ∈ H := by
              have hscale : (p ^ (s + 1)) • (m • pruferGen p (K + (s + 1))) = m • pruferGen p K :=
                by rw [nsmul_left_comm, pow_nsmul_pruferGen_add hp K (s + 1)]
              exact hscale ▸ H.nsmul_mem hyH (p ^ (s + 1))
            exact hK (AddSubgroup.mem_of_nsmul_mem_of_coprime hmem_mK
              ((pow_nsmul_pruferGen p K).symm ▸ H.zero_mem)
              (((hp.coprime_iff_not_dvd.mpr hdvd).symm).pow_right K))
      rcases le_or_gt r K with hle | hgt
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        rw [pow_add, mul_comm, mul_nsmul', hr, nsmul_zero]
      · exact hkill (r - K) x hxH (by rwa [Nat.add_sub_of_le hgt.le])
    let f : H → Fin (p ^ K) := fun x ↦
      Classical.choose (exists_nsmul_pruferGen_of_pow_nsmul_eq_zero hp (hbound x))
    refine Finite.of_injective f fun x y hxy ↦ Subtype.ext ?_
    have hx := Classical.choose_spec (exists_nsmul_pruferGen_of_pow_nsmul_eq_zero hp (hbound x))
    have hy := Classical.choose_spec (exists_nsmul_pruferGen_of_pow_nsmul_eq_zero hp (hbound y))
    exact hx.trans ((congrArg (fun r : Fin (p ^ K) ↦ r.val • pruferGen p K) hxy).trans hy.symm)
namespace PruferGroup
/-- For prime $p$, the Prüfer $p^\infty$-group $\mathbb{Z}(p^\infty)$ is co-Hopfian. -/
theorem isCoHopfian {p : ℕ} (hp : p.Prime) : AddGroup.IsCoHopfian (PruferGroup p) := by
  rw [AddGroup.isCoHopfian_iff_subgroup]; intro K ⟨e⟩
  rcases eq_top_or_finite_addSubgroup hp K with htop | hfin
  · exact htop
  · have : Infinite (PruferGroup p) := infinite hp
    exact (@not_finite (PruferGroup p) _ (Finite.of_equiv K e.symm.toEquiv)).elim

/-- `AddGroup.IsCoHopfian` instance on `Rat.PruferGroup p` under `[Fact p.Prime]`. -/
instance instIsCoHopfian (p : ℕ) [Fact p.Prime] :
    AddGroup.IsCoHopfian (PruferGroup p) := isCoHopfian Fact.out

/-- For prime $p$, the Prüfer $p^\infty$-group $\mathbb{Z}(p^\infty)$ is not Hopfian. -/
theorem not_isHopfian {p : ℕ} (hp : p.Prime) : ¬ AddGroup.IsHopfian (PruferGroup p) :=
  fun hG ↦ by
    let f : PruferGroup p →+ PruferGroup p := nsmulAddMonoidHom p
    have hsurj : Function.Surjective f := fun x ↦ PruferGroup.divisibleBy_nat hp p hp.ne_zero x
    exact pruferGen_one_ne_zero hp
      (hG.injective_of_surjective (φ := f) hsurj (by simpa [f] using pow_nsmul_pruferGen p 1))
end PruferGroup
end Rat

namespace AddGroup
/-- The additive group $\mathbb{Z}$ of integers is not co-Hopfian. -/
theorem not_isCoHopfian_int : ¬ IsCoHopfian ℤ := fun hZ ↦ by
  let f : ℤ →+ ℤ := nsmulAddMonoidHom 2
  have hinj : Function.Injective f := fun a b hab ↦ by
    change (2 : ℕ) • a = (2 : ℕ) • b at hab; rw [nsmul_eq_mul, nsmul_eq_mul] at hab; omega
  obtain ⟨k, hk⟩ := hZ.surjective_of_injective f hinj 1
  change (2 : ℕ) • k = 1 at hk; rw [nsmul_eq_mul] at hk; omega

/-- Every finite-dimensional $\mathbb{Q}$-vector space is Hopfian as an additive group. -/
theorem isHopfian_of_module_finite_rat (V : Type*) [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] : IsHopfian V where
  injective_of_surjective f hf :=
    (LinearMap.injective_iff_surjective (f := f.toRatLinearMap)).mpr hf

/-- Every finite-dimensional $\mathbb{Q}$-vector space is co-Hopfian as an additive group. -/
theorem isCoHopfian_of_module_finite_rat (V : Type*) [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] : IsCoHopfian V where
  surjective_of_injective f hf :=
    (LinearMap.injective_iff_surjective (f := f.toRatLinearMap)).mp hf

private def natSumUnitEquivNat : ℕ ⊕ Unit ≃ ℕ where
  toFun := Sum.elim Nat.succ fun _ ↦ 0
  invFun n := match n with | 0 => Sum.inr () | n + 1 => Sum.inl n
  left_inv x := by cases x <;> rfl
  right_inv n := by cases n <;> rfl

private noncomputable def finsuppUnitAddEquiv (A : Type*) [AddCommGroup A] : (Unit →₀ A) ≃+ A where
  toFun f := f ()
  invFun a := Finsupp.single () a
  left_inv f := Finsupp.ext fun _ ↦ by simp
  right_inv a := by simp
  map_add' f g := add_apply f g ()

private noncomputable def finsuppNatAddEquivProd (A : Type*) [AddCommGroup A] :
    (ℕ →₀ A) ≃+ (ℕ →₀ A) × A :=
  ((Finsupp.domLCongr (R := ℤ) (M := A) natSumUnitEquivNat.symm).trans
    (Finsupp.sumFinsuppLEquivProdFinsupp ℤ)).toAddEquiv.trans
    (AddEquiv.prodCongr (.refl (ℕ →₀ A)) (finsuppUnitAddEquiv A))

private noncomputable def directSumNatAddEquivProd (A : Type*) [AddCommGroup A] :
    (⨁ _ : ℕ, A) ≃+ (⨁ _ : ℕ, A) × A :=
  (finsuppLEquivDirectSum ℤ A ℕ).symm.toAddEquiv.trans
    ((finsuppNatAddEquivProd A).trans
      (AddEquiv.prodCongr (finsuppLEquivDirectSum ℤ A ℕ).toAddEquiv (.refl A)))

/-- For any nontrivial additive commutative group $A$, $\mathbb{N} \to_0 A$ is not Hopfian. -/
theorem not_isHopfian_finsupp_nat (A : Type*) [AddCommGroup A] [Nontrivial A] :
    ¬ IsHopfian (ℕ →₀ A) := not_isHopfian_of_addEquiv_prod (finsuppNatAddEquivProd A)

/-- For any nontrivial additive commutative group $A$, $\mathbb{N} \to_0 A$ is not co-Hopfian. -/
theorem not_isCoHopfian_finsupp_nat (A : Type*) [AddCommGroup A] [Nontrivial A] :
    ¬ IsCoHopfian (ℕ →₀ A) := not_isCoHopfian_of_addEquiv_prod (finsuppNatAddEquivProd A)

/-- For any nontrivial additive commutative group $A$, $\bigoplus_{n \in \mathbb{N}} A$ is not
Hopfian. -/
theorem not_isHopfian_directSum_nat (A : Type*) [AddCommGroup A] [Nontrivial A] :
    ¬ IsHopfian (⨁ _ : ℕ, A) := not_isHopfian_of_addEquiv_prod (directSumNatAddEquivProd A)

/-- For any nontrivial additive commutative group $A$, $\bigoplus_{n \in \mathbb{N}} A$ is not
co-Hopfian. -/
theorem not_isCoHopfian_directSum_nat (A : Type*) [AddCommGroup A] [Nontrivial A] :
    ¬ IsCoHopfian (⨁ _ : ℕ, A) := not_isCoHopfian_of_addEquiv_prod (directSumNatAddEquivProd A)

/-- Non-vacuity witness: there exists a nontrivial Hopfian additive commutative group. -/
theorem exists_isHopfian : ∃ (G : Type) (_ : AddCommGroup G) (_ : Nontrivial G), IsHopfian G :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance⟩

/-- Non-tautology witness: there exists a nontrivial non-Hopfian additive commutative group. -/
theorem exists_not_isHopfian :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Nontrivial G), ¬ IsHopfian G :=
  ⟨Rat.PruferGroup 2, inferInstance, Rat.PruferGroup.nontrivial Nat.prime_two,
    Rat.PruferGroup.not_isHopfian Nat.prime_two⟩

/-- Non-vacuity witness: there exists a nontrivial co-Hopfian additive commutative group. -/
theorem exists_isCoHopfian : ∃ (G : Type) (_ : AddCommGroup G) (_ : Nontrivial G), IsCoHopfian G :=
  ⟨Rat.PruferGroup 2, inferInstance, Rat.PruferGroup.nontrivial Nat.prime_two,
    Rat.PruferGroup.isCoHopfian Nat.prime_two⟩

/-- Non-tautology witness: there exists a nontrivial non-co-Hopfian additive commutative group. -/
theorem exists_not_isCoHopfian :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Nontrivial G), ¬ IsCoHopfian G :=
  ⟨ℤ, inferInstance, inferInstance, not_isCoHopfian_int⟩
end AddGroup

namespace Group
/-- Non-vacuity witness: there exists a nontrivial Hopfian group. -/
theorem exists_isHopfian : ∃ (G : Type) (_ : Group G) (_ : Nontrivial G), IsHopfian G :=
  ⟨Multiplicative ℤ, inferInstance, ⟨.ofAdd 0, .ofAdd 1, by decide⟩, inferInstance⟩

/-- Non-tautology witness: there exists a nontrivial group that is not Hopfian. -/
theorem exists_not_isHopfian : ∃ (G : Type) (_ : Group G) (_ : Nontrivial G), ¬ IsHopfian G :=
  ⟨Multiplicative (Rat.PruferGroup 2), inferInstance,
    (Equiv.nontrivial_congr Multiplicative.ofAdd.symm).mpr
      (Rat.PruferGroup.nontrivial Nat.prime_two),
    fun hG ↦ Rat.PruferGroup.not_isHopfian Nat.prime_two
      (Group.isHopfian_multiplicative_iff.mp hG)⟩

/-- Non-vacuity witness: there exists a nontrivial co-Hopfian group. -/
theorem exists_isCoHopfian : ∃ (G : Type) (_ : Group G) (_ : Nontrivial G), IsCoHopfian G :=
  ⟨Multiplicative (Rat.PruferGroup 2), inferInstance,
    (Equiv.nontrivial_congr Multiplicative.ofAdd.symm).mpr
      (Rat.PruferGroup.nontrivial Nat.prime_two),
    ⟨fun f hf ↦ (Rat.PruferGroup.isCoHopfian Nat.prime_two).surjective_of_injective
      (AddMonoidHom.toMultiplicative.symm f) hf⟩⟩

/-- Non-tautology witness: there exists a nontrivial group that is not co-Hopfian. -/
theorem exists_not_isCoHopfian : ∃ (G : Type) (_ : Group G) (_ : Nontrivial G), ¬ IsCoHopfian G :=
  ⟨Multiplicative ℤ, inferInstance, ⟨.ofAdd 0, .ofAdd 1, by decide⟩,
    fun hG ↦ AddGroup.not_isCoHopfian_int
      ⟨fun f hf ↦ hG.surjective_of_injective (AddMonoidHom.toMultiplicative f) hf⟩⟩
end Group
end PruferAndStandardExamples

section DirectlyIndecomposable
/-- A group $G$ is *directly indecomposable* if $G$ is nontrivial and whenever commuting subgroups
$H, K \le G$ satisfy $H \cap K = \{1\}$ and $H \sqcup K = \top$, either $H = \bot$ or $K = \bot$. -/
@[to_additive
  /-- An additive group $G$ is *directly indecomposable* if $G$ is nontrivial and has no nontrivial
  elementwise-commuting complementary additive subgroups. -/]
def Group.IsDirectlyIndecomposable (G : Type*) [Group G] : Prop :=
  Nontrivial G ∧ ∀ H K : Subgroup G, (∀ h ∈ H, ∀ k ∈ K, Commute h k) →
    H ⊓ K = ⊥ → H ⊔ K = ⊤ → H = ⊥ ∨ K = ⊥

/-- A group $G$ is directly indecomposable if and only if $G$ is nontrivial and has no nontrivial
elementwise-commuting complementary subgroups. -/
@[to_additive (attr := simp, grind =)
  /-- An additive group $G$ is directly indecomposable if and only if $G$ is nontrivial and has no
  nontrivial elementwise-commuting complementary additive subgroups. -/]
theorem Group.isDirectlyIndecomposable_iff (G : Type*) [Group G] :
    Group.IsDirectlyIndecomposable G ↔
      Nontrivial G ∧ ∀ H K : Subgroup G, (∀ h ∈ H, ∀ k ∈ K, Commute h k) →
        H ⊓ K = ⊥ → H ⊔ K = ⊤ → H = ⊥ ∨ K = ⊥ := Iff.rfl

@[to_additive]
private lemma Subgroup.exists_mul_eq_of_commute {G : Type*} [Group G] {H K : Subgroup G}
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) {x : G} (hx : x ∈ H ⊔ K) :
    ∃ h ∈ H, ∃ k ∈ K, h * k = x := by
  rw [Subgroup.sup_eq_closure] at hx; refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · rintro y (hyH | hyK)
    · exact ⟨y, hyH, 1, K.one_mem, mul_one y⟩
    · exact ⟨1, H.one_mem, y, hyK, one_mul y⟩
  · exact ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩
  · rintro _ _ _ _ ⟨h₁, hh₁, k₁, hk₁, rfl⟩ ⟨h₂, hh₂, k₂, hk₂, rfl⟩
    refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, k₁ * k₂, K.mul_mem hk₁ hk₂, ?_⟩
    calc (h₁ * h₂) * (k₁ * k₂) = h₁ * (h₂ * k₁) * k₂ := by simp only [mul_assoc]
      _ = h₁ * (k₁ * h₂) * k₂ := by rw [(hcomm h₂ hh₂ k₁ hk₁).eq]
      _ = (h₁ * k₁) * (h₂ * k₂) := by simp only [mul_assoc]
  · rintro _ _ ⟨h, hh, k, hk, rfl⟩
    exact ⟨h⁻¹, H.inv_mem hh, k⁻¹, K.inv_mem hk, by rw [mul_inv_rev, (hcomm h hh k hk).inv_inv.eq]⟩

@[to_additive]
private noncomputable def Subgroup.prodMulEquivOfCommute {G : Type*} [Group G] {H K : Subgroup G}
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) (hinf : H ⊓ K = ⊥) (hsup : H ⊔ K = ⊤) :
    H × K ≃* G :=
  let φ : H × K →* G :=
    { toFun := fun p ↦ p.1.val * p.2.val
      map_one' := mul_one 1
      map_mul' := fun p q ↦ by
        dsimp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
        calc (p.1.val * q.1.val) * (p.2.val * q.2.val)
            = p.1.val * (q.1.val * p.2.val) * q.2.val := by simp only [mul_assoc]
          _ = p.1.val * (p.2.val * q.1.val) * q.2.val := by
              rw [(hcomm q.1.val q.1.property p.2.val p.2.property).eq]
          _ = (p.1.val * p.2.val) * (q.1.val * q.2.val) := by simp only [mul_assoc] }
  MulEquiv.ofBijective φ
    ⟨(injective_iff_map_eq_one φ).mpr fun ⟨⟨h, hh⟩, ⟨k, hk⟩⟩ heq ↦ by
      change h * k = 1 at heq
      have hmem : h ∈ H ⊓ K := ⟨hh, mul_eq_one_iff_eq_inv.mp heq ▸ K.inv_mem hk⟩
      rw [hinf, Subgroup.mem_bot] at hmem
      exact Prod.ext (Subtype.ext hmem) (Subtype.ext (by simpa [hmem] using heq)),
    fun g ↦ by
      obtain ⟨h, hh, k, hk, rfl⟩ :=
        Subgroup.exists_mul_eq_of_commute hcomm (hsup ▸ Subgroup.mem_top g)
      exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩⟩

namespace Group
/-- Product decomposition characterization of direct indecomposability: $G$ is directly
indecomposable iff $G$ is nontrivial and every $G \simeq^* A \times B$ forces `Subsingleton A ∨
Subsingleton B`. -/
@[to_additive AddGroup.isDirectlyIndecomposable_iff_forall_addEquiv_prod
  /-- Product decomposition characterization of additive direct indecomposability. -/]
theorem isDirectlyIndecomposable_iff_forall_mulEquiv_prod {G : Type u} [Group G] :
    IsDirectlyIndecomposable G ↔
      Nontrivial G ∧ ∀ (A B : Type u) [Group A] [Group B],
        Nonempty (G ≃* A × B) → Subsingleton A ∨ Subsingleton B := by
  refine ⟨fun ⟨hnt, hind⟩ ↦ ⟨hnt, fun A B _ _ ⟨e⟩ ↦ ?_⟩,
    fun ⟨hnt, hprod⟩ ↦ ⟨hnt, fun H K hcomm hinf hsup ↦ ?_⟩⟩
  · let H : Subgroup G := (MonoidHom.inl A B).range.comap e.toMonoidHom
    let K : Subgroup G := (MonoidHom.inr A B).range.comap e.toMonoidHom
    have hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k := fun h ⟨a, ha⟩ k ⟨b, hb⟩ ↦ by
      rw [commute_iff_eq]; apply e.injective
      have ha' : e h = (a, 1) := ha.symm; have hb' : e k = (1, b) := hb.symm
      rw [map_mul, map_mul, ha', hb']; ext <;> simp
    have hinf : H ⊓ K = ⊥ := eq_bot_iff.mpr fun x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ Subgroup.mem_bot.mpr <|
      e.injective ((Prod.ext (by simpa using congrArg Prod.fst hb.symm)
        (by simpa using congrArg Prod.snd ha.symm)).trans (map_one e).symm)
    have hsup : H ⊔ K = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      have hx : x = e.symm (MonoidHom.inl A B (e x).1) * e.symm (MonoidHom.inr A B (e x).2) := by
        rw [← map_mul]; apply e.injective; rw [e.apply_symm_apply]; ext <;> simp
      rw [hx]
      exact Subgroup.mul_mem_sup ⟨(e x).1, (e.apply_symm_apply _).symm⟩
        ⟨(e x).2, (e.apply_symm_apply _).symm⟩
    rcases hind H K hcomm hinf hsup with hH | hK
    · left; refine ⟨fun a₁ a₂ ↦ ?_⟩
      have hmem : ∀ a : A, e.symm (a, 1) = 1 := fun a ↦
        Subgroup.mem_bot.mp (hH ▸ (⟨a, (e.apply_symm_apply _).symm⟩ : e.symm (a, 1) ∈ H))
      exact congrArg Prod.fst (e.symm.injective ((hmem a₁).trans (hmem a₂).symm))
    · right; refine ⟨fun b₁ b₂ ↦ ?_⟩
      have hmem : ∀ b : B, e.symm (1, b) = 1 := fun b ↦
        Subgroup.mem_bot.mp (hK ▸ (⟨b, (e.apply_symm_apply _).symm⟩ : e.symm (1, b) ∈ K))
      exact congrArg Prod.snd (e.symm.injective ((hmem b₁).trans (hmem b₂).symm))
  · rcases hprod H K ⟨(Subgroup.prodMulEquivOfCommute hcomm hinf hsup).symm⟩ with hH | hK
    · left; rw [eq_bot_iff]; intro x hx
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 1))
    · right; rw [eq_bot_iff]; intro x hx
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : K) 1))

@[to_additive]
private lemma isDirectlyIndecomposable_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (hG : IsDirectlyIndecomposable G) (e : G ≃* H) : IsDirectlyIndecomposable H := by
  rcases hG with ⟨hnt, hind⟩; let oIso := e.comapSubgroup
  have hcomm_pull : ∀ {M₁ M₂ : Subgroup H}, (∀ x ∈ M₁, ∀ y ∈ M₂, Commute x y) →
      ∀ x ∈ oIso M₁, ∀ y ∈ oIso M₂, Commute x y := fun hM x hx y hy ↦ by
    rw [commute_iff_eq]; exact e.injective (by rw [map_mul, map_mul, (hM (e x) hx (e y) hy).eq])
  refine ⟨e.symm.toEquiv.nontrivial, fun M₁ M₂ hcomm hinf hsup ↦ ?_⟩
  have hinf' : oIso M₁ ⊓ oIso M₂ = ⊥ := by rw [← oIso.map_inf, hinf, oIso.map_bot]
  have hsup' : oIso M₁ ⊔ oIso M₂ = ⊤ := by rw [← oIso.map_sup, hsup, oIso.map_top]
  rcases hind _ _ (hcomm_pull hcomm) hinf' hsup' with h0 | h0
  · exact Or.inl (oIso.injective (h0.trans oIso.map_bot.symm))
  · exact Or.inr (oIso.injective (h0.trans oIso.map_bot.symm))

/-- Direct indecomposability is invariant under multiplicative group isomorphisms. -/
@[to_additive /-- Direct indecomposability is invariant under additive group isomorphisms. -/]
theorem isDirectlyIndecomposable_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsDirectlyIndecomposable G ↔ IsDirectlyIndecomposable H :=
  ⟨fun h ↦ isDirectlyIndecomposable_of_mulEquiv h e,
    fun h ↦ isDirectlyIndecomposable_of_mulEquiv h e.symm⟩

/-- No direct product $A \times B$ of two nontrivial groups is directly indecomposable. -/
@[to_additive AddGroup.not_isDirectlyIndecomposable_prod
  /-- No direct product $A \times B$ of two nontrivial additive groups is directly
  indecomposable. -/]
theorem not_isDirectlyIndecomposable_prod (A B : Type u) [Group A] [Group B]
    [Nontrivial A] [Nontrivial B] : ¬ IsDirectlyIndecomposable (A × B) := fun h ↦ by
  rcases (isDirectlyIndecomposable_iff_forall_mulEquiv_prod.mp h).2 A B
    ⟨MulEquiv.refl (A × B)⟩ with hA | hB
  · exact not_subsingleton A hA
  · exact not_subsingleton B hB
end Group

namespace AddCommGroup
/-- An additive commutative group $A$ is directly indecomposable if and only if $A$ is an
indecomposable $\mathbb{Z}$-module (`TauCeti.IsIndecomposableModule ℤ A`). -/
theorem isDirectlyIndecomposable_iff_isIndecomposableModule_int {A : Type*} [AddCommGroup A] :
    AddGroup.IsDirectlyIndecomposable A ↔ TauCeti.IsIndecomposableModule ℤ A := by
  rw [AddGroup.isDirectlyIndecomposable_iff,
    TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isCompl]
  refine and_congr_right fun _ ↦ ⟨fun h N P hNP ↦ ?_, fun h H K _ hinf hsup ↦ ?_⟩
  · have hinf : N.toAddSubgroup ⊓ P.toAddSubgroup = ⊥ :=
      AddSubgroup.toIntSubmodule.symm.map_inf N P ▸
        congrArg AddSubgroup.toIntSubmodule.symm hNP.inf_eq_bot
    have hsup : N.toAddSubgroup ⊔ P.toAddSubgroup = ⊤ :=
      AddSubgroup.toIntSubmodule.symm.map_sup N P ▸
        congrArg AddSubgroup.toIntSubmodule.symm hNP.sup_eq_top
    rcases h N.toAddSubgroup P.toAddSubgroup (fun x _ y _ ↦ AddCommute.all x y) hinf hsup with
      h0 | h0
    · exact Or.inl (AddSubgroup.toIntSubmodule.symm.injective h0)
    · exact Or.inr (AddSubgroup.toIntSubmodule.symm.injective h0)
  · have hcompl : IsCompl H.toIntSubmodule K.toIntSubmodule :=
      AddSubgroup.toIntSubmodule.isCompl ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩
    rcases h H.toIntSubmodule K.toIntSubmodule hcompl with h0 | h0
    · exact Or.inl (AddSubgroup.toIntSubmodule.injective h0)
    · exact Or.inr (AddSubgroup.toIntSubmodule.injective h0)

/-- **Uniform / essential-intersection criterion**: every nontrivial additive commutative group
whose nonzero additive subgroups intersect nontrivially is directly indecomposable. -/
theorem isDirectlyIndecomposable_of_inf_ne_bot {A : Type*} [AddCommGroup A] [Nontrivial A]
    (hinf_ne : ∀ H K : AddSubgroup A, H ≠ ⊥ → K ≠ ⊥ → H ⊓ K ≠ ⊥) :
    AddGroup.IsDirectlyIndecomposable A :=
  ⟨inferInstance, fun H K _ hinf _ ↦ by by_contra! hne; exact hinf_ne H K hne.1 hne.2 hinf⟩

/-- In a $p$-primary additive commutative group ($p$ prime) whose $p$-socle $A[p]$ is generated by
a single element $g$, every nonzero additive subgroup $L \le A$ contains $g$. -/
theorem mem_of_pSocle_eq_zmultiples {A : Type*} [AddCommGroup A] {p : ℕ} (hp : p.Prime)
    (hA : IsAddPGroup p A) {g : A} (hsoc : pSocle A p = AddSubgroup.zmultiples g)
    {L : AddSubgroup A} (hL : L ≠ ⊥) : g ∈ L := by
  obtain ⟨x, hxL, hx0⟩ := L.bot_or_exists_ne_zero.resolve_left hL
  have : Fact p.Prime := ⟨hp⟩; obtain ⟨r, hr⟩ := IsAddPGroup.iff_addOrderOf.mp hA x
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦
    hx0 (AddMonoid.addOrderOf_eq_one_iff.mp (by rw [hr, h0, pow_zero]))
  let s : A := (p ^ (r - 1)) • x
  have hsL : s ∈ L := L.nsmul_mem hxL _
  have hps : p • s = 0 := by
    dsimp only [s]
    rw [← mul_nsmul', ← pow_succ', Nat.sub_add_cancel hr_pos, ← hr, addOrderOf_nsmul_eq_zero]
  have hs0 : s ≠ 0 := fun h0 ↦
    not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hr_pos Nat.one_pos))
      (Nat.le_of_dvd (pow_pos hp.pos (r - 1)) (hr ▸ addOrderOf_dvd_of_nsmul_eq_zero h0))
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hsoc ▸ mem_pSocle_iff.mpr hps)
  have hg_soc : p • g = 0 := mem_pSocle_iff.mp (hsoc.symm ▸ AddSubgroup.mem_zmultiples g)
  let c : ℕ := (m % (p : ℤ)).toNat
  have hc_nonneg : 0 ≤ m % (p : ℤ) := Int.emod_nonneg m (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hc_lt : c < p :=
    (Int.toNat_lt hc_nonneg).mpr (Int.emod_lt_of_pos m (Nat.cast_pos.mpr hp.pos))
  have hcg : c • g = s := by
    rw [← hm, ← Int.emod_add_mul_ediv m p, add_zsmul, mul_comm (p : ℤ), mul_zsmul,
      natCast_zsmul, hg_soc, zsmul_zero, add_zero, ← Int.toNat_of_nonneg hc_nonneg, natCast_zsmul]
  have hc0 : c ≠ 0 := fun hc0 ↦ hs0 (by rw [← hcg, hc0, zero_nsmul])
  have hcop : Nat.Coprime c p := (hp.coprime_iff_not_dvd.mpr
    fun hdvd ↦ not_le_of_gt hc_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hdvd)).symm
  exact AddSubgroup.mem_of_nsmul_mem_of_coprime (hcg ▸ hsL) (hg_soc ▸ L.zero_mem) hcop

/-- **Cyclic $p$-socle criterion**: every $p$-primary additive commutative group ($p$ prime) whose
$p$-socle $A[p]$ is generated by a single nonzero element $g \ne 0$ is directly indecomposable. -/
theorem isDirectlyIndecomposable_of_pSocle_eq_zmultiples {A : Type*} [AddCommGroup A] {p : ℕ}
    (hp : p.Prime) (hA : IsAddPGroup p A) {g : A} (hg : g ≠ 0)
    (hsoc : pSocle A p = AddSubgroup.zmultiples g) :
    AddGroup.IsDirectlyIndecomposable A := by
  have : Nontrivial A := ⟨⟨g, 0, hg⟩⟩
  refine isDirectlyIndecomposable_of_inf_ne_bot fun H K hH hK hbot ↦ hg ?_
  exact AddSubgroup.mem_bot.mp (hbot ▸
    ⟨mem_of_pSocle_eq_zmultiples hp hA hsoc hH, mem_of_pSocle_eq_zmultiples hp hA hsoc hK⟩)
end AddCommGroup
/-- Every pair of nonzero additive subgroups of $\mathbb{Q}$ has nonzero intersection. -/
theorem Rat.inf_ne_bot_of_ne_bot {H K : AddSubgroup ℚ} (hH : H ≠ ⊥) (hK : K ≠ ⊥) :
    H ⊓ K ≠ ⊥ := by
  obtain ⟨a, haH, ha0⟩ := H.bot_or_exists_ne_zero.resolve_left hH
  obtain ⟨b, hbK, hb0⟩ := K.bot_or_exists_ne_zero.resolve_left hK
  have hmemH : (a.num * (b.den : ℤ)) • b ∈ H := by
    have heq : (a.num * (b.den : ℤ)) • b = (b.num * (a.den : ℤ)) • a := by
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
      have ha_eq := Rat.mul_den_eq_num a; have hb_eq := Rat.mul_den_eq_num b
      calc (a.num : ℚ) * (b.den : ℚ) * b = (a.num : ℚ) * (b * (b.den : ℚ)) := by ring
        _ = (a.num : ℚ) * (b.num : ℚ) := by rw [hb_eq]
        _ = (b.num : ℚ) * (a * (a.den : ℚ)) := by rw [← ha_eq]; ring
        _ = (b.num : ℚ) * (a.den : ℚ) * a := by ring
    exact heq.symm ▸ H.zsmul_mem haH _
  intro hbot
  have hzero : (a.num * (b.den : ℤ)) • b = 0 :=
    AddSubgroup.mem_bot.mp (hbot ▸ ⟨hmemH, K.zsmul_mem hbK _⟩)
  rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast] at hzero
  rcases mul_eq_zero.mp hzero with hnum | hb
  · rcases mul_eq_zero.mp hnum with hanum | hbden
    · exact ha0 (Rat.num_eq_zero.mp (Int.cast_eq_zero.mp hanum))
    · exact b.den_nz (Nat.cast_eq_zero.mp hbden)
  · exact hb0 hb

/-- The additive group $\mathbb{Q}$ of rational numbers is directly indecomposable. -/
theorem Rat.isDirectlyIndecomposable : AddGroup.IsDirectlyIndecomposable ℚ :=
  AddCommGroup.isDirectlyIndecomposable_of_inf_ne_bot fun _ _ ↦ Rat.inf_ne_bot_of_ne_bot

/-- For prime $p$, the $p$-socle of `Rat.PruferGroup p` is generated by `Rat.pruferGen p 1`. -/
theorem Rat.PruferGroup.pSocle_eq_zmultiples {p : ℕ} (hp : p.Prime) :
    AddCommGroup.pSocle (Rat.PruferGroup p) p = AddSubgroup.zmultiples (Rat.pruferGen p 1) := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · have hx1 : (p ^ 1) • x = 0 := by simpa [AddCommGroup.mem_pSocle_iff] using hx
    obtain ⟨r, rfl⟩ := Rat.exists_nsmul_pruferGen_of_pow_nsmul_eq_zero hp hx1
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨r.val, natCast_zsmul _ _⟩
  · rw [AddSubgroup.zmultiples_le, AddCommGroup.mem_pSocle_iff]
    simpa using Rat.pow_nsmul_pruferGen p 1

/-- For prime $p$, the Prüfer $p^\infty$-group `Rat.PruferGroup p` is directly indecomposable. -/
theorem Rat.PruferGroup.isDirectlyIndecomposable {p : ℕ} (hp : p.Prime) :
    AddGroup.IsDirectlyIndecomposable (Rat.PruferGroup p) :=
  AddCommGroup.isDirectlyIndecomposable_of_pSocle_eq_zmultiples hp
    (Rat.PruferGroup.isAddPGroup hp) (Rat.pruferGen_one_ne_zero hp)
    (Rat.PruferGroup.pSocle_eq_zmultiples hp)

/-- For prime $p$ and $k \ge 1$, the $p$-socle of $\mathbb{Z}/p^k\mathbb{Z}$ is generated by
$p^{k-1} \bmod p^k$. -/
theorem ZMod.pSocle_prime_pow_eq_zmultiples {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    AddCommGroup.pSocle (ZMod (p ^ k)) p =
      AddSubgroup.zmultiples ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · rw [AddCommGroup.mem_pSocle_iff, nsmul_eq_mul] at hx
    have hx_cast : ((p * x.val : ℕ) : ZMod (p ^ k)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, hx]
    have hdvd : p ^ k ∣ p * x.val := (ZMod.natCast_eq_zero_iff (p * x.val) (p ^ k)).mp hx_cast
    have hp_mul : p * p ^ (k - 1) ∣ p * x.val := by rwa [← pow_succ', hk1]
    obtain ⟨q, hq⟩ := (Nat.mul_dvd_mul_iff_left hp.pos).mp hp_mul
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨q, by
      rw [natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, mul_comm q, ← hq, ZMod.natCast_zmod_val]⟩
  · rw [AddSubgroup.zmultiples_le, AddCommGroup.mem_pSocle_iff, nsmul_eq_mul, ← Nat.cast_mul,
      ← pow_succ', hk1, ZMod.natCast_self]

/-- For prime $p$ and $k \ge 1$, the cyclic group $\mathbb{Z}/p^k\mathbb{Z}$ (`ZMod (p ^ k)`) is
directly indecomposable. -/
theorem ZMod.isDirectlyIndecomposable_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    AddGroup.IsDirectlyIndecomposable (ZMod (p ^ k)) := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have hg0 : ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) ≠ 0 := fun h0 ↦
    not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hk Nat.one_pos))
      (Nat.le_of_dvd (pow_pos hp.pos (k - 1)) ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  have hP : IsAddPGroup p (ZMod (p ^ k)) := fun _ ↦
    ⟨k, by rw [nsmul_eq_mul, Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]⟩
  exact AddCommGroup.isDirectlyIndecomposable_of_pSocle_eq_zmultiples hp hP hg0
    (ZMod.pSocle_prime_pow_eq_zmultiples hp hk)

/-- Non-vacuity witness: there exists a nontrivial directly indecomposable additive group. -/
theorem AddGroup.exists_isDirectlyIndecomposable :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Nontrivial G), AddGroup.IsDirectlyIndecomposable G :=
  ⟨ℚ, inferInstance, inferInstance, Rat.isDirectlyIndecomposable⟩

/-- Non-tautology witness: there exists a nontrivial additive group that is not directly
indecomposable. -/
theorem AddGroup.exists_not_isDirectlyIndecomposable :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Nontrivial G),
      ¬ AddGroup.IsDirectlyIndecomposable G :=
  ⟨ℤ × ℤ, inferInstance, inferInstance, AddGroup.not_isDirectlyIndecomposable_prod ℤ ℤ⟩

/-- Non-vacuity witness: there exists a nontrivial directly indecomposable group. -/
theorem Group.exists_isDirectlyIndecomposable :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G), Group.IsDirectlyIndecomposable G := by
  refine ⟨Multiplicative ℚ, inferInstance, ⟨.ofAdd 0, .ofAdd 1, by decide⟩,
    ⟨⟨.ofAdd 0, .ofAdd 1, by decide⟩, fun H K _ hinf hsup ↦ ?_⟩⟩
  let e := Subgroup.toAddSubgroup (G := Multiplicative ℚ)
  have hinf' : e H ⊓ e K = ⊥ := e.map_inf H K ▸ congrArg e hinf
  have hsup' : e H ⊔ e K = ⊤ := e.map_sup H K ▸ congrArg e hsup
  rcases Rat.isDirectlyIndecomposable.2 (e H) (e K) (fun x _ y _ ↦ AddCommute.all x y)
    hinf' hsup' with h0 | h0
  · exact Or.inl (e.injective h0)
  · exact Or.inr (e.injective h0)

/-- Non-tautology witness: there exists a nontrivial group that is not directly indecomposable. -/
theorem Group.exists_not_isDirectlyIndecomposable :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G), ¬ Group.IsDirectlyIndecomposable G := by
  let A := Multiplicative ℤ
  have : Nontrivial A := ⟨.ofAdd 0, .ofAdd 1, by decide⟩
  exact ⟨A × A, inferInstance, inferInstance, Group.not_isDirectlyIndecomposable_prod A A⟩
end DirectlyIndecomposable
