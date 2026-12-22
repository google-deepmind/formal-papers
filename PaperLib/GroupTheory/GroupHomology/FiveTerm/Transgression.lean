module

public import PaperLib.GroupTheory.GroupHomology.FiveTerm.Coinvariants

import TauCeti.RepresentationTheory.Homological.GroupHomology.Induced
import TauCeti.RepresentationTheory.Homological.GroupHomology.LongExactSequence

/-!
# Algebraic Homological Transgression and Change-of-Groups Naturality

Construction of the algebraic homological transgression homomorphism
`τ_{A, N} : H₂(G ⧸ N, A_N) ⟶ H₁(N, A)_{G ⧸ N}` via downward dimension shifting, together with its
naturality in `G`-equivariant coefficient morphisms and full change-of-groups naturality.

## Main declarations

* `groupHomology.transgressionUpperIso`, `groupHomology.transgressionLower`,
  `groupHomology.transgression`, `groupHomology.transgression_def`.
* `groupHomology.transgressionUpperIso_hom_naturality`,
  `groupHomology.transgressionLower_naturality`, `groupHomology.transgression_naturality`.
* `groupHomology.normalSubgroupMap`, `groupHomology.normalSubgroupResHom`,
  `groupHomology.quotientToCoinvariantsResHom`, `groupHomology.quotientHomologyRepResHom`,
  `groupHomology.conjCoinvariantsChangeOfGroups`, `groupHomology.transgression_changeOfGroups`.
-/

public noncomputable section
open CategoryTheory Limits Rep Representation
universe u

namespace groupHomology

section Transgression
variable {k G : Type u} [CommRing k] [Group G]

/-- Connecting isomorphism `∂⁽²⁾_A : H₂(G ⧸ N, A_N) ≅ H₁(G ⧸ N, K_A)`. -/
def transgressionUpperIso (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    groupHomology (A.quotientToCoinvariants N) 2 ≅ groupHomology (coinvariantIndBotKer A N) 1 :=
  (map_chainsFunctor_shortExact (coinvariantIndBotShortComplex_shortExact A N)).δIso
    2 1 rfl (TauCeti.groupHomology.isZero_quotientToCoinvariants_indBot_succ N A.V 1)
    (TauCeti.groupHomology.isZero_quotientToCoinvariants_indBot_succ N A.V 0)

/-- Forward morphism of `transgressionUpperIso`. -/
theorem transgressionUpperIso_hom (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    (transgressionUpperIso A N).hom =
      δ (coinvariantIndBotShortComplex_shortExact A N) 2 1 rfl := (rfl)

/-- Connecting homomorphism `∂⁽¹⁾_A : H₁(G ⧸ N, K_A) ⟶ H₁(N, A)_{G ⧸ N}`. -/
def transgressionLower (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    groupHomology (coinvariantIndBotKer A N) 1 ⟶ ModuleCat.of k (conjCoinvariants A N 1) :=
  δ (coinvariantShiftShortComplex_shortExact A N) 1 0 rfl ≫ (H0Iso (quotientHomologyRep A N 1)).hom

/-- Defining expression for `transgressionLower`. -/
theorem transgressionLower_def (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    transgressionLower A N = δ (coinvariantShiftShortComplex_shortExact A N) 1 0 rfl ≫
      (H0Iso (quotientHomologyRep A N 1)).hom := (rfl)

/-- The **algebraic homological transgression homomorphism**
`τ_{A, N} = ∂⁽¹⁾_A ∘ ∂⁽²⁾_A : H₂(G ⧸ N, A_N) ⟶ H₁(N, A)_{G ⧸ N}`. -/
def transgression (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    groupHomology (A.quotientToCoinvariants N) 2 ⟶ ModuleCat.of k (conjCoinvariants A N 1) :=
  (transgressionUpperIso A N).hom ≫ transgressionLower A N

/-- Defining expression for `transgression`. -/
theorem transgression_def (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    transgression A N = (transgressionUpperIso A N).hom ≫ transgressionLower A N := (rfl)

/-- Naturality of `transgressionUpperIso` with respect to `ψ : A ⟶ B` in `Rep k G`. -/
@[reassoc] theorem transgressionUpperIso_hom_naturality {A B : Rep.{u} k G} (ψ : A ⟶ B)
    (N : Subgroup G) [N.Normal] :
    map (MonoidHom.id (G ⧸ N)) (Rep.quotientToCoinvariantsMap ψ N) 2 ≫
        (transgressionUpperIso B N).hom =
      (transgressionUpperIso A N).hom ≫
        map (MonoidHom.id (G ⧸ N)) (coinvariantIndBotKerMap ψ N) 1 := by
  have hδ := (TauCeti.groupHomology.δ_naturality (MonoidHom.id (G ⧸ N))
    (coinvariantIndBotShortComplex_shortExact A N) (coinvariantIndBotShortComplex_shortExact B N)
    (coinvariantIndBotShortComplexMap ψ N) 2 1 rfl).symm
  rw [coinvariantIndBotShortComplexMap_τ₁, coinvariantIndBotShortComplexMap_τ₃] at hδ
  rw [transgressionUpperIso_hom, transgressionUpperIso_hom]; exact hδ

/-- Naturality of `transgressionLower` with respect to `ψ : A ⟶ B` in `Rep k G`. -/
@[reassoc] theorem transgressionLower_naturality {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G)
    [N.Normal] :
    map (MonoidHom.id (G ⧸ N)) (coinvariantIndBotKerMap ψ N) 1 ≫ transgressionLower B N =
      transgressionLower A N ≫ conjCoinvariantsMap ψ N 1 := by
  have hδ := (TauCeti.groupHomology.δ_naturality (MonoidHom.id (G ⧸ N))
    (coinvariantShiftShortComplex_shortExact A N) (coinvariantShiftShortComplex_shortExact B N)
    (coinvariantShiftShortComplexMap ψ N) 1 0 rfl).symm
  rw [coinvariantShiftShortComplexMap_τ₁, coinvariantShiftShortComplexMap_τ₃] at hδ
  have hH0 := (map_id_comp_H0Iso_hom (quotientHomologyRepMap ψ N 1)).trans
    (congrArg ((H0Iso (quotientHomologyRep A N 1)).hom ≫ ·) (conjCoinvariantsMap_def ψ N 1).symm)
  rw [transgressionLower_def, transgressionLower_def]
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ (H0Iso (quotientHomologyRep B N 1)).hom) hδ).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (δ (coinvariantShiftShortComplex_shortExact A N) 1 0 rfl ≫ ·) hH0).trans
    (Category.assoc _ _ _).symm

/-- **Naturality of homological transgression in coefficients** (`ψ : A ⟶ B`). -/
@[reassoc] theorem transgression_naturality {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G)
    [N.Normal] :
    map (MonoidHom.id (G ⧸ N)) (Rep.quotientToCoinvariantsMap ψ N) 2 ≫ transgression B N =
      transgression A N ≫ conjCoinvariantsMap ψ N 1 := by
  rw [transgression_def, transgression_def, transgressionUpperIso_hom_naturality_assoc,
    transgressionLower_naturality, Category.assoc]
end Transgression

section ChangeOfGroups
variable {k G₁ G₂ : Type u} [CommRing k] [Group G₁] [Group G₂]

/-- Restricted group homomorphism `N₁ →* N₂` induced by `f : G₁ →* G₂` with `N₁ ≤ N₂.comap f`. -/
def normalSubgroupMap {N₁ : Subgroup G₁} {N₂ : Subgroup G₂}
    (f : G₁ →* G₂) (hf : N₁ ≤ N₂.comap f) : N₁ →* N₂ :=
  (f.comp N₁.subtype).codRestrict N₂ fun x ↦ hf x.property

@[simp, grind =] theorem coe_normalSubgroupMap_apply {N₁ : Subgroup G₁} {N₂ : Subgroup G₂}
    (f : G₁ →* G₂) (hf : N₁ ≤ N₂.comap f) (x : N₁) : (normalSubgroupMap f hf x : G₂) = f x := (rfl)

/-- Restricted coefficient morphism `Res_{N₁} M₁ ⟶ Res_{normalSubgroupMap}(Res_{N₂} M₂)`. -/
def normalSubgroupResHom {N₁ : Subgroup G₁} {N₂ : Subgroup G₂}
    (f : G₁ →* G₂) (hf : N₁ ≤ N₂.comap f)
    {M₁ : Rep.{u} k G₁} {M₂ : Rep.{u} k G₂} (ψ : M₁ ⟶ Rep.res f M₂) :
    Rep.res N₁.subtype M₁ ⟶ Rep.res (normalSubgroupMap f hf) (Rep.res N₂.subtype M₂) :=
  Rep.ofHom ⟨ψ.hom.toLinearMap, fun x ↦ by ext m; exact Rep.hom_comm_apply ψ (x : G₁) m⟩

@[simp, grind =] theorem normalSubgroupResHom_hom_apply {N₁ : Subgroup G₁} {N₂ : Subgroup G₂}
    (f : G₁ →* G₂) (hf : N₁ ≤ N₂.comap f)
    {M₁ : Rep.{u} k G₁} {M₂ : Rep.{u} k G₂} (ψ : M₁ ⟶ Rep.res f M₂) (m : M₁) :
    (dsimp% only ((normalSubgroupResHom f hf ψ).hom m)) = ψ.hom m := (rfl)

variable {A₁ : Rep.{u} k G₁} {A₂ : Rep.{u} k G₂}
  {N₁ : Subgroup G₁} [N₁.Normal] {N₂ : Subgroup G₂} [N₂.Normal]

/-- Quotient-group compatible morphism `M₁ / I_{N₁} M₁ ⟶ Res_{G₁/N₁ → G₂/N₂}(M₂ / I_{N₂} M₂)`. -/
def quotientToCoinvariantsResHom (f : G₁ →* G₂) (hf : N₁ ≤ N₂.comap f)
    {M₁ : Rep.{u} k G₁} {M₂ : Rep.{u} k G₂} (ψ : M₁ ⟶ Rep.res f M₂) :
    M₁.quotientToCoinvariants N₁ ⟶
      Rep.res (QuotientGroup.map N₁ N₂ f hf) (M₂.quotientToCoinvariants N₂) :=
  Rep.ofHom
    { toLinearMap := Coinvariants.lift (M₁.ρ.comp N₁.subtype)
        (Coinvariants.mk (M₂.ρ.comp N₂.subtype) ∘ₗ ψ.hom.toLinearMap) fun x ↦ LinearMap.ext fun m ↦
          by change Coinvariants.mk (M₂.ρ.comp N₂.subtype) (ψ.hom (M₁.ρ (x : G₁) m)) = _
             rw [Rep.hom_comm_apply]
             exact Coinvariants.mk_self_apply (M₂.ρ.comp N₂.subtype)
               ⟨f x, hf x.property⟩ (ψ.hom m)
      isIntertwining' q := QuotientGroup.induction_on q fun g ↦ Coinvariants.hom_ext <|
        LinearMap.ext fun m ↦ by
          change Coinvariants.mk (M₂.ρ.comp N₂.subtype) (ψ.hom (M₁.ρ g m)) = _
          rw [Rep.hom_comm_apply]; rfl }

@[simp, grind =] theorem quotientToCoinvariantsResHom_mk (f : G₁ →* G₂) (hf : N₁ ≤ N₂.comap f)
    {M₁ : Rep.{u} k G₁} {M₂ : Rep.{u} k G₂} (ψ : M₁ ⟶ Rep.res f M₂) (m : M₁) :
    (quotientToCoinvariantsResHom f hf ψ).hom (Coinvariants.mk (M₁.ρ.comp N₁.subtype) m) =
      Coinvariants.mk (M₂.ρ.comp N₂.subtype) (ψ.hom m) := (rfl)

/-- Quotient-group compatible morphism on conjugation representations `quotientHomologyRep`. -/
def quotientHomologyRepResHom (f : G₁ →* G₂) (hf : N₁ ≤ N₂.comap f)
    (φ : A₁ ⟶ Rep.res f A₂) (n : ℕ) : quotientHomologyRep A₁ N₁ n ⟶
      Rep.res (QuotientGroup.map N₁ N₂ f hf) (quotientHomologyRep A₂ N₂ n) :=
  Rep.ofHom
    { toLinearMap := (map (normalSubgroupMap f hf) (normalSubgroupResHom f hf φ) n).hom
      isIntertwining' q := QuotientGroup.induction_on q fun g ↦ LinearMap.ext fun z ↦ by
        have hfg : (normalConjHom N₂ (f g)).comp (normalSubgroupMap f hf) =
            (normalSubgroupMap f hf).comp (normalConjHom N₁ g) := by
          ext x
          change (normalConjHom N₂ (f g) (normalSubgroupMap f hf x) : G₂) = f (normalConjHom N₁ g x)
          simp
        have hlin : (normalConjResHom A₁ N₁ g ≫ (Rep.resFunctor (normalConjHom N₁ g)).map
              (normalSubgroupResHom f hf φ)).hom.toLinearMap =
            (normalSubgroupResHom f hf φ ≫ (Rep.resFunctor (normalSubgroupMap f hf)).map
              (normalConjResHom A₂ N₂ (f g))).hom.toLinearMap := by
          refine LinearMap.ext fun (a : A₁) ↦ ?_
          change (normalSubgroupResHom f hf φ).hom ((normalConjResHom A₁ N₁ g).hom a) =
            (normalConjResHom A₂ N₂ (f g)).hom ((normalSubgroupResHom f hf φ).hom a)
          rw [normalSubgroupResHom_hom_apply, normalConjResHom_hom_apply,
            normalConjResHom_hom_apply, normalSubgroupResHom_hom_apply]
          exact Rep.hom_comm_apply φ g a
        have hcomm : map (normalConjHom N₁ g) (normalConjResHom A₁ N₁ g) n ≫
            map (normalSubgroupMap f hf) (normalSubgroupResHom f hf φ) n =
          map (normalSubgroupMap f hf) (normalSubgroupResHom f hf φ) n ≫
            map (normalConjHom N₂ (f g)) (normalConjResHom A₂ N₂ (f g)) n := by
          rw [← map_comp, ← map_comp]; exact map_congr hfg.symm hlin n
        have hL : (((map (normalSubgroupMap f hf) (normalSubgroupResHom f hf φ) n).hom ∘ₗ
            (quotientHomologyRep A₁ N₁ n).ρ (g : G₁ ⧸ N₁)) z) =
          (map (normalConjHom N₁ g) (normalConjResHom A₁ N₁ g) n ≫
            map (normalSubgroupMap f hf) (normalSubgroupResHom f hf φ) n).hom z := by
          simp [conjActMap_def]
        have hR : (((quotientHomologyRep A₂ N₂ n).ρ.comp (QuotientGroup.map N₁ N₂ f hf)
            (g : G₁ ⧸ N₁) ∘ₗ
            (map (normalSubgroupMap f hf) (normalSubgroupResHom f hf φ) n).hom) z) =
          (map (normalSubgroupMap f hf) (normalSubgroupResHom f hf φ) n ≫
            map (normalConjHom N₂ (f g)) (normalConjResHom A₂ N₂ (f g)) n).hom z := by
          simp [conjActMap_def]
        exact hL.trans ((congr(($hcomm).hom z)).trans hR.symm) }

/-- Change-of-groups morphism `Hₙ(N₁, A₁)_{G₁ ⧸ N₁} ⟶ Hₙ(N₂, A₂)_{G₂ ⧸ N₂}` induced by `(f, φ)`. -/
def conjCoinvariantsChangeOfGroups (f : G₁ →* G₂) (hf : N₁ ≤ N₂.comap f)
    (φ : A₁ ⟶ Rep.res f A₂) (n : ℕ) :
    ModuleCat.of k (conjCoinvariants A₁ N₁ n) ⟶ ModuleCat.of k (conjCoinvariants A₂ N₂ n) :=
  ModuleCat.ofHom <| Coinvariants.lift (quotientHomologyRep A₁ N₁ n).ρ
    (Coinvariants.mk (quotientHomologyRep A₂ N₂ n).ρ ∘ₗ
      (quotientHomologyRepResHom f hf φ n).hom.toLinearMap) fun q ↦ LinearMap.ext fun z ↦ by
      change Coinvariants.mk (quotientHomologyRep A₂ N₂ n).ρ
        ((quotientHomologyRepResHom f hf φ n).hom (((quotientHomologyRep A₁ N₁ n).ρ q) z)) = _
      rw [Rep.hom_comm_apply]
      exact Coinvariants.mk_self_apply (quotientHomologyRep A₂ N₂ n).ρ
        (QuotientGroup.map N₁ N₂ f hf q) _

/-- Defining characterization of `conjCoinvariantsChangeOfGroups` on `conjCoinvariantsMk`. -/
@[reassoc (attr := simp)]
theorem conjCoinvariantsMk_comp_changeOfGroups (f : G₁ →* G₂) (hf : N₁ ≤ N₂.comap f)
    (φ : A₁ ⟶ Rep.res f A₂) (n : ℕ) :
    conjCoinvariantsMk A₁ N₁ n ≫ conjCoinvariantsChangeOfGroups f hf φ n =
      map (normalSubgroupMap f hf) (normalSubgroupResHom f hf φ) n ≫
        conjCoinvariantsMk A₂ N₂ n := by
  rw [conjCoinvariantsMk_def, conjCoinvariantsMk_def]
  exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

@[simp, grind =] theorem conjCoinvariantsChangeOfGroups_mk (f : G₁ →* G₂) (hf : N₁ ≤ N₂.comap f)
    (φ : A₁ ⟶ Rep.res f A₂) (n : ℕ) (z : groupHomology (Rep.res N₁.subtype A₁) n) :
    (conjCoinvariantsChangeOfGroups f hf φ n).hom ((conjCoinvariantsMk A₁ N₁ n).hom z) =
      (conjCoinvariantsMk A₂ N₂ n).hom
        ((map (normalSubgroupMap f hf) (normalSubgroupResHom f hf φ) n).hom z) :=
  congr(($(conjCoinvariantsMk_comp_changeOfGroups f hf φ n)).hom z)

private def indBotResHom' (f : G₁ →* G₂) (φ : A₁ ⟶ Rep.res f A₂) :
    Rep.indBot k G₁ A₁.V ⟶ Rep.res f (Rep.indBot k G₂ A₂.V) :=
  Rep.fromIndBot (Rep.res f (Rep.indBot k G₂ A₂.V))
    (IndV.mk (⊥ : Subgroup G₂).subtype (Representation.trivial k (⊥ : Subgroup G₂) A₂.V) 1 ∘ₗ
      φ.hom.toLinearMap)

private theorem indBotResHom'_comp_counit (f : G₁ →* G₂) (φ : A₁ ⟶ Rep.res f A₂) :
    indBotResHom' f φ ≫ (Rep.resFunctor f).map (Rep.indBotCounit A₂) =
      Rep.indBotCounit A₁ ≫ φ := Rep.indBot_hom_ext fun a ↦ by
  change (Rep.indBotCounit A₂).hom ((indBotResHom' f φ).hom
      (IndV.mk (⊥ : Subgroup G₁).subtype (Representation.trivial k (⊥ : Subgroup G₁) A₁.V) 1 a)) =
    φ.hom ((Rep.indBotCounit A₁).hom
      (IndV.mk (⊥ : Subgroup G₁).subtype (Representation.trivial k (⊥ : Subgroup G₁) A₁.V) 1 a))
  rw [indBotResHom', Rep.fromIndBot_hom_mk, inv_one, map_one, Module.End.one_eq_id,
    LinearMap.id_apply, LinearMap.comp_apply, Rep.indBotCounit_hom_mk, Rep.indBotCounit_hom_mk]
  simp

private def dimensionShiftDownResHom (f : G₁ →* G₂) (φ : A₁ ⟶ Rep.res f A₂) :
    Rep.dimensionShiftDown A₁ ⟶ Rep.res f (Rep.dimensionShiftDown A₂) :=
  (Fork.IsLimit.lift' (shiftSES_res_shortExact A₂ f).fIsKernel
    (Rep.dimensionShiftDownι A₁ ≫ indBotResHom' f φ) (by
      change (Rep.dimensionShiftDownι A₁ ≫ indBotResHom' f φ) ≫
        (Rep.resFunctor f).map (Rep.indBotCounit A₂) = 0
      rw [Category.assoc, indBotResHom'_comp_counit, ← Category.assoc,
        Rep.dimensionShiftDownι_comp_indBotCounit, Limits.zero_comp])).val

private theorem dimensionShiftDownResHom_comp_ι (f : G₁ →* G₂) (φ : A₁ ⟶ Rep.res f A₂) :
    dimensionShiftDownResHom f φ ≫ (Rep.resFunctor f).map (Rep.dimensionShiftDownι A₂) =
      Rep.dimensionShiftDownι A₁ ≫ indBotResHom' f φ :=
  (Fork.IsLimit.lift' (shiftSES_res_shortExact A₂ f).fIsKernel _ _).property

private def coinvariantIndBotKerResHom (f : G₁ →* G₂) (hf : N₁ ≤ N₂.comap f)
    (φ : A₁ ⟶ Rep.res f A₂) : coinvariantIndBotKer A₁ N₁ ⟶
      Rep.res (QuotientGroup.map N₁ N₂ f hf) (coinvariantIndBotKer A₂ N₂) :=
  Rep.ofHom
    { toLinearMap := LinearMap.codRestrict (coinvariantIndBotKerSubmodule A₂ N₂)
        ((quotientToCoinvariantsResHom f hf (indBotResHom' f φ)).hom.toLinearMap ∘ₗ
          (coinvariantIndBotKerSubmodule A₁ N₁).subtype) fun x ↦ by
          change (Rep.quotientToCoinvariantsMap (Rep.indBotCounit A₂) N₂).hom
            ((quotientToCoinvariantsResHom f hf (indBotResHom' f φ)).hom x.val) = 0
          have hc : (Rep.quotientToCoinvariantsMap (Rep.indBotCounit A₂) N₂).hom.toLinearMap ∘ₗ
              (quotientToCoinvariantsResHom f hf (indBotResHom' f φ)).hom.toLinearMap =
            (quotientToCoinvariantsResHom f hf φ).hom.toLinearMap ∘ₗ
              (Rep.quotientToCoinvariantsMap (Rep.indBotCounit A₁) N₁).hom.toLinearMap :=
            Coinvariants.hom_ext <| LinearMap.ext fun v ↦ by
              change (Rep.quotientToCoinvariantsMap (Rep.indBotCounit A₂) N₂).hom
                  ((quotientToCoinvariantsResHom f hf (indBotResHom' f φ)).hom
                    (Coinvariants.mk ((Rep.indBot k G₁ A₁.V).ρ.comp N₁.subtype) v)) =
                (quotientToCoinvariantsResHom f hf φ).hom
                  ((Rep.quotientToCoinvariantsMap (Rep.indBotCounit A₁) N₁).hom
                    (Coinvariants.mk ((Rep.indBot k G₁ A₁.V).ρ.comp N₁.subtype) v))
              rw [quotientToCoinvariantsResHom_mk, Rep.quotientToCoinvariantsMap_mk,
                Rep.quotientToCoinvariantsMap_mk, quotientToCoinvariantsResHom_mk]
              exact congr(Coinvariants.mk (A₂.ρ.comp N₂.subtype)
                (($(indBotResHom'_comp_counit f φ)).hom v))
          exact (LinearMap.congr_fun hc x.val).trans (by
            change (quotientToCoinvariantsResHom f hf φ).hom
              ((Rep.quotientToCoinvariantsMap (Rep.indBotCounit A₁) N₁).hom x.val) = 0
            rw [show (Rep.quotientToCoinvariantsMap (Rep.indBotCounit A₁) N₁).hom x.val = 0 from
              x.property, map_zero])
      isIntertwining' q := LinearMap.ext fun x ↦ Subtype.ext <|
        Rep.hom_comm_apply (quotientToCoinvariantsResHom f hf (indBotResHom' f φ)) q x.val }

/-- **Change-of-groups naturality of homological transgression**: for any group homomorphism
`f : G₁ →* G₂` with `N₁ ≤ N₂.comap f` and any compatible morphism `φ : A₁ ⟶ Res_f A₂`,
`transgression` commutes with the induced maps on `H₂(Gᵢ ⧸ Nᵢ, (Aᵢ)_{Nᵢ})` and
`H₁(Nᵢ, Aᵢ)_{Gᵢ ⧸ Nᵢ}`. -/
@[reassoc] theorem transgression_changeOfGroups (f : G₁ →* G₂) (hf : N₁ ≤ N₂.comap f)
    (φ : A₁ ⟶ Rep.res f A₂) :
    map (QuotientGroup.map N₁ N₂ f hf) (quotientToCoinvariantsResHom f hf φ) 2 ≫
        transgression A₂ N₂ =
      transgression A₁ N₁ ≫ conjCoinvariantsChangeOfGroups f hf φ 1 := by
  let qmap := QuotientGroup.map N₁ N₂ f hf
  let Φ₂ : coinvariantIndBotShortComplex A₁ N₁ ⟶
      (coinvariantIndBotShortComplex A₂ N₂).map (Rep.resFunctor qmap) :=
    ⟨coinvariantIndBotKerResHom f hf φ, quotientToCoinvariantsResHom f hf (indBotResHom' f φ),
     quotientToCoinvariantsResHom f hf φ,
     Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun (x : coinvariantIndBotKer A₁ N₁) ↦ by
       change (coinvariantIndBotKerι A₂ N₂).hom ((coinvariantIndBotKerResHom f hf φ).hom x) =
         (quotientToCoinvariantsResHom f hf (indBotResHom' f φ)).hom
           ((coinvariantIndBotKerι A₁ N₁).hom x)
       rw [coinvariantIndBotKerι_hom_apply, coinvariantIndBotKerι_hom_apply]; rfl,
     Rep.hom_ext <| IntertwiningMap.ext <| Coinvariants.hom_ext <| LinearMap.ext fun v ↦ by
       change (Rep.quotientToCoinvariantsMap (Rep.indBotCounit A₂) N₂).hom
           ((quotientToCoinvariantsResHom f hf (indBotResHom' f φ)).hom
             (Coinvariants.mk ((Rep.indBot k G₁ A₁.V).ρ.comp N₁.subtype) v)) =
         (quotientToCoinvariantsResHom f hf φ).hom
           ((Rep.quotientToCoinvariantsMap (Rep.indBotCounit A₁) N₁).hom
             (Coinvariants.mk ((Rep.indBot k G₁ A₁.V).ρ.comp N₁.subtype) v))
       rw [quotientToCoinvariantsResHom_mk, Rep.quotientToCoinvariantsMap_mk,
         Rep.quotientToCoinvariantsMap_mk, quotientToCoinvariantsResHom_mk]
       exact congr(Coinvariants.mk (A₂.ρ.comp N₂.subtype)
         (($(indBotResHom'_comp_counit f φ)).hom v))⟩
  have hδ₂ := (TauCeti.groupHomology.δ_naturality qmap
    (coinvariantIndBotShortComplex_shortExact A₁ N₁)
    (coinvariantIndBotShortComplex_shortExact A₂ N₂) Φ₂ 2 1 rfl).symm
  have hconn : quotientHomologyRepResHom f hf φ 1 ≫
        (Rep.resFunctor qmap).map (coinvariantConnectingHom A₂ N₂) =
      coinvariantConnectingHom A₁ N₁ ≫
        quotientToCoinvariantsResHom f hf (dimensionShiftDownResHom f φ) := by
    let hS₁ := shiftSES_res_shortExact A₁ N₁.subtype
    let hS₂ := shiftSES_res_shortExact A₂ N₂.subtype
    let Ψ : (shiftSES A₁).map (Rep.resFunctor N₁.subtype) ⟶
        ((shiftSES A₂).map (Rep.resFunctor N₂.subtype)).map
          (Rep.resFunctor (normalSubgroupMap f hf)) :=
      ⟨normalSubgroupResHom f hf (dimensionShiftDownResHom f φ),
       normalSubgroupResHom f hf (indBotResHom' f φ), normalSubgroupResHom f hf φ,
       by ext w; exact congr(($(dimensionShiftDownResHom_comp_ι f φ)).hom w),
       by ext v; exact congr(($(indBotResHom'_comp_counit f φ)).hom v)⟩
    have hδN := (TauCeti.groupHomology.δ_naturality (normalSubgroupMap f hf) hS₁ hS₂ Ψ 1 0 rfl).symm
    have hH0 := map_zero_comp_H0Iso_hom (normalSubgroupMap f hf) Ψ.τ₁ (ModuleCat.ofHom
      (quotientToCoinvariantsResHom f hf (dimensionShiftDownResHom f φ)).hom.toLinearMap :
      (Rep.coinvariantsFunctor k N₁).obj _ ⟶ (Rep.coinvariantsFunctor k N₂).obj _) fun _ ↦ rfl
    ext z
    change (coinvariantConnectingHom A₂ N₂).hom ((quotientHomologyRepResHom f hf φ 1).hom z) =
      (quotientToCoinvariantsResHom f hf (dimensionShiftDownResHom f φ)).hom
        ((coinvariantConnectingHom A₁ N₁).hom z)
    have hc₁ := LinearMap.congr_fun (coinvariantConnectingHom_def A₁ N₁) z
    have hc₂ := LinearMap.congr_fun (coinvariantConnectingHom_def A₂ N₂)
      ((quotientHomologyRepResHom f hf φ 1).hom z)
    exact hc₂.trans <|
      (congrArg ((H0Iso ((shiftSES A₂).map (Rep.resFunctor N₂.subtype)).X₁).hom).hom
        (congr(($hδN).hom z))).trans <|
      (congr(($hH0).hom ((δ hS₁ 1 0 rfl).hom z))).trans <|
      congrArg (quotientToCoinvariantsResHom f hf (dimensionShiftDownResHom f φ)).hom hc₁.symm
  let Φ₁ : coinvariantShiftShortComplex A₁ N₁ ⟶
      (coinvariantShiftShortComplex A₂ N₂).map (Rep.resFunctor qmap) :=
    ⟨quotientHomologyRepResHom f hf φ 1,
     quotientToCoinvariantsResHom f hf (dimensionShiftDownResHom f φ),
     coinvariantIndBotKerResHom f hf φ, hconn,
     Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun y ↦ Subtype.ext <| by
       obtain ⟨w, rfl⟩ :=
         Coinvariants.mk_surjective ((Rep.dimensionShiftDown A₁).ρ.comp N₁.subtype) y
       change ((coinvariantShiftProj A₂ N₂).hom
           ((quotientToCoinvariantsResHom f hf (dimensionShiftDownResHom f φ)).hom
             (Coinvariants.mk ((Rep.dimensionShiftDown A₁).ρ.comp N₁.subtype) w))).val =
         ((coinvariantIndBotKerResHom f hf φ).hom ((coinvariantShiftProj A₁ N₁).hom
           (Coinvariants.mk ((Rep.dimensionShiftDown A₁).ρ.comp N₁.subtype) w))).val
       rw [coe_coinvariantShiftProj_apply, quotientToCoinvariantsResHom_mk,
         Rep.quotientToCoinvariantsMap_mk]
       change Coinvariants.mk ((Rep.indBot k G₂ A₂.V).ρ.comp N₂.subtype)
           ((Rep.dimensionShiftDownι A₂).hom ((dimensionShiftDownResHom f φ).hom w)) =
         (quotientToCoinvariantsResHom f hf (indBotResHom' f φ)).hom
           (((coinvariantShiftProj A₁ N₁).hom
             (Coinvariants.mk ((Rep.dimensionShiftDown A₁).ρ.comp N₁.subtype) w)).val)
       rw [coe_coinvariantShiftProj_apply, Rep.quotientToCoinvariantsMap_mk,
         quotientToCoinvariantsResHom_mk]
       exact congr(Coinvariants.mk ((Rep.indBot k G₂ A₂.V).ρ.comp N₂.subtype)
         (($(dimensionShiftDownResHom_comp_ι f φ)).hom w))⟩
  have hδ₁ := (TauCeti.groupHomology.δ_naturality qmap
    (coinvariantShiftShortComplex_shortExact A₁ N₁)
    (coinvariantShiftShortComplex_shortExact A₂ N₂) Φ₁ 1 0 rfl).symm
  have hH0Q := map_zero_comp_H0Iso_hom qmap (quotientHomologyRepResHom f hf φ 1)
    (conjCoinvariantsChangeOfGroups f hf φ 1) fun _ ↦ rfl
  have step1 : map qmap (quotientToCoinvariantsResHom f hf φ) 2 ≫
      (transgressionUpperIso A₂ N₂).hom =
      (transgressionUpperIso A₁ N₁).hom ≫ map qmap (coinvariantIndBotKerResHom f hf φ) 1 := by
    rw [transgressionUpperIso_hom, transgressionUpperIso_hom]; exact hδ₂
  have step2 : map qmap (coinvariantIndBotKerResHom f hf φ) 1 ≫ transgressionLower A₂ N₂ =
      transgressionLower A₁ N₁ ≫ conjCoinvariantsChangeOfGroups f hf φ 1 := by
    rw [transgressionLower_def, transgressionLower_def]
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ (H0Iso (quotientHomologyRep A₂ N₂ 1)).hom) hδ₁).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (δ (coinvariantShiftShortComplex_shortExact A₁ N₁) 1 0 rfl ≫ ·) hH0Q).trans
      (Category.assoc _ _ _).symm
  rw [transgression_def, transgression_def, ← Category.assoc, step1, Category.assoc, step2,
    Category.assoc]
end ChangeOfGroups
end groupHomology
end
