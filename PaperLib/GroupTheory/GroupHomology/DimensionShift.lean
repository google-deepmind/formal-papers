module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Augmentation
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic
public import TauCeti.RepresentationTheory.Induction.DimensionShift

import TauCeti.RepresentationTheory.Homological.GroupHomology.Induced
import TauCeti.RepresentationTheory.Homological.GroupHomology.LongExactSequence

/-!
# Free Acyclicity, Downward Dimension Shifting, and Sylow Transfer in Group Homology

Free group-ring module acyclicity, downward and augmentation dimension shifting, and coprime-index
and Sylow transfer injectivity and vanishing for `groupHomology` over any commutative ring `k` and
group `G`, building on `Mathlib` and `TauCeti`.

## Main declarations

* `Rep.freeIsoIndBot`, `Rep.indBotTensorIso`, `Rep.freeTensorIsoIndBot`, `Rep.tensorFreeIsoIndBot`.
* `groupHomology.dimensionShiftDownIso`, `groupHomology.dimensionShiftDownResIso`,
  `groupHomology.augmentationShiftIso`, `groupHomology.augmentationShiftResIso`,
  `groupHomology.augmentationShiftZeroIso`,
  `groupHomology.abelianizationTensorEquivAugmentationCoinvariants`.
* `groupHomology.transferRetractionOfIsUnitIndex`, `groupHomology.coresSectionOfIsUnitIndex`,
  `groupHomology.eq_zero_iff_forall_prime_exists_transfer_sylow_eq_zero`,
  `groupHomology.isZero_of_isZero_sylow`, `groupHomology.SymThree`.
-/

public noncomputable section
universe u
open CategoryTheory Limits MonoidalCategory TensorProduct

namespace Rep
section FreeAndTensor
variable (k G α : Type u) [CommRing k] [Group G]
/-- Morphism `F_k[G](α) ⟶ Ind_⊥^G (α →₀ k)` sending `single a (single 1 1) ↦ ⟦1 ⊗ₜ single a 1⟧`. -/
def freeToIndBot : Rep.free.{u, u, u} k G α ⟶ Rep.indBot k G (α →₀ k) :=
  Rep.freeLift.{u, u, u} k G (Rep.indBot k G (α →₀ k)) fun a ↦ Representation.IndV.mk
    (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) (α →₀ k)) 1
      (Finsupp.single a 1)

/-- Defining expression for `Rep.freeToIndBot`. -/
theorem freeToIndBot_def : freeToIndBot k G α = Rep.freeLift.{u, u, u} k G
    (Rep.indBot k G (α →₀ k)) fun a ↦ Representation.IndV.mk (⊥ : Subgroup G).subtype
      (Representation.trivial k (⊥ : Subgroup G) (α →₀ k)) 1 (Finsupp.single a 1) := (rfl)

@[simp, grind =] theorem freeToIndBot_hom_single_single (a : α) (g : G) (r : k) :
    (dsimp% only ((freeToIndBot k G α).hom (Finsupp.single a (MonoidAlgebra.single g r)))) =
      r • Representation.IndV.mk (⊥ : Subgroup G).subtype
        (Representation.trivial k (⊥ : Subgroup G) (α →₀ k)) g⁻¹ (Finsupp.single a 1) :=
  (Representation.freeLift_single_single (V := Representation.IndV (⊥ : Subgroup G).subtype
    (Representation.trivial k (⊥ : Subgroup G) (α →₀ k))) (Representation.ind
    (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) (α →₀ k))) a g r
    (fun b ↦ Representation.IndV.mk (⊥ : Subgroup G).subtype
      (Representation.trivial k (⊥ : Subgroup G) (α →₀ k)) 1 (Finsupp.single b 1))).trans <|
  congrArg (r • ·) <| (Representation.ind_mk (⊥ : Subgroup G).subtype
    (Representation.trivial k (⊥ : Subgroup G) (α →₀ k)) g 1 (Finsupp.single a 1)).trans
    (congrArg (fun x ↦ Representation.IndV.mk (⊥ : Subgroup G).subtype
      (Representation.trivial k (⊥ : Subgroup G) (α →₀ k)) x (Finsupp.single a 1)) (one_mul g⁻¹))

/-- Morphism `Ind_⊥^G (α →₀ k) ⟶ F_k[G](α)` via `Rep.fromIndBot` on `single a r ↦ single a 1`. -/
def indBotToFree : Rep.indBot k G (α →₀ k) ⟶ Rep.free.{u, u, u} k G α :=
  Rep.fromIndBot (Rep.free.{u, u, u} k G α)
    (Finsupp.lsum k fun a ↦ Finsupp.lsingle a ∘ₗ MonoidAlgebra.lsingle 1)

/-- Defining expression for `Rep.indBotToFree`. -/
theorem indBotToFree_def : indBotToFree k G α = Rep.fromIndBot (Rep.free.{u, u, u} k G α)
    (Finsupp.lsum k fun a ↦ Finsupp.lsingle a ∘ₗ MonoidAlgebra.lsingle 1) := (rfl)

/-- Evaluation of `Rep.indBotToFree` on an induced generator `⟦g ⊗ₜ single a r⟧`. -/
theorem indBotToFree_hom_mk_single (g : G) (a : α) (r : k) :
    (indBotToFree k G α).hom (Representation.IndV.mk (⊥ : Subgroup G).subtype
        (Representation.trivial k (⊥ : Subgroup G) (α →₀ k)) g (Finsupp.single a r)) =
      Finsupp.single a (MonoidAlgebra.single g⁻¹ r) := by
  rw [indBotToFree_def, Rep.fromIndBot_hom_mk]; simp

/-- Explicit isomorphism `F_k[G](α) ≅ Ind_⊥^G (α →₀ k)` of `k[G]`-representations. -/
def freeIsoIndBot : Rep.free.{u, u, u} k G α ≅ Rep.indBot k G (α →₀ k) where
  hom := freeToIndBot k G α
  inv := indBotToFree k G α
  hom_inv_id := Rep.free_ext _ _ _ _ _ fun a ↦ by
    change (indBotToFree k G α).hom ((freeToIndBot k G α).hom (Finsupp.single a
      (MonoidAlgebra.single 1 1))) = Finsupp.single a (MonoidAlgebra.single 1 1)
    rw [freeToIndBot_hom_single_single, one_smul, inv_one, indBotToFree_hom_mk_single, inv_one]
  inv_hom_id := Rep.indBot_hom_ext fun v ↦ by
    refine LinearMap.congr_fun (f := (indBotToFree k G α ≫ freeToIndBot k G α).hom.toLinearMap ∘ₗ
      Representation.IndV.mk (⊥ : Subgroup G).subtype
        (Representation.trivial k (⊥ : Subgroup G) (α →₀ k)) 1)
      (g := Representation.IndV.mk (⊥ : Subgroup G).subtype
        (Representation.trivial k (⊥ : Subgroup G) (α →₀ k)) 1)
      (Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring ?_) v
    change (freeToIndBot k G α).hom ((indBotToFree k G α).hom (Representation.IndV.mk
      (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) (α →₀ k)) 1
      (Finsupp.single a 1))) = Representation.IndV.mk (⊥ : Subgroup G).subtype
      (Representation.trivial k (⊥ : Subgroup G) (α →₀ k)) 1 (Finsupp.single a 1)
    rw [indBotToFree_hom_mk_single, inv_one, freeToIndBot_hom_single_single, one_smul, inv_one]

@[simp, grind =] theorem freeIsoIndBot_hom :
    (freeIsoIndBot k G α).hom = freeToIndBot k G α := (rfl)

@[simp, grind =] theorem freeIsoIndBot_inv :
    (freeIsoIndBot k G α).inv = indBotToFree k G α := (rfl)
variable {k G α}
/-- Trivial-subgroup tensor identification `trivial k ⊥ X ⊗ Res_⊥^G A ≅ trivial k ⊥ (X ⊗_k A)`. -/
def trivialTensorResBotIso (X : Type u) [AddCommGroup X] [Module k X] (A : Rep.{u} k G) :
    Rep.trivial k (⊥ : Subgroup G) X ⊗ Rep.res (⊥ : Subgroup G).subtype A ≅
      Rep.trivial k (⊥ : Subgroup G) (X ⊗[k] A.V) :=
  Rep.mkIso <| .mk (LinearEquiv.refl k (X ⊗[k] A.V)) fun s ↦ by
    obtain rfl : s = 1 := Subsingleton.elim s 1; ext; simp

/-- Diagonal tensor projection isomorphism `(Ind_⊥^G X) ⊗ A ≅ Ind_⊥^G (X ⊗_k A)`. -/
def indBotTensorIso (X : Type u) [AddCommGroup X] [Module k X] (A : Rep.{u} k G) :
    Rep.indBot k G X ⊗ A ≅ Rep.indBot k G (X ⊗[k] A.V) :=
  (TauCeti.indProjection (⊥ : Subgroup G).subtype (Rep.trivial k (⊥ : Subgroup G) X) A).symm ≪≫
    (Rep.indFunctor.{u, u, u, u} k (⊥ : Subgroup G).subtype).mapIso (trivialTensorResBotIso X A)

/-- Defining expression for `Rep.indBotTensorIso`. -/
theorem indBotTensorIso_def (X : Type u) [AddCommGroup X] [Module k X] (A : Rep.{u} k G) :
    indBotTensorIso X A = (TauCeti.indProjection (⊥ : Subgroup G).subtype
      (Rep.trivial k (⊥ : Subgroup G) X) A).symm ≪≫
        (Rep.indFunctor.{u, u, u, u} k (⊥ : Subgroup G).subtype).mapIso
          (trivialTensorResBotIso X A) := (rfl)

/-- Forward evaluation of `Rep.indBotTensorIso` on `⟦g ⊗ₜ x⟧ ⊗ₜ a`. -/
theorem indBotTensorIso_hom_hom_mk_tmul (X : Type u) [AddCommGroup X] [Module k X]
    (A : Rep.{u} k G) (g : G) (x : X) (a : A) :
    (indBotTensorIso X A).hom.hom (Representation.IndV.mk (⊥ : Subgroup G).subtype
        (Representation.trivial k (⊥ : Subgroup G) X) g x ⊗ₜ[k] a) =
      Representation.IndV.mk (⊥ : Subgroup G).subtype
        (Representation.trivial k (⊥ : Subgroup G) (X ⊗[k] A.V)) g (x ⊗ₜ[k] A.ρ g a) := by
  refine (congrArg ((Rep.indFunctor.{u, u, u, u} k (⊥ : Subgroup G).subtype).map
      (trivialTensorResBotIso X A).hom).hom (TauCeti.indProjection_inv_hom_apply
      (⊥ : Subgroup G).subtype (Rep.trivial k (⊥ : Subgroup G) X) A g x a)).trans ?_
  simp [Rep.indMap, trivialTensorResBotIso]

/-- Inverse evaluation of `Rep.indBotTensorIso` on `⟦g ⊗ₜ (x ⊗ₜ a)⟧`. -/
theorem indBotTensorIso_inv_hom_mk_tmul (X : Type u) [AddCommGroup X] [Module k X]
    (A : Rep.{u} k G) (g : G) (x : X) (a : A) :
    (indBotTensorIso X A).inv.hom (Representation.IndV.mk (⊥ : Subgroup G).subtype
        (Representation.trivial k (⊥ : Subgroup G) (X ⊗[k] A.V)) g (x ⊗ₜ[k] a)) =
      Representation.IndV.mk (⊥ : Subgroup G).subtype
        (Representation.trivial k (⊥ : Subgroup G) X) g x ⊗ₜ[k] A.ρ g⁻¹ a := by
  have h1 : ((Rep.indFunctor.{u, u, u, u} k (⊥ : Subgroup G).subtype).map
      (trivialTensorResBotIso X A).inv).hom (Representation.IndV.mk (⊥ : Subgroup G).subtype
        (Representation.trivial k (⊥ : Subgroup G) (X ⊗[k] A.V)) g (x ⊗ₜ[k] a)) =
      Representation.IndV.mk (⊥ : Subgroup G).subtype
        (Rep.trivial k (⊥ : Subgroup G) X ⊗ Rep.res (⊥ : Subgroup G).subtype A).ρ g
        (x ⊗ₜ[k] a) := by simp [Rep.indMap, trivialTensorResBotIso]
  exact (congrArg (TauCeti.indProjection (⊥ : Subgroup G).subtype
    (Rep.trivial k (⊥ : Subgroup G) X) A).hom.hom h1).trans (TauCeti.indProjection_hom_hom_apply
      (⊥ : Subgroup G).subtype (Rep.trivial k (⊥ : Subgroup G) X) A g x a)

variable (α) in
/-- Diagonal tensor product `F_k[G](α) ⊗ A ≅ Ind_⊥^G ((α →₀ k) ⊗_k A)`. -/
def freeTensorIsoIndBot (A : Rep.{u} k G) :
    Rep.free.{u, u, u} k G α ⊗ A ≅ Rep.indBot k G ((α →₀ k) ⊗[k] A.V) :=
  whiskerRightIso (freeIsoIndBot k G α) A ≪≫ indBotTensorIso (α →₀ k) A

variable (α) in
/-- Defining expression for `Rep.freeTensorIsoIndBot`. -/
theorem freeTensorIsoIndBot_def (A : Rep.{u} k G) : freeTensorIsoIndBot α A =
    whiskerRightIso (freeIsoIndBot k G α) A ≪≫ indBotTensorIso (α →₀ k) A := (rfl)

@[simp] theorem freeTensorIsoIndBot_hom (A : Rep.{u} k G) : (freeTensorIsoIndBot α A).hom =
    (freeToIndBot k G α ▷ A) ≫ (indBotTensorIso (α →₀ k) A).hom := (rfl)

@[simp] theorem freeTensorIsoIndBot_inv (A : Rep.{u} k G) : (freeTensorIsoIndBot α A).inv =
    (indBotTensorIso (α →₀ k) A).inv ≫ (indBotToFree k G α ▷ A) := (rfl)

variable (α) in
/-- Diagonal tensor product `A ⊗ F_k[G](α) ≅ Ind_⊥^G ((α →₀ k) ⊗_k A)`. -/
def tensorFreeIsoIndBot (A : Rep.{u} k G) :
    A ⊗ Rep.free.{u, u, u} k G α ≅ Rep.indBot k G ((α →₀ k) ⊗[k] A.V) :=
  β_ A (Rep.free.{u, u, u} k G α) ≪≫ freeTensorIsoIndBot α A

variable (α) in
/-- Defining expression for `Rep.tensorFreeIsoIndBot`. -/
theorem tensorFreeIsoIndBot_def (A : Rep.{u} k G) :
    tensorFreeIsoIndBot α A = β_ A (Rep.free.{u, u, u} k G α) ≪≫ freeTensorIsoIndBot α A := (rfl)

@[simp] theorem tensorFreeIsoIndBot_hom (A : Rep.{u} k G) : (tensorFreeIsoIndBot α A).hom =
    (β_ A (Rep.free.{u, u, u} k G α)).hom ≫ (freeTensorIsoIndBot α A).hom := (rfl)

/-- Diagonal tensor product `k[G] ⊗ A ≅ Ind_⊥^G (k ⊗_k A)`. -/
def leftRegularTensorIsoIndBot (A : Rep.{u} k G) :
    Rep.leftRegular k G ⊗ A ≅ Rep.indBot k G (k ⊗[k] A.V) :=
  whiskerRightIso Rep.indBotIsoLeftRegular.symm A ≪≫ indBotTensorIso k A

/-- Defining expression for `Rep.leftRegularTensorIsoIndBot`. -/
theorem leftRegularTensorIsoIndBot_def (A : Rep.{u} k G) : leftRegularTensorIsoIndBot A =
    whiskerRightIso Rep.indBotIsoLeftRegular.symm A ≪≫ indBotTensorIso k A := (rfl)

@[simp] theorem leftRegularTensorIsoIndBot_hom (A : Rep.{u} k G) :
    A.leftRegularTensorIsoIndBot.hom =
      (Rep.indBotIsoLeftRegular.inv ▷ A) ≫ (indBotTensorIso k A).hom := (rfl)
end FreeAndTensor
end Rep

namespace groupHomology
section FreeAcyclicity
variable {k G : Type u} [CommRing k] [Group G]
/-- Positive-degree group homology of any free `k[G]`-module `Rep.free k G α` vanishes. -/
theorem isZero_free_succ (α : Type u) (n : ℕ) :
    IsZero (groupHomology (Rep.free.{u, u, u} k G α) (n + 1)) :=
  (isZero_indBot_succ (G := G) _ n).of_iso ((functor k G _).mapIso (Rep.freeIsoIndBot k G α))

/-- Positive-degree subgroup homology of `Res_S^G (Rep.free k G α)` vanishes for every `S ≤ G`. -/
theorem isZero_res_free_succ (S : Subgroup G) (α : Type u) (n : ℕ) :
    IsZero (groupHomology (Rep.res S.subtype (Rep.free.{u, u, u} k G α)) (n + 1)) :=
  (isZero_res_indBot_succ S _ n).of_iso
    ((functor k S _).mapIso ((Rep.resFunctor S.subtype).mapIso (Rep.freeIsoIndBot k G α)))

/-- Positive-degree group homology of `(Ind_⊥^G X) ⊗ A` vanishes for every `X` and `A`. -/
theorem isZero_indBot_tensor_succ (X : Type u) [AddCommGroup X] [Module k X] (A : Rep.{u} k G)
    (n : ℕ) : IsZero (groupHomology (Rep.indBot k G X ⊗ A) (n + 1)) :=
  (isZero_indBot_succ (G := G) _ n).of_iso ((functor k G _).mapIso (Rep.indBotTensorIso X A))

/-- Positive-degree subgroup homology of `Res_S^G ((Ind_⊥^G X) ⊗ A)` vanishes for every `S ≤ G`. -/
theorem isZero_res_indBot_tensor_succ (S : Subgroup G) (X : Type u) [AddCommGroup X] [Module k X]
    (A : Rep.{u} k G) (n : ℕ) :
    IsZero (groupHomology (Rep.res S.subtype (Rep.indBot k G X ⊗ A)) (n + 1)) :=
  (isZero_res_indBot_succ S _ n).of_iso
    ((functor k S _).mapIso ((Rep.resFunctor S.subtype).mapIso (Rep.indBotTensorIso X A)))

/-- Positive-degree group homology of `Rep.free k G α ⊗ A` vanishes. -/
theorem isZero_free_tensor_succ (α : Type u) (A : Rep.{u} k G) (n : ℕ) :
    IsZero (groupHomology (Rep.free.{u, u, u} k G α ⊗ A) (n + 1)) :=
  (isZero_indBot_succ (G := G) _ n).of_iso ((functor k G _).mapIso (Rep.freeTensorIsoIndBot α A))

/-- Positive-degree subgroup homology of `Res_S^G (Rep.free k G α ⊗ A)` vanishes for `S ≤ G`. -/
theorem isZero_res_free_tensor_succ (S : Subgroup G) (α : Type u) (A : Rep.{u} k G) (n : ℕ) :
    IsZero (groupHomology (Rep.res S.subtype (Rep.free.{u, u, u} k G α ⊗ A)) (n + 1)) :=
  (isZero_res_indBot_succ S _ n).of_iso
    ((functor k S _).mapIso ((Rep.resFunctor S.subtype).mapIso (Rep.freeTensorIsoIndBot α A)))

/-- Positive-degree group homology of `A ⊗ Rep.free k G α` vanishes. -/
theorem isZero_tensor_free_succ (A : Rep.{u} k G) (α : Type u) (n : ℕ) :
    IsZero (groupHomology (A ⊗ Rep.free.{u, u, u} k G α) (n + 1)) :=
  (isZero_indBot_succ (G := G) _ n).of_iso ((functor k G _).mapIso (Rep.tensorFreeIsoIndBot α A))

/-- Positive-degree subgroup homology of `Res_S^G (A ⊗ Rep.free k G α)` vanishes for `S ≤ G`. -/
theorem isZero_res_tensor_free_succ (S : Subgroup G) (A : Rep.{u} k G) (α : Type u) (n : ℕ) :
    IsZero (groupHomology (Rep.res S.subtype (A ⊗ Rep.free.{u, u, u} k G α)) (n + 1)) :=
  (isZero_res_indBot_succ S _ n).of_iso
    ((functor k S _).mapIso ((Rep.resFunctor S.subtype).mapIso (Rep.tensorFreeIsoIndBot α A)))

variable (k G) in
/-- Positive-degree group homology of the left regular representation `k[G]` vanishes. -/
theorem isZero_leftRegular_succ (n : ℕ) : IsZero (groupHomology (Rep.leftRegular k G) (n + 1)) :=
  (isZero_indBot_succ (G := G) k n).of_iso ((functor k G _).mapIso Rep.indBotIsoLeftRegular.symm)

/-- Positive-degree group homology of `k[G] ⊗ A` vanishes. -/
theorem isZero_leftRegular_tensor_succ (A : Rep.{u} k G) (n : ℕ) :
    IsZero (groupHomology (Rep.leftRegular k G ⊗ A) (n + 1)) :=
  (isZero_indBot_succ (G := G) _ n).of_iso ((functor k G _).mapIso (A.leftRegularTensorIsoIndBot))

/-- Positive-degree subgroup homology of `Res_S^G (k[G] ⊗ A)` vanishes for every `S ≤ G`. -/
theorem isZero_res_leftRegular_tensor_succ (S : Subgroup G) (A : Rep.{u} k G) (n : ℕ) :
    IsZero (groupHomology (Rep.res S.subtype (Rep.leftRegular k G ⊗ A)) (n + 1)) :=
  (isZero_res_indBot_succ S _ n).of_iso
    ((functor k S _).mapIso ((Rep.resFunctor S.subtype).mapIso (Rep.leftRegularTensorIsoIndBot A)))
end FreeAcyclicity

section DimensionShift
variable {k G : Type u} [CommRing k] [Group G]
/-- **Downward dimension shifting in group homology**: `H_{n+2}(G, A) ≅ H_{n+1}(G, Ω₁ A)`. -/
def dimensionShiftDownIso (A : Rep.{u} k G) (n : ℕ) :
    groupHomology A (n + 2) ≅ groupHomology (Rep.dimensionShiftDown A) (n + 1) :=
  (map_chainsFunctor_shortExact (X := ShortComplex.mk (Rep.dimensionShiftDownι A)
    (Rep.indBotCounit A) (Rep.dimensionShiftDownι_comp_indBotCounit A))
    (Rep.dimensionShiftDownSES_def A ▸ Rep.dimensionShiftDownSES_shortExact A)).δIso
    (n + 2) (n + 1) rfl (isZero_indBot_succ A.V (n + 1)) (isZero_indBot_succ A.V n)

@[simp] theorem dimensionShiftDownIso_hom (A : Rep.{u} k G) (n : ℕ) :
    (dimensionShiftDownIso A n).hom = δ (X := ShortComplex.mk (Rep.dimensionShiftDownι A)
      (Rep.indBotCounit A) (Rep.dimensionShiftDownι_comp_indBotCounit A))
      (Rep.dimensionShiftDownSES_def A ▸ Rep.dimensionShiftDownSES_shortExact A)
      (n + 2) (n + 1) rfl := (rfl)

@[simp] theorem isZero_dimensionShiftDown_iff (A : Rep.{u} k G) (n : ℕ) :
    IsZero (groupHomology (Rep.dimensionShiftDown A) (n + 1)) ↔ IsZero (groupHomology A (n + 2)) :=
  (dimensionShiftDownIso A n).isZero_iff.symm

/-- Naturality of the forward downward dimension-shifting isomorphism in `f : A ⟶ B`. -/
@[reassoc] theorem dimensionShiftDownIso_hom_naturality {A B : Rep.{u} k G} (f : A ⟶ B) (n : ℕ) :
    map (MonoidHom.id G) f (n + 2) ≫ (dimensionShiftDownIso B n).hom =
      (dimensionShiftDownIso A n).hom ≫
        map (MonoidHom.id G) (Rep.dimensionShiftDownMap f) (n + 1) := by
  let Φ : ShortComplex.mk (Rep.dimensionShiftDownι A) (Rep.indBotCounit A)
        (Rep.dimensionShiftDownι_comp_indBotCounit A) ⟶
      (ShortComplex.mk (Rep.dimensionShiftDownι B) (Rep.indBotCounit B)
        (Rep.dimensionShiftDownι_comp_indBotCounit B)).map (Rep.resFunctor (MonoidHom.id G)) :=
    ⟨Rep.dimensionShiftDownMap f, Rep.indBotMap f, f, Rep.dimensionShiftDownι_naturality f,
      Rep.indBotCounit_naturality f⟩
  rw [dimensionShiftDownIso_hom, dimensionShiftDownIso_hom]
  exact (TauCeti.groupHomology.δ_naturality (MonoidHom.id G)
    (Rep.dimensionShiftDownSES_def A ▸ Rep.dimensionShiftDownSES_shortExact A)
    (Rep.dimensionShiftDownSES_def B ▸ Rep.dimensionShiftDownSES_shortExact B)
    Φ (n + 2) (n + 1) rfl).symm

/-- Naturality of the inverse downward dimension-shifting isomorphism in `f : A ⟶ B`. -/
@[reassoc] theorem dimensionShiftDownIso_inv_naturality {A B : Rep.{u} k G} (f : A ⟶ B) (n : ℕ) :
    map (MonoidHom.id G) (Rep.dimensionShiftDownMap f) (n + 1) ≫ (dimensionShiftDownIso B n).inv =
      (dimensionShiftDownIso A n).inv ≫ map (MonoidHom.id G) f (n + 2) := by
  rw [Iso.comp_inv_eq, Category.assoc, dimensionShiftDownIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- In degree `1 → 0`, the downward connecting map `H₁(G, A) ⟶ H₀(G, Ω₁ A)` is a monomorphism. -/
theorem mono_δ_dimensionShiftDown_zero (A : Rep.{u} k G) :
    Mono (δ (X := ShortComplex.mk (Rep.dimensionShiftDownι A) (Rep.indBotCounit A)
        (Rep.dimensionShiftDownι_comp_indBotCounit A))
      (Rep.dimensionShiftDownSES_def A ▸ Rep.dimensionShiftDownSES_shortExact A) 1 0 rfl) :=
  mono_δ_of_isZero _ 0 (isZero_indBot_succ A.V 0)

/-- The image of `δ : H₁(G, A) ⟶ H₀(G, Ω₁ A)` equals `ker(H₀(G, Ω₁ A) ⟶ H₀(G, Ind_⊥^G A))`. -/
theorem range_δ_dimensionShiftDown_zero_eq_ker (A : Rep.{u} k G) :
    LinearMap.range (δ (X := ShortComplex.mk (Rep.dimensionShiftDownι A) (Rep.indBotCounit A)
          (Rep.dimensionShiftDownι_comp_indBotCounit A))
        (Rep.dimensionShiftDownSES_def A ▸ Rep.dimensionShiftDownSES_shortExact A) 1 0 rfl).hom =
      LinearMap.ker ((functor k G 0).map (Rep.dimensionShiftDownι A)).hom :=
  (mapShortComplex₁_exact (X := ShortComplex.mk (Rep.dimensionShiftDownι A) (Rep.indBotCounit A)
      (Rep.dimensionShiftDownι_comp_indBotCounit A))
    (Rep.dimensionShiftDownSES_def A ▸ Rep.dimensionShiftDownSES_shortExact A)
    (i := 1) (j := 0) rfl).moduleCat_range_eq_ker

/-- **Restricted downward dimension shifting**: `H_{n+2}(S, Res_S A) ≅ H_{n+1}(S, Res_S Ω₁ A)`. -/
def dimensionShiftDownResIso (A : Rep.{u} k G) (S : Subgroup G) (n : ℕ) :
    groupHomology (Rep.res S.subtype A) (n + 2) ≅
      groupHomology (Rep.res S.subtype (Rep.dimensionShiftDown A)) (n + 1) :=
  (map_chainsFunctor_shortExact (X := (ShortComplex.mk (Rep.dimensionShiftDownι A)
    (Rep.indBotCounit A) (Rep.dimensionShiftDownι_comp_indBotCounit A)).map
    (Rep.resFunctor S.subtype)) (by simpa only [Rep.dimensionShiftDownSES_def] using
      Rep.dimensionShiftDownSES_res_shortExact A S.subtype)).δIso
    (n + 2) (n + 1) rfl (isZero_res_indBot_succ S A.V (n + 1)) (isZero_res_indBot_succ S A.V n)

@[simp] theorem dimensionShiftDownResIso_hom (A : Rep.{u} k G) (S : Subgroup G) (n : ℕ) :
    (dimensionShiftDownResIso A S n).hom = δ (X := (ShortComplex.mk (Rep.dimensionShiftDownι A)
      (Rep.indBotCounit A) (Rep.dimensionShiftDownι_comp_indBotCounit A)).map
      (Rep.resFunctor S.subtype)) (by simpa only [Rep.dimensionShiftDownSES_def] using
        Rep.dimensionShiftDownSES_res_shortExact A S.subtype) (n + 2) (n + 1) rfl := (rfl)

@[simp] theorem isZero_res_dimensionShiftDown_iff (A : Rep.{u} k G) (S : Subgroup G) (n : ℕ) :
    IsZero (groupHomology (Rep.res S.subtype (Rep.dimensionShiftDown A)) (n + 1)) ↔
      IsZero (groupHomology (Rep.res S.subtype A) (n + 2)) :=
  (dimensionShiftDownResIso A S n).isZero_iff.symm

/-- Naturality of the restricted downward dimension-shifting isomorphism in `f : A ⟶ B`. -/
@[reassoc] theorem dimensionShiftDownResIso_hom_naturality {A B : Rep.{u} k G} (f : A ⟶ B)
    (S : Subgroup G) (n : ℕ) :
    map (MonoidHom.id S) ((Rep.resFunctor S.subtype).map f) (n + 2) ≫
        (dimensionShiftDownResIso B S n).hom = (dimensionShiftDownResIso A S n).hom ≫
        map (MonoidHom.id S) ((Rep.resFunctor S.subtype).map (Rep.dimensionShiftDownMap f))
          (n + 1) := by
  let ψ := (Rep.resFunctor S.subtype).mapShortComplex.map (Rep.dimensionShiftDownSESMap f)
  have h₁ : ψ.τ₁ = (Rep.resFunctor S.subtype).map (Rep.dimensionShiftDownMap f) := by
    rw [Functor.mapShortComplex_map_τ₁, Rep.dimensionShiftDownSESMap_τ₁]
  have h₃ : ψ.τ₃ = (Rep.resFunctor S.subtype).map f := by
    rw [Functor.mapShortComplex_map_τ₃, Rep.dimensionShiftDownSESMap_τ₃]
  rw [dimensionShiftDownResIso_hom, dimensionShiftDownResIso_hom, ← functor_map, ← functor_map,
    ← h₁, ← h₃]
  exact (HomologicalComplex.HomologySequence.δ_naturality
    ((chainsFunctor k S).mapShortComplex.map ψ)
    (map_chainsFunctor_shortExact
      (by simpa only [Rep.dimensionShiftDownSES_def, Functor.mapShortComplex_obj] using
        Rep.dimensionShiftDownSES_res_shortExact A S.subtype))
    (map_chainsFunctor_shortExact
      (by simpa only [Rep.dimensionShiftDownSES_def, Functor.mapShortComplex_obj] using
        Rep.dimensionShiftDownSES_res_shortExact B S.subtype)) (n + 2) (n + 1) rfl).symm

/-- Naturality of the inverse restricted downward dimension-shifting isomorphism in `f : A ⟶ B`. -/
@[reassoc] theorem dimensionShiftDownResIso_inv_naturality {A B : Rep.{u} k G} (f : A ⟶ B)
    (S : Subgroup G) (n : ℕ) :
    map (MonoidHom.id S) ((Rep.resFunctor S.subtype).map (Rep.dimensionShiftDownMap f)) (n + 1) ≫
        (dimensionShiftDownResIso B S n).inv = (dimensionShiftDownResIso A S n).inv ≫
        map (MonoidHom.id S) ((Rep.resFunctor S.subtype).map f) (n + 2) := by
  rw [Iso.comp_inv_eq, Category.assoc, dimensionShiftDownResIso_hom_naturality,
    Iso.inv_hom_id_assoc]

/-- After restriction to `S ≤ G`, `δ : H₁(S, Res_S A) ⟶ H₀(S, Res_S Ω₁ A)` is a monomorphism. -/
theorem mono_δ_res_dimensionShiftDown_zero (A : Rep.{u} k G) (S : Subgroup G) :
    Mono (δ (X := (ShortComplex.mk (Rep.dimensionShiftDownι A) (Rep.indBotCounit A)
        (Rep.dimensionShiftDownι_comp_indBotCounit A)).map (Rep.resFunctor S.subtype))
      (by simpa only [Rep.dimensionShiftDownSES_def] using
        Rep.dimensionShiftDownSES_res_shortExact A S.subtype) 1 0 rfl) :=
  mono_δ_of_isZero _ 0 (isZero_res_indBot_succ S A.V 0)

/-- After restriction to `S ≤ G`, `range δ = ker(H₀(S, Res_S Ω₁ A) ⟶ H₀(S, Res_S Ind_⊥^G A))`. -/
theorem range_δ_res_dimensionShiftDown_zero_eq_ker (A : Rep.{u} k G) (S : Subgroup G) :
    LinearMap.range (δ (X := (ShortComplex.mk (Rep.dimensionShiftDownι A) (Rep.indBotCounit A)
          (Rep.dimensionShiftDownι_comp_indBotCounit A)).map (Rep.resFunctor S.subtype))
        (by simpa only [Rep.dimensionShiftDownSES_def] using
          Rep.dimensionShiftDownSES_res_shortExact A S.subtype) 1 0 rfl).hom =
      LinearMap.ker
        ((functor k S 0).map ((Rep.resFunctor S.subtype).map (Rep.dimensionShiftDownι A))).hom :=
  (mapShortComplex₁_exact (X := (ShortComplex.mk (Rep.dimensionShiftDownι A) (Rep.indBotCounit A)
      (Rep.dimensionShiftDownι_comp_indBotCounit A)).map (Rep.resFunctor S.subtype))
    (by simpa only [Rep.dimensionShiftDownSES_def] using
      Rep.dimensionShiftDownSES_res_shortExact A S.subtype) (i := 1) (j := 0)
    rfl).moduleCat_range_eq_ker
end DimensionShift
section AugmentationShift
variable (k G : Type u) [CommRing k] [Group G]
/-- **Augmentation dimension shifting**: `H_{n+2}(G, k) ≅ H_{n+1}(G, I_G)`. -/
def augmentationShiftIso (n : ℕ) :
    groupHomology (Rep.trivial k G k) (n + 2) ≅ groupHomology (Rep.augmentationIdeal k G) (n + 1) :=
  (map_chainsFunctor_shortExact (X := ShortComplex.mk (Rep.augmentationι k G)
    (Rep.augmentation k G) (Rep.augmentationι_comp_augmentation k G))
    (Rep.augmentationSES_def k G ▸ Rep.augmentationSES_shortExact k G)).δIso
    (n + 2) (n + 1) rfl (isZero_leftRegular_succ k G (n + 1)) (isZero_leftRegular_succ k G n)

@[simp] theorem augmentationShiftIso_hom (n : ℕ) : (augmentationShiftIso k G n).hom =
    δ (X := ShortComplex.mk (Rep.augmentationι k G) (Rep.augmentation k G)
      (Rep.augmentationι_comp_augmentation k G))
      (Rep.augmentationSES_def k G ▸ Rep.augmentationSES_shortExact k G)
      (n + 2) (n + 1) rfl := (rfl)

@[simp] theorem isZero_augmentationIdeal_iff (n : ℕ) :
    IsZero (groupHomology (Rep.augmentationIdeal k G) (n + 1)) ↔
      IsZero (groupHomology (Rep.trivial k G k) (n + 2)) :=
  (augmentationShiftIso k G n).isZero_iff.symm
section AugmentationRes
variable {G} (S : Subgroup G)
/-- **Restricted augmentation dimension shifting**: `H_{n+2}(S, k) ≅ H_{n+1}(S, Res_S I_G)`. -/
def augmentationShiftResIso (n : ℕ) : groupHomology (Rep.res S.subtype (Rep.trivial k G k)) (n + 2)
    ≅ groupHomology (Rep.res S.subtype (Rep.augmentationIdeal k G)) (n + 1) :=
  (map_chainsFunctor_shortExact (X := (ShortComplex.mk (Rep.augmentationι k G)
    (Rep.augmentation k G) (Rep.augmentationι_comp_augmentation k G)).map
    (Rep.resFunctor S.subtype)) (by simpa only [Rep.augmentationSES_def] using
      Rep.augmentationSES_res_shortExact k G S.subtype)).δIso (n + 2) (n + 1) rfl
    (TauCeti.groupHomology.isZero_res_leftRegular_succ S (n + 1))
    (TauCeti.groupHomology.isZero_res_leftRegular_succ S n)

@[simp] theorem augmentationShiftResIso_hom (n : ℕ) : (augmentationShiftResIso k S n).hom =
    δ (X := (ShortComplex.mk (Rep.augmentationι k G) (Rep.augmentation k G)
        (Rep.augmentationι_comp_augmentation k G)).map (Rep.resFunctor S.subtype))
      (by simpa only [Rep.augmentationSES_def] using
        Rep.augmentationSES_res_shortExact k G S.subtype) (n + 2) (n + 1) rfl := (rfl)

@[simp] theorem isZero_res_augmentationIdeal_iff (n : ℕ) :
    IsZero (groupHomology (Rep.res S.subtype (Rep.augmentationIdeal k G)) (n + 1)) ↔
      IsZero (groupHomology (Rep.res S.subtype (Rep.trivial k G k)) (n + 2)) :=
  (augmentationShiftResIso k S n).isZero_iff.symm

/-- Over any `S ≤ G`, the restricted map `δ : H₁(S, k) ⟶ H₀(S, Res_S I_G)` is a monomorphism. -/
theorem mono_δ_augmentation_res_zero : Mono (δ (X := (ShortComplex.mk (Rep.augmentationι k G)
    (Rep.augmentation k G) (Rep.augmentationι_comp_augmentation k G)).map
    (Rep.resFunctor S.subtype)) (by simpa only [Rep.augmentationSES_def] using
      Rep.augmentationSES_res_shortExact k G S.subtype) 1 0 rfl) :=
  mono_δ_of_isZero _ 0 (TauCeti.groupHomology.isZero_res_leftRegular_succ S 0)
end AugmentationRes
/-- Over `G`, the augmentation `k[G] ⟶ k` induces an isomorphism `H₀(G, k[G]) ⟶ H₀(G, k)`. -/
theorem isIso_map_augmentation_zero :
    IsIso (map (B := Rep.trivial k G k) (MonoidHom.id G) (Rep.augmentation k G) 0) := by
  let s : H0 (Rep.trivial k G k) ⟶ H0 (Rep.leftRegular k G) :=
    (H0IsoOfIsTrivial (Rep.trivial k G k)).hom ≫
      ModuleCat.ofHom (MonoidAlgebra.lsingle (1 : G)) ≫ H0π (Rep.leftRegular k G)
  refine ⟨⟨s, ?_, ?_⟩⟩
  · rw [← cancel_epi (H0π (Rep.leftRegular k G))]
    refine ModuleCat.hom_ext <| MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring ?_
    rw [← Category.assoc, H0π_comp_map]
    change s (H0π (Rep.trivial k G k) ((Rep.augmentation k G).hom (MonoidAlgebra.single g 1))) =
      H0π (Rep.leftRegular k G) (MonoidAlgebra.single g 1)
    have haug : (Rep.augmentation k G).hom (MonoidAlgebra.single g 1) = (1 : k) := by simp
    have hs : s (H0π (Rep.trivial k G k) (1 : k)) =
        H0π (Rep.leftRegular k G) (MonoidAlgebra.single 1 1) := by
      simp [s, ← H0IsoOfIsTrivial_inv_eq_π]
    have hact : (Rep.leftRegular k G).ρ g (MonoidAlgebra.single 1 1) =
        MonoidAlgebra.single g 1 := by simp
    rw [haug, hs]; refine (TauCeti.groupHomology.H0π_eq_iff (Rep.leftRegular k G)).2 ?_
    rw [← neg_sub, neg_mem_iff, ← hact]
    exact Representation.Coinvariants.sub_mem_ker g (MonoidAlgebra.single 1 1)
  · rw [← cancel_epi (H0π (Rep.trivial k G k))]
    refine ModuleCat.hom_ext <| LinearMap.ext_ring ?_
    have hs : (H0π (Rep.trivial k G k) ≫ s) (1 : k) =
        H0π (Rep.leftRegular k G) (MonoidAlgebra.single 1 1) := by
      simp [s, ← H0IsoOfIsTrivial_inv_eq_π]
    change (map (B := Rep.trivial k G k) (MonoidHom.id G) (Rep.augmentation k G) 0)
        ((H0π (Rep.trivial k G k) ≫ s) (1 : k)) = H0π (Rep.trivial k G k) (1 : k)
    rw [hs, ← ModuleCat.comp_apply, H0π_comp_map]; simp

/-- Over `G`, the inclusion `I_G ⟶ k[G]` induces the zero map `H₀(G, I_G) ⟶ H₀(G, k[G])`. -/
@[simp] theorem map_augmentationι_zero :
    map (B := Rep.leftRegular k G) (MonoidHom.id G) (Rep.augmentationι k G) 0 = 0 := by
  have := isIso_map_augmentation_zero k G
  rw [← cancel_mono (map (B := Rep.trivial k G k) (MonoidHom.id G) (Rep.augmentation k G) 0),
    Limits.zero_comp, ← map_id_comp, Rep.augmentationι_comp_augmentation, ← functor_map,
    Functor.map_zero]

/-- Degree-`1 → 0` augmentation dimension-shifting isomorphism `H₁(G, k) ≅ H₀(G, I_G)`. -/
def augmentationShiftZeroIso :
    groupHomology (Rep.trivial k G k) 1 ≅ groupHomology (Rep.augmentationIdeal k G) 0 := by
  let hAug : (ShortComplex.mk (Rep.augmentationι k G) (Rep.augmentation k G)
      (Rep.augmentationι_comp_augmentation k G)).ShortExact :=
    Rep.augmentationSES_def k G ▸ Rep.augmentationSES_shortExact k G
  have : Mono (δ hAug 1 0 rfl) := mono_δ_of_isZero hAug 0 (isZero_leftRegular_succ k G 0)
  have hsc := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    (mapShortComplex₁ hAug (i := 1) (j := 0) rfl)).1
    (mapShortComplex₁_exact hAug (i := 1) (j := 0) rfl)
  have hg0 : (mapShortComplex₁ hAug (i := 1) (j := 0) rfl).g = 0 := by
    change (functor k G 0).map (Rep.augmentationι k G) = 0
    rw [functor_map]; exact map_augmentationι_zero k G
  have : Epi (δ hAug 1 0 rfl) :=
    (ModuleCat.epi_iff_surjective _).2 fun y ↦ (hsc y).1 (by rw [hg0]; rfl)
  have : IsIso (δ hAug 1 0 rfl) := isIso_of_mono_of_epi _
  exact asIso (δ hAug 1 0 rfl)

@[simp] theorem augmentationShiftZeroIso_hom :
    (augmentationShiftZeroIso k G).hom = δ (X := ShortComplex.mk (Rep.augmentationι k G)
      (Rep.augmentation k G) (Rep.augmentationι_comp_augmentation k G))
      (Rep.augmentationSES_def k G ▸ Rep.augmentationSES_shortExact k G) 1 0 rfl := (rfl)

/-- Explicit additive equivalence `Gᵃᵇ ⊗[ℤ] k ≃+ (I_G)_G` sending `[g] ⊗ a ↦ ⟦[g⁻¹]a - [1]a⟧`. -/
def abelianizationTensorEquivAugmentationCoinvariants :
    (Additive (Group.Abelianization G) ⊗[ℤ] k) ≃+ (Rep.augmentationIdeal k G).ρ.Coinvariants :=
  (H1AddEquivOfIsTrivial (Rep.trivial k G k)).symm.trans <|
    (augmentationShiftZeroIso k G ≪≫ H0Iso (Rep.augmentationIdeal k G)).toLinearEquiv.toAddEquiv

/-- Defining expression for `groupHomology.abelianizationTensorEquivAugmentationCoinvariants`. -/
theorem abelianizationTensorEquivAugmentationCoinvariants_def :
    abelianizationTensorEquivAugmentationCoinvariants k G =
      (H1AddEquivOfIsTrivial (Rep.trivial k G k)).symm.trans (augmentationShiftZeroIso k G ≪≫
        H0Iso (Rep.augmentationIdeal k G)).toLinearEquiv.toAddEquiv := (rfl)

@[simp, grind =] theorem abelianizationTensorEquivAugmentationCoinvariants_tmul (g : G) (a : k) :
    abelianizationTensorEquivAugmentationCoinvariants k G
        (Additive.ofMul (Group.Abelianization.of g) ⊗ₜ[ℤ] a) =
      Representation.Coinvariants.mk (Rep.augmentationIdeal k G).ρ
        (TauCeti.AugmentationIdeal.singleSub k G a g⁻¹) := by
  change (H0Iso (Rep.augmentationIdeal k G)).hom ((augmentationShiftZeroIso k G).hom
      ((H1AddEquivOfIsTrivial (Rep.trivial k G k)).symm
        (Additive.ofMul (Group.Abelianization.of g) ⊗ₜ[ℤ] a))) = _
  rw [H1AddEquivOfIsTrivial_symm_tmul, ← mkH1OfIsTrivial_apply, augmentationShiftZeroIso_hom,
    TauCeti.groupHomology.δ_mkH1OfIsTrivial, H0π_comp_H0Iso_hom_apply]
end AugmentationShift

section TransferSylow
open TauCeti.groupHomology
variable {k G : Type u} [CommRing k] [Group G]
private lemma inv_unit_mul_index {S : Subgroup G} (h : IsUnit (S.index : k)) :
    ((h.unit⁻¹ : kˣ) : k) * (S.index : k) = 1 :=
  (congrArg (((h.unit⁻¹ : kˣ) : k) * ·) h.unit_spec.symm).trans <|
    (Units.val_mul h.unit⁻¹ h.unit).symm.trans (by rw [inv_mul_cancel, Units.val_one])

/-- Explicit `k`-linear retraction `([G : S] : k)⁻¹ • cor_S^G` of `transfer A S n`. -/
def transferRetractionOfIsUnitIndex (A : Rep.{u} k G) (S : Subgroup G) (h : IsUnit (S.index : k))
    (n : ℕ) : groupHomology (Rep.res S.subtype A) n ⟶ groupHomology A n :=
  ((h.unit⁻¹ : kˣ) : k) • map S.subtype (𝟙 (Rep.res S.subtype A)) n

/-- Defining expression for `groupHomology.transferRetractionOfIsUnitIndex`. -/
theorem transferRetractionOfIsUnitIndex_def (A : Rep.{u} k G) (S : Subgroup G)
    (h : IsUnit (S.index : k)) (n : ℕ) : transferRetractionOfIsUnitIndex A S h n =
      ((h.unit⁻¹ : kˣ) : k) • map S.subtype (𝟙 (Rep.res S.subtype A)) n := (rfl)

@[reassoc (attr := simp)] theorem transfer_comp_transferRetractionOfIsUnitIndex (A : Rep.{u} k G)
    (S : Subgroup G) [S.FiniteIndex] (h : IsUnit (S.index : k)) (n : ℕ) :
    transfer A S n ≫ transferRetractionOfIsUnitIndex A S h n = 𝟙 _ := by
  rw [transferRetractionOfIsUnitIndex_def, Linear.comp_smul, transfer_comp_map_subtype_id,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_unit_mul_index h, one_smul]

/-- Split monomorphism structure on `transfer A S n` when `([G : S] : k)` is a unit. -/
def splitMonoTransferOfIsUnitIndex (A : Rep.{u} k G) (S : Subgroup G) [S.FiniteIndex]
    (h : IsUnit (S.index : k)) (n : ℕ) : SplitMono (transfer A S n) :=
  ⟨transferRetractionOfIsUnitIndex A S h n, transfer_comp_transferRetractionOfIsUnitIndex A S h n⟩

/-- Homological transfer `tr_S^G` is injective when `([G : S] : k)` is a unit. -/
theorem transfer_injective_of_isUnit_index {A : Rep.{u} k G} {S : Subgroup G} [S.FiniteIndex]
    (h : IsUnit (S.index : k)) (n : ℕ) : Function.Injective (transfer A S n) :=
  (ModuleCat.mono_iff_injective _).1 (splitMonoTransferOfIsUnitIndex A S h n).mono

/-- Homological transfer `tr_S^G` is a monomorphism when `[G : S]` is a unit in `k`. -/
theorem mono_transfer_of_isUnit_index {A : Rep.{u} k G} {S : Subgroup G} [S.FiniteIndex]
    (h : IsUnit (S.index : k)) (n : ℕ) : Mono (transfer A S n) :=
  (splitMonoTransferOfIsUnitIndex A S h n).mono

/-- Explicit `k`-linear section `([G : S] : k)⁻¹ • tr_S^G` of corestriction. -/
def coresSectionOfIsUnitIndex (A : Rep.{u} k G) (S : Subgroup G) [S.FiniteIndex]
    (h : IsUnit (S.index : k)) (n : ℕ) :
    groupHomology A n ⟶ groupHomology (Rep.res S.subtype A) n :=
  ((h.unit⁻¹ : kˣ) : k) • transfer A S n

/-- Defining expression for `groupHomology.coresSectionOfIsUnitIndex`. -/
theorem coresSectionOfIsUnitIndex_def (A : Rep.{u} k G) (S : Subgroup G) [S.FiniteIndex]
    (h : IsUnit (S.index : k)) (n : ℕ) :
    coresSectionOfIsUnitIndex A S h n = ((h.unit⁻¹ : kˣ) : k) • transfer A S n := (rfl)

@[reassoc (attr := simp)] theorem coresSectionOfIsUnitIndex_comp_cores (A : Rep.{u} k G)
    (S : Subgroup G) [S.FiniteIndex] (h : IsUnit (S.index : k)) (n : ℕ) :
    coresSectionOfIsUnitIndex A S h n ≫ map S.subtype (𝟙 (Rep.res S.subtype A)) n = 𝟙 _ := by
  rw [coresSectionOfIsUnitIndex_def, Linear.smul_comp, transfer_comp_map_subtype_id,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_unit_mul_index h, one_smul]

/-- Split epimorphism structure on corestriction when `([G : S] : k)` is a unit. -/
def splitEpiCoresOfIsUnitIndex (A : Rep.{u} k G) (S : Subgroup G) [S.FiniteIndex]
    (h : IsUnit (S.index : k)) (n : ℕ) : SplitEpi (map S.subtype (𝟙 (Rep.res S.subtype A)) n) :=
  ⟨coresSectionOfIsUnitIndex A S h n, coresSectionOfIsUnitIndex_comp_cores A S h n⟩

/-- Corestriction `cor_S^G` is surjective when `([G : S] : k)` is a unit. -/
theorem cores_surjective_of_isUnit_index {A : Rep.{u} k G} {S : Subgroup G} [S.FiniteIndex]
    (h : IsUnit (S.index : k)) (n : ℕ) :
    Function.Surjective (map S.subtype (𝟙 (Rep.res S.subtype A)) n) :=
  (ModuleCat.epi_iff_surjective _).1 (splitEpiCoresOfIsUnitIndex A S h n).epi

/-- Corestriction `cor_S^G` is an epimorphism when `[G : S]` is a unit in `k`. -/
theorem epi_cores_of_isUnit_index {A : Rep.{u} k G} {S : Subgroup G} [S.FiniteIndex]
    (h : IsUnit (S.index : k)) (n : ℕ) : Epi (map S.subtype (𝟙 (Rep.res S.subtype A)) n) :=
  (splitEpiCoresOfIsUnitIndex A S h n).epi

/-- **Coprime-family joint injectivity (Bézout form)**: if `∑ i, c i * [G : S i] = 1` in `ℤ`, any
class `x ∈ H_n(G, A)` killed by every `transfer A (S i) n` vanishes. -/
theorem eq_zero_of_forall_transfer_eq_zero_of_sum_zsmul_index_eq_one
    {ι : Type*} [Fintype ι] {A : Rep.{u} k G} {S : ι → Subgroup G} [∀ i, (S i).FiniteIndex]
    (hc : ∃ c : ι → ℤ, ∑ i, c i * ((S i).index : ℤ) = 1) {n : ℕ} {x : groupHomology A n}
    (hx : ∀ i, transfer A (S i) n x = 0) : x = 0 := by
  obtain ⟨c, hc⟩ := hc
  calc x = (1 : ℤ) • x := (one_smul ℤ x).symm
    _ = (∑ i, c i * ((S i).index : ℤ)) • x := by rw [hc]
    _ = ∑ i, (c i * ((S i).index : ℤ)) • x := Finset.sum_smul
    _ = ∑ i, c i • (((S i).index : ℤ) • x) := by simp_rw [mul_smul]
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [natCast_zsmul, index_nsmul_eq_zero_of_transfer_eq_zero (hx i), smul_zero]

private lemma finset_gcd_nsmul_eq_zero {ι M : Type*} [AddCommGroup M] (s : Finset ι) (f : ι → ℕ)
    {x : M} (h : ∀ i ∈ s, f i • x = 0) : s.gcd f • x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => have hempty : (∅ : Finset ι).gcd f = 0 := Finset.gcd_empty; rw [hempty, zero_smul]
  | insert a s _ ih =>
    have hgcd : (insert a s).gcd f = Nat.gcd (f a) (s.gcd f) := Finset.gcd_insert
    rw [hgcd, ← natCast_zsmul, Nat.gcd_eq_gcd_ab, add_smul, mul_comm (f a : ℤ),
      mul_comm ((s.gcd f : ℕ) : ℤ), mul_smul, mul_smul, natCast_zsmul, natCast_zsmul,
      h a (Finset.mem_insert_self a s), ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)),
      smul_zero, smul_zero, add_zero]

/-- **Coprime-family joint injectivity (`Finset.gcd` form)**: if `s.gcd (fun i ↦ [G : S i]) = 1`,
any class `x ∈ H_n(G, A)` killed by `transfer A (S i) n` for all `i ∈ s` vanishes. -/
theorem eq_zero_of_forall_mem_transfer_eq_zero_of_gcd_index_eq_one
    {ι : Type*} {s : Finset ι} {A : Rep.{u} k G} {S : ι → Subgroup G} [∀ i, (S i).FiniteIndex]
    (hgcd : s.gcd (fun i ↦ (S i).index) = 1) {n : ℕ} {x : groupHomology A n}
    (hx : ∀ i ∈ s, transfer A (S i) n x = 0) : x = 0 := by
  have h := finset_gcd_nsmul_eq_zero s (fun i ↦ (S i).index) (x := x) fun i hi ↦
    index_nsmul_eq_zero_of_transfer_eq_zero (hx i hi)
  rwa [hgcd, one_smul] at h

section PrimaryAndGlobalSylow
variable [Finite G]
/-- **Primary Sylow transfer injectivity**: on finite `G`, any `x ∈ H_n(G, A)` killed by `p ^ j`
and by transfer to a Sylow `p`-subgroup `P` vanishes. -/
theorem eq_zero_of_pow_nsmul_eq_zero_of_transfer_sylow_eq_zero (A : Rep.{u} k G) (n p : ℕ)
    [Fact p.Prime] (P : Sylow p G) {x : groupHomology A n} {j : ℕ} (hx : p ^ j • x = 0)
    (htr : transfer A (P : Subgroup G) n x = 0) : x = 0 :=
  (nsmul_eq_zero_iff_of_coprime <| Nat.Coprime.pow_left j <|
    (Nat.Prime.coprime_iff_not_dvd ‹Fact p.Prime›.out).2 (Sylow.not_dvd_index P)).1
    ⟨hx, index_nsmul_eq_zero_of_transfer_eq_zero htr⟩

/-- When `((p ^ j : ℕ) : k) = 0`, the index `[G : P]` of `P : Sylow p G` is a unit in `k`. -/
theorem isUnit_index_sylow_of_pow_cast_eq_zero (p : ℕ) [Fact p.Prime] (P : Sylow p G)
    {j : ℕ} (hpj : ((p ^ j : ℕ) : k) = 0) : IsUnit (((P : Subgroup G).index : ℕ) : k) := by
  have hcop : Nat.Coprime (p ^ j) (P : Subgroup G).index := Nat.Coprime.pow_left j <|
    (Nat.Prime.coprime_iff_not_dvd ‹Fact p.Prime›.out).2 (Sylow.not_dvd_index P)
  have hbez : ((p ^ j : ℕ) : ℤ) * Nat.gcdA (p ^ j) (P : Subgroup G).index +
      ((P : Subgroup G).index : ℤ) * Nat.gcdB (p ^ j) (P : Subgroup G).index = 1 := by
    have h := Nat.gcd_eq_gcd_ab (p ^ j) (P : Subgroup G).index
    rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h.symm
  refine IsUnit.of_mul_eq_one (Nat.gcdB (p ^ j) (P : Subgroup G).index : k) ?_
  have hcast := congrArg (Int.cast (R := k)) hbez
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hpj, zero_mul, zero_add,
    Int.cast_one] at hcast; exact hcast

/-- When `((p ^ j : ℕ) : k) = 0`, transfer to a Sylow `p`-subgroup `P` is a split monomorphism. -/
def splitMonoTransferSylowOfPowCastEqZero (A : Rep.{u} k G) (n p : ℕ) [Fact p.Prime]
    (P : Sylow p G) {j : ℕ} (hpj : ((p ^ j : ℕ) : k) = 0) :
    SplitMono (transfer A (P : Subgroup G) n) :=
  splitMonoTransferOfIsUnitIndex A (P : Subgroup G)
    (isUnit_index_sylow_of_pow_cast_eq_zero p P hpj) n

/-- When `((p ^ j : ℕ) : k) = 0`, corestriction from `P : Sylow p G` is a split epimorphism. -/
def splitEpiCoresSylowOfPowCastEqZero (A : Rep.{u} k G) (n p : ℕ) [Fact p.Prime] (P : Sylow p G)
    {j : ℕ} (hpj : ((p ^ j : ℕ) : k) = 0) :
    SplitEpi (map (P : Subgroup G).subtype (𝟙 (Rep.res (P : Subgroup G).subtype A)) n) :=
  splitEpiCoresOfIsUnitIndex A (P : Subgroup G) (isUnit_index_sylow_of_pow_cast_eq_zero p P hpj) n

/-- When `((p ^ j : ℕ) : k) = 0`, transfer to a Sylow `p`-subgroup `P` is a monomorphism. -/
theorem mono_transfer_sylow_of_pow_cast_eq_zero (A : Rep.{u} k G) (n p : ℕ) [Fact p.Prime]
    (P : Sylow p G) {j : ℕ} (hpj : ((p ^ j : ℕ) : k) = 0) : Mono (transfer A (P : Subgroup G) n) :=
  (splitMonoTransferSylowOfPowCastEqZero A n p P hpj).mono

/-- When `((p ^ j : ℕ) : k) = 0`, corestriction from a Sylow `p`-subgroup `P` is an epimorphism. -/
theorem epi_cores_sylow_of_pow_cast_eq_zero (A : Rep.{u} k G) (n p : ℕ) [Fact p.Prime]
    (P : Sylow p G) {j : ℕ} (hpj : ((p ^ j : ℕ) : k) = 0) :
    Epi (map (P : Subgroup G).subtype (𝟙 (Rep.res (P : Subgroup G).subtype A)) n) :=
  (splitEpiCoresSylowOfPowCastEqZero A n p P hpj).epi

/-- **Global Sylow transfer injectivity**: in positive degree `n + 1` on finite `G`, `x = 0` if
for every prime `p ∣ |G|` its transfer to some Sylow `p`-subgroup vanishes. -/
theorem eq_zero_of_transfer_sylow_eq_zero (A : Rep.{u} k G) (n : ℕ) {x : groupHomology A (n + 1)}
    (h : ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G → ∃ P : Sylow p G,
      transfer A (P : Subgroup G) (n + 1) x = 0) : x = 0 := by
  suffices hsub : ∀ (m : ℕ) (y : groupHomology A (n + 1)), m ∣ Nat.card G → 0 < m →
      m • y = 0 → (∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G → ∃ P : Sylow p G,
        transfer A (P : Subgroup G) (n + 1) y = 0) → y = 0 from
    hsub _ x dvd_rfl Nat.card_pos (natCard_nsmul_eq_zero x) h
  intro m
  induction m using Nat.recOnPrimePow with
  | zero => exact fun _ _ h0 _ _ ↦ absurd h0 (lt_irrefl 0)
  | one => exact fun y _ _ hy _ ↦ by simpa using hy
  | prime_pow_mul a p m hp _ hm ih =>
    intro y hdiv hpos hy htr
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P, hP⟩ := htr p (((dvd_pow_self p hm.ne').trans (dvd_mul_right _ _)).trans hdiv)
    exact ih y ((dvd_mul_left _ _).trans hdiv) (Nat.pos_of_mul_pos_left hpos)
      (eq_zero_of_pow_nsmul_eq_zero_of_transfer_sylow_eq_zero A (n + 1) p P (j := m)
        (by rw [← mul_smul, hy]) (by rw [map_nsmul, hP, smul_zero])) htr

/-- **Global Sylow transfer characterization of zero**: in positive degree `n + 1` on finite `G`,
`x = 0` iff for every prime `p ∣ |G|` some `P : Sylow p G` kills `x` under `transfer`. -/
theorem eq_zero_iff_forall_prime_exists_transfer_sylow_eq_zero (A : Rep.{u} k G) (n : ℕ)
    (x : groupHomology A (n + 1)) : x = 0 ↔ ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G →
      ∃ P : Sylow p G, transfer A (P : Subgroup G) (n + 1) x = 0 := by
  refine ⟨?_, eq_zero_of_transfer_sylow_eq_zero A n⟩
  rintro rfl p _ _; obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G)); exact ⟨P, map_zero _⟩

/-- **Global Sylow vanishing criterion**: in positive degree `n + 1` on finite `G`,
`H_{n+1}(G, A) = 0` whenever for every prime `p ∣ |G|` some `P : Sylow p G` has
`H_{n+1}(P, Res_P A) = 0`. -/
theorem isZero_of_isZero_sylow (A : Rep.{u} k G) (n : ℕ) (h : ∀ (p : ℕ) [Fact p.Prime],
    p ∣ Nat.card G → ∃ P : Sylow p G,
      IsZero (groupHomology (Rep.res (P : Subgroup G).subtype A) (n + 1))) :
    IsZero (groupHomology A (n + 1)) := by
  have : Subsingleton (groupHomology A (n + 1)) :=
    subsingleton_of_forall_eq 0 fun x ↦ eq_zero_of_transfer_sylow_eq_zero A n fun p _ hp ↦
      let ⟨P, hP⟩ := h p hp; ⟨P, (ModuleCat.subsingleton_of_isZero hP).allEq _ _⟩
  exact ModuleCat.isZero_of_subsingleton _
end PrimaryAndGlobalSylow
end TransferSylow

section SymThreeWitnesses
open TauCeti.groupHomology
/-- Symmetric group `S₃ = Equiv.Perm (Fin 3)` of order `6` (`C₃ ⋊ C₂`). -/
abbrev SymThree : Type := Equiv.Perm (Fin 3)
namespace SymThree
/-- `SymThree` is a nontrivial finite group. -/
instance instNontrivial : Nontrivial SymThree := ⟨Equiv.swap 0 1, 1, by decide⟩

/-- Trivial `ZMod 2`-representation of `S₃` on `ZMod 2`. -/
abbrev zmodTwoRep : Rep (ZMod 2) SymThree := Rep.trivial (ZMod 2) SymThree (ZMod 2)

/-- Trivial `ℤ`-linear representation of `S₃` on `ZMod 3`. -/
abbrev zmodThreeRep : Rep ℤ SymThree := Rep.trivial ℤ SymThree (ZMod 3)

/-- Transposition `(0 1) ∈ S₃` of order `2`. -/
def swapElem : SymThree := Equiv.swap 0 1

/-- `3`-cycle `(0 1 2) ∈ S₃` of order `3`. -/
def cycleElem : SymThree := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Subgroup `{1, (0 1)} ≤ S₃` of order `2`. -/
def twoSubgroup : Subgroup SymThree where
  carrier := {g | g = 1 ∨ g = swapElem}
  mul_mem' {a b} ha hb := by revert a b ha hb; decide
  one_mem' := Or.inl rfl
  inv_mem' {a} ha := by revert a ha; decide

/-- Alternating subgroup `A₃ ≤ S₃` of order `3`. -/
abbrev threeSubgroup : Subgroup SymThree := alternatingGroup (Fin 3)

private def finTwoEquivTwoSubgroup : Fin 2 ≃ twoSubgroup where
  toFun i := if i = 0 then ⟨1, Or.inl rfl⟩ else ⟨swapElem, Or.inr rfl⟩
  invFun g := if g.val = 1 then 0 else 1
  left_inv i := by revert i; decide
  right_inv x := by
    rcases x with ⟨g, rfl | rfl⟩
    · exact Subtype.ext (by simp)
    · have hne : swapElem ≠ 1 := by decide
      exact Subtype.ext (by simp [hne])

private theorem card_symThree : Nat.card SymThree = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl

private theorem card_twoSubgroup : Nat.card twoSubgroup = 2 := by
  rw [← Nat.card_congr finTwoEquivTwoSubgroup, Nat.card_fin]

private theorem card_threeSubgroup : Nat.card threeSubgroup = 3 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- Explicit Sylow `2`-subgroup `P = {1, (0 1)}` of `S₃`. -/
def sylowTwo : Sylow 2 SymThree :=
  (IsPGroup.of_card (p := 2) (n := 1) (G := twoSubgroup)
    (by rw [card_twoSubgroup, pow_one])).toSylow fun h ↦ by
      have hc := Subgroup.card_mul_index twoSubgroup
      rw [card_twoSubgroup, card_symThree] at hc; omega

/-- Explicit Sylow `3`-subgroup `Q = A₃` of `S₃`. -/
def sylowThree : Sylow 3 SymThree :=
  (IsPGroup.of_card (p := 3) (n := 1) (G := threeSubgroup)
    (by rw [card_threeSubgroup, pow_one])).toSylow fun h ↦ by
      have hc := Subgroup.card_mul_index threeSubgroup
      rw [card_threeSubgroup, card_symThree] at hc; omega

@[simp] theorem coe_sylowTwo : (sylowTwo : Subgroup SymThree) = twoSubgroup := (rfl)

@[simp] theorem coe_sylowThree : (sylowThree : Subgroup SymThree) = threeSubgroup := (rfl)

private lemma mkH1_ne_zero_of_hom {k H : Type} [CommRing k] [Group H] {R : Type} [CommRing R]
    [Nontrivial R] (A : Rep k H) [A.IsTrivial] (e : A ≃ₗ[ℤ] R)
    (φ : H →* Multiplicative R) {g : H} (hg : Multiplicative.toAdd (φ g) = 1)
    {a : A} (ha : e a =
      1) : mkH1OfIsTrivial A (Additive.ofMul (Group.Abelianization.of g)) a ≠ 0 := by
  intro h
  let L : Additive (Group.Abelianization H) →ₗ[ℤ] R :=
    AddMonoidHom.toIntLinearMap (Group.Abelianization.lift φ).toAdditive
  let ev : (Additive (Group.Abelianization H) ⊗[ℤ] A) →ₗ[ℤ] R :=
    TensorProduct.lift ((LinearMap.mul ℤ R ∘ₗ L).compl₂ e.toLinearMap)
  have h1 := congrArg (fun x ↦ ev (H1AddEquivOfIsTrivial A x)) h
  rw [mkH1OfIsTrivial_apply, H1AddEquivOfIsTrivial_single, map_zero, map_zero] at h1
  change L (Additive.ofMul (Group.Abelianization.of g)) * e a = 0 at h1
  have hL : L (Additive.ofMul (Group.Abelianization.of g)) = 1 := by
    change Multiplicative.toAdd (Group.Abelianization.lift φ (Group.Abelianization.of g)) = 1
    rwa [Group.Abelianization.lift_apply_of]
  rw [hL, ha, mul_one] at h1; exact one_ne_zero h1

private def signZModTwoHom : SymThree →* Multiplicative (ZMod 2) where
  toFun g := if Equiv.Perm.sign g = 1 then 1 else Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' a b := by revert a b; decide

/-- Nonzero class `[(0 1)] ⊗ 1 ∈ H₁(S₃, ZMod 2)`. -/
def h1ZModTwoClass : H1 zmodTwoRep :=
  mkH1OfIsTrivial zmodTwoRep (.ofMul (.of swapElem)) (1 : ZMod 2)

/-- Defining expression for `groupHomology.SymThree.h1ZModTwoClass`. -/
theorem h1ZModTwoClass_def : h1ZModTwoClass =
    mkH1OfIsTrivial zmodTwoRep (Additive.ofMul (Group.Abelianization.of swapElem)) (1 : ZMod 2) :=
      (rfl)

/-- `H₁(S₃, ZMod 2)` is nontrivial (`h1ZModTwoClass ≠ 0`). -/
theorem h1ZModTwoClass_ne_zero : h1ZModTwoClass ≠ 0 :=
  mkH1_ne_zero_of_hom zmodTwoRep (.refl ℤ (ZMod 2)) signZModTwoHom (by decide) rfl

/-- Transfer `H₁(S₃, ZMod 2) ⟶ H₁(sylowTwo, Res (ZMod 2))` is injective. -/
theorem transfer_sylowTwo_injective :
    Function.Injective (transfer zmodTwoRep (sylowTwo : Subgroup SymThree) 1) :=
  transfer_injective_of_isUnit_index (isUnit_index_sylow_of_pow_cast_eq_zero 2 sylowTwo (j := 1)
    (by rw [pow_one]; exact ZMod.natCast_self 2)) 1

/-- Active Sylow `2`-transfer witness: `transfer zmodTwoRep sylowTwo 1 h1ZModTwoClass ≠ 0`. -/
theorem transfer_sylowTwo_h1ZModTwoClass_ne_zero :
    transfer zmodTwoRep (sylowTwo : Subgroup SymThree) 1 h1ZModTwoClass ≠ 0 := fun h ↦
  h1ZModTwoClass_ne_zero <| transfer_sylowTwo_injective (h.trans (map_zero _).symm)

private theorem sq_mem_commutators (g : SymThree) :
    g ^ 2 = 1 ∨ g ^ 2 = swapElem * Equiv.swap 1 2 * swapElem⁻¹ * (Equiv.swap 1 2)⁻¹ ∨
      g ^ 2 = (swapElem * Equiv.swap 1 2 * swapElem⁻¹ * (Equiv.swap 1 2)⁻¹)⁻¹ := by
  revert g; decide

private lemma comm_eq_one_in_commGroup {H : Type*} [CommGroup H] (u v : H) :
    u * v * u⁻¹ * v⁻¹ = 1 := by rw [mul_right_comm u v u⁻¹, mul_inv_cancel, one_mul, mul_inv_cancel]

private theorem two_nsmul_abelianization_eq_zero (x : Additive (Group.Abelianization SymThree)) :
    2 • x = 0 := by
  obtain ⟨g, rfl⟩ : ∃ g : SymThree, Additive.ofMul (Group.Abelianization.of g) = x :=
    QuotientGroup.mk'_surjective _ x.toMul
  rw [← ofMul_pow, ← map_pow]
  have hg2 : Group.Abelianization.of (g ^ 2) = 1 := by
    rcases sq_mem_commutators g with h | h | h
    · rw [h, map_one]
    · rw [h, map_mul, map_mul, map_mul, map_inv, map_inv, comm_eq_one_in_commGroup]
    · rw [h, map_inv, map_mul, map_mul, map_mul, map_inv, map_inv, comm_eq_one_in_commGroup,
        inv_one]
  rw [hg2, ofMul_one]

/-- On `S₃`, first integral homology with `ZMod 3` coefficients vanishes: `H₁(S₃, ZMod 3) = 0`. -/
theorem isZero_H1_zmodThreeRep : IsZero (H1 zmodThreeRep) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices Subsingleton (Additive (Group.Abelianization SymThree) ⊗[ℤ] ZMod 3) from
    (H1AddEquivOfIsTrivial zmodThreeRep).injective.subsingleton
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul x a =>
    have hx : (2 : ℤ) • x = 0 := by exact_mod_cast two_nsmul_abelianization_eq_zero x
    have ha : (3 : ℤ) • a = 0 := by
      have h3 : (3 : ℕ) • a = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      exact_mod_cast h3
    calc x ⊗ₜ[ℤ] a = ((3 : ℤ) - (2 : ℤ)) • (x ⊗ₜ[ℤ] a) := by norm_num
      _ = (3 : ℤ) • (x ⊗ₜ[ℤ] a) - (2 : ℤ) • (x ⊗ₜ[ℤ] a) := sub_smul 3 2 _
      _ = x ⊗ₜ[ℤ] ((3 : ℤ) • a) - ((2 : ℤ) • x) ⊗ₜ[ℤ] a := by
        rw [← TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      _ = 0 := by rw [ha, hx, tmul_zero, zero_tmul, sub_self]
  | add u v hu hv => rw [hu, hv, add_zero]

private def threeSubgroupToZModThree : threeSubgroup →* Multiplicative (ZMod 3) where
  toFun g := if g.val = 1 then 1 else if g.val = cycleElem then Multiplicative.ofAdd 1
    else Multiplicative.ofAdd 2
  map_one' := rfl
  map_mul' a b := by revert a b; decide

/-- Generator `(0 1 2)` viewed inside `threeSubgroup = A₃`. -/
def cycleSubgroupElem : threeSubgroup := ⟨cycleElem, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

/-- On the Sylow `3`-subgroup `Q = A₃ ≤ S₃`, `H₁(Q, Res_Q (ZMod 3)) ≠ 0`, proving that the
converse of `isZero_of_isZero_sylow` fails in general. -/
theorem not_isZero_H1_res_sylowThree_zmodThreeRep :
    ¬ IsZero (H1 (Rep.res (sylowThree : Subgroup SymThree).subtype zmodThreeRep)) := fun hzero ↦
  mkH1_ne_zero_of_hom (Rep.res threeSubgroup.subtype zmodThreeRep) (.refl ℤ (ZMod 3))
    threeSubgroupToZModThree (g := cycleSubgroupElem) (by decide) (a := (1 : ZMod 3)) rfl <|
    (ModuleCat.subsingleton_of_isZero hzero).allEq _ 0
end SymThree

/-- Non-vacuity witness: on `S₃`, `H₁(S₃, ZMod 2) ≠ 0` and Sylow `2`-transfer is injective and
nonzero. -/
theorem exists_nontrivial_sylow_transfer_injective :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Nontrivial G) (P : Sylow 2 G)
      (A : Rep (ZMod 2) G) (x : groupHomology A 1), x ≠ 0 ∧
      Function.Injective (transfer A (P : Subgroup G) 1) ∧ transfer A (P : Subgroup G) 1 x ≠ 0 :=
  ⟨SymThree, inferInstance, inferInstance, inferInstance, SymThree.sylowTwo,
    SymThree.zmodTwoRep, SymThree.h1ZModTwoClass, SymThree.h1ZModTwoClass_ne_zero,
    SymThree.transfer_sylowTwo_injective, SymThree.transfer_sylowTwo_h1ZModTwoClass_ne_zero⟩

/-- Sharpness witness for `isZero_of_isZero_sylow`: on `S₃` with `A = ZMod 3` and `Q = A₃`,
`H₁(S₃, ZMod 3) = 0` while `H₁(Q, Res_Q (ZMod 3)) ≠ 0`. -/
theorem exists_isZero_groupHomology_and_not_isZero_sylow :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Nontrivial G) (Q : Sylow 3 G) (A : Rep ℤ G),
      3 ∣ Nat.card G ∧ IsZero (groupHomology A 1) ∧
        ¬ IsZero (groupHomology (Rep.res (Q : Subgroup G).subtype A) 1) :=
  ⟨SymThree, inferInstance, inferInstance, inferInstance, SymThree.sylowThree,
    SymThree.zmodThreeRep, ⟨2, by rw [Nat.card_eq_fintype_card]; decide⟩,
    SymThree.isZero_H1_zmodThreeRep, SymThree.not_isZero_H1_res_sylowThree_zmodThreeRep⟩
end SymThreeWitnesses
end groupHomology
