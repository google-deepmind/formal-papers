module

public import PaperLib.GroupTheory.GroupCohomology.BaerSum
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.SchurMultiplier

import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Commutator.Map
import TauCeti.GroupTheory.Commutator.Product
import TauCeti.GroupTheory.Commutator.Subgroup

/-!
# Schur Multiplier Decomposition of Direct Products and Bilinear Inflation

Direct-product decomposition of second group cohomology and Schur multipliers with trivial
coefficients, bilinear factor sets, and quotient/abelianization inflation:

1. **Bilinear Pairings & Tensor Products**: `MonoidHom.compBilinear`,
   `groupCohomology.bilinearAbelianizationEquiv`, `groupCohomology.bilinearTensorLinearEquiv`,
   `groupCohomology.bilinearTensorAddEquiv`, `groupCohomology.descendBilinearPairing`.
2. **Bilinear Factor Sets & Decomposition**: `TauCeti.FactorSet.bilinearFactorSet`,
   `TauCeti.FactorSet.bilinearPairing`, `TauCeti.FactorSet.isMulCoboundary₂_div_prod_decomp`.
3. **Schur–Künneth Decomposition**: `groupCohomology.h2ProdAddEquiv`,
   `groupCohomology.h2ProdTensorAddEquiv`, `groupCohomology.schurMultiplierProdAddEquiv`,
   `groupCohomology.bilinearH2`, `groupCohomology.mem_bilinearH2_iff_res_eq_zero`, and naturality.
4. **Abelianization & Finite-Order Bilinear Inflation**:
   `groupCohomology.bilinearH2AbelianizationEquiv`, `groupCohomology.exists_bilinear_map_quotient`.
5. **Witness**: `D₃ × D₃` non-trivial bilinear cohomology class inflated from its abelianization.

## References

* Sumana Hatui, *On Projective representations of direct product of groups*, arXiv:2311.11049
  (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement TensorProduct
open CategoryTheory TauCeti

/-! ## 1. Bilinear Pairings, Abelianization, and Tensor Products -/

namespace MonoidHom
section CompBilinear
variable {G₁ G₂ G₁' G₂' M : Type*} [Group G₁] [Group G₂] [Group G₁'] [Group G₂'] [CommGroup M]

/-- Precomposition of a bilinear pairing `b : G₁ →* G₂ →* M` with `f₁` and `f₂`. -/
def compBilinear (b : G₁ →* G₂ →* M) (f₁ : G₁' →* G₁) (f₂ : G₂' →* G₂) : G₁' →* G₂' →* M where
  toFun g₁' := (b (f₁ g₁')).comp f₂
  map_one' := by ext _; simp
  map_mul' _ _ := by ext _; simp

/-- Defining expression for `MonoidHom.compBilinear`. -/
theorem compBilinear_def (b : G₁ →* G₂ →* M) (f₁ : G₁' →* G₁) (f₂ : G₂' →* G₂) :
    b.compBilinear f₁ f₂ =
      { toFun := fun g₁' ↦ (b (f₁ g₁')).comp f₂
        map_one' := by ext _; simp
        map_mul' := fun _ _ ↦ by ext _; simp } := by rfl

@[simp, grind =] theorem compBilinear_apply (b : G₁ →* G₂ →* M) (f₁ : G₁' →* G₁)
    (f₂ : G₂' →* G₂) (g₁' : G₁') (g₂' : G₂') :
    b.compBilinear f₁ f₂ g₁' g₂' = b (f₁ g₁') (f₂ g₂') := by rfl

@[simp] theorem compBilinear_id_id (b : G₁ →* G₂ →* M) :
    b.compBilinear (MonoidHom.id G₁) (MonoidHom.id G₂) = b := by ext _ _; rfl

@[simp] theorem compBilinear_one (f₁ : G₁' →* G₁) (f₂ : G₂' →* G₂) :
    (1 : G₁ →* G₂ →* M).compBilinear f₁ f₂ = 1 := by ext _ _; simp

@[simp] theorem compBilinear_mul (b₁ b₂ : G₁ →* G₂ →* M) (f₁ : G₁' →* G₁) (f₂ : G₂' →* G₂) :
    (b₁ * b₂).compBilinear f₁ f₂ = b₁.compBilinear f₁ f₂ * b₂.compBilinear f₁ f₂ := by ext _ _; simp

@[simp] theorem compBilinear_inv (b : G₁ →* G₂ →* M) (f₁ : G₁' →* G₁) (f₂ : G₂' →* G₂) :
    b⁻¹.compBilinear f₁ f₂ = (b.compBilinear f₁ f₂)⁻¹ := by ext _ _; simp

theorem compBilinear_comp {G₁'' G₂'' : Type*} [Group G₁''] [Group G₂'']
    (b : G₁ →* G₂ →* M) (f₁ : G₁' →* G₁) (f₂ : G₂' →* G₂) (h₁ : G₁'' →* G₁') (h₂ : G₂'' →* G₂') :
    (b.compBilinear f₁ f₂).compBilinear h₁ h₂ = b.compBilinear (f₁.comp h₁) (f₂.comp h₂) := by rfl

end CompBilinear
end MonoidHom

namespace groupCohomology
section BilinearAbelianization
variable (G₁ G₂ M : Type*) [Group G₁] [Group G₂] [CommGroup M]

/-- Universal isomorphism `(G₁ →* G₂ →* M) ≃* (Abelianization G₁ →* Abelianization G₂ →* M)`. -/
def bilinearAbelianizationEquiv :
    (G₁ →* G₂ →* M) ≃* (Group.Abelianization G₁ →* Group.Abelianization G₂ →* M) where
  toFun b := Group.Abelianization.lift
    { toFun := fun g₁ ↦ Group.Abelianization.lift (b g₁)
      map_one' := Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun _ ↦ by simp)
      map_mul' := fun _ _ ↦ Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun _ ↦ by simp) }
  invFun bbar := bbar.compBilinear Group.Abelianization.of Group.Abelianization.of
  left_inv _ := by ext _ _; simp
  right_inv _ := Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun _ ↦
    Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun _ ↦ by simp))
  map_mul' _ _ := Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun _ ↦
    Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun _ ↦ by simp))

@[simp, grind =] theorem bilinearAbelianizationEquiv_apply_of_of (b : G₁ →* G₂ →* M) (g₁ : G₁)
    (g₂ : G₂) : bilinearAbelianizationEquiv G₁ G₂ M b (Group.Abelianization.of g₁)
      (Group.Abelianization.of g₂) = b g₁ g₂ := by rfl

@[simp, grind =] theorem bilinearAbelianizationEquiv_symm_apply
    (bbar : Group.Abelianization G₁ →* Group.Abelianization G₂ →* M) :
    (bilinearAbelianizationEquiv G₁ G₂ M).symm bbar =
      bbar.compBilinear Group.Abelianization.of Group.Abelianization.of := by rfl

private def abelianBilinearToLinearEquiv (A₁ A₂ N : Type*) [CommGroup A₁] [CommGroup A₂]
    [CommGroup N] :
    Additive (A₁ →* A₂ →* N) ≃+ (Additive A₁ →ₗ[ℤ] Additive A₂ →ₗ[ℤ] Additive N) where
  toFun b := AddMonoidHom.toIntLinearMap
    { toFun := fun x₁ ↦ ((Additive.toMul b) (Additive.toMul x₁)).toAdditive.toIntLinearMap
      map_zero' := by ext _; simp, map_add' := fun _ _ ↦ by ext _; simp }
  invFun f := Additive.ofMul
    { toFun := fun a₁ ↦
        { toFun := fun a₂ ↦ Additive.toMul (f (Additive.ofMul a₁) (Additive.ofMul a₂))
          map_one' := by simp, map_mul' := fun _ _ ↦ by simp [map_add] }
      map_one' := by ext _; simp, map_mul' := fun _ _ ↦ by ext _; simp }
  left_inv _ := by ext _ _; rfl
  right_inv _ := by ext _ _; rfl
  map_add' _ _ := by ext _ _; rfl

/-- Additive isomorphism identifying `Additive (G₁ →* G₂ →* M)` with
`Additive (Abelianization G₁) ⊗[ℤ] Additive (Abelianization G₂) →ₗ[ℤ] Additive M`. -/
noncomputable def bilinearTensorLinearEquiv : Additive (G₁ →* G₂ →* M) ≃+
      (Additive (Group.Abelianization G₁) ⊗[ℤ]
        Additive (Group.Abelianization G₂) →ₗ[ℤ] Additive M) :=
  (bilinearAbelianizationEquiv G₁ G₂ M).toAdditive.trans
    ((abelianBilinearToLinearEquiv (Group.Abelianization G₁) (Group.Abelianization G₂) M).trans
      (TensorProduct.lift.equiv (RingHom.id ℤ)
        (Additive (Group.Abelianization G₁)) (Additive (Group.Abelianization G₂))
        (Additive M)).toAddEquiv)

@[simp, grind =] theorem bilinearTensorLinearEquiv_apply_tmul (b : G₁ →* G₂ →* M) (g₁ : G₁)
    (g₂ : G₂) : bilinearTensorLinearEquiv G₁ G₂ M (Additive.ofMul b)
      (Additive.ofMul (Group.Abelianization.of g₁) ⊗ₜ[ℤ]
        Additive.ofMul (Group.Abelianization.of g₂)) =
      Additive.ofMul (b g₁ g₂) := by rfl

@[simp, grind =] theorem bilinearTensorLinearEquiv_symm_apply
    (f : Additive (Group.Abelianization G₁) ⊗[ℤ]
      Additive (Group.Abelianization G₂) →ₗ[ℤ] Additive M)
    (g₁ : G₁) (g₂ : G₂) : Additive.toMul ((bilinearTensorLinearEquiv G₁ G₂ M).symm f) g₁ g₂ =
      Additive.toMul (f (Additive.ofMul (Group.Abelianization.of g₁) ⊗ₜ[ℤ]
        Additive.ofMul (Group.Abelianization.of g₂))) := by rfl

/-- Additive isomorphism identifying `Additive (G₁ →* G₂ →* M)` with
`Additive (Abelianization G₁) ⊗[ℤ] Additive (Abelianization G₂) →+ Additive M`. -/
noncomputable def bilinearTensorAddEquiv : Additive (G₁ →* G₂ →* M) ≃+
      (Additive (Group.Abelianization G₁) ⊗[ℤ] Additive (Group.Abelianization G₂) →+ Additive M) :=
  (bilinearTensorLinearEquiv G₁ G₂ M).trans (addMonoidHomLequivInt ℤ).symm.toAddEquiv

@[simp, grind =] theorem bilinearTensorAddEquiv_apply_tmul (b : G₁ →* G₂ →* M) (g₁ : G₁)
    (g₂ : G₂) : bilinearTensorAddEquiv G₁ G₂ M (Additive.ofMul b)
      (Additive.ofMul (Group.Abelianization.of g₁) ⊗ₜ[ℤ]
        Additive.ofMul (Group.Abelianization.of g₂)) =
      Additive.ofMul (b g₁ g₂) := by rfl

@[simp, grind =] theorem bilinearTensorAddEquiv_symm_apply
    (f : Additive (Group.Abelianization G₁) ⊗[ℤ] Additive (Group.Abelianization G₂) →+ Additive M)
    (g₁ : G₁) (g₂ : G₂) : Additive.toMul ((bilinearTensorAddEquiv G₁ G₂ M).symm f) g₁ g₂ =
      Additive.toMul (f (Additive.ofMul (Group.Abelianization.of g₁) ⊗ₜ[ℤ]
        Additive.ofMul (Group.Abelianization.of g₂))) := by rfl

end BilinearAbelianization

section QuotientDescent
variable {G₁ G₂ Q₁ Q₂ M : Type*} [Group G₁] [Group G₂] [Group Q₁] [Group Q₂] [CommGroup M]

private lemma eq_of_ker_le {G Q K : Type*} [Group G] [Group Q] [Group K]
    (q : G →* Q) (f : G →* K) (hker : q.ker ≤ f.ker) {x y : G} (h : q x = q y) : f x = f y := by
  have hf := MonoidHom.mem_ker.mp (hker (show x * y⁻¹ ∈ q.ker by simp [MonoidHom.mem_ker, h]))
  rw [map_mul, map_inv, mul_inv_eq_one] at hf; exact hf

/-- Descend a bilinear pairing `b : G₁ →* G₂ →* M` along surjections `q₁`, `q₂` whose kernels
lie in the left and right kernels of `b`. -/
noncomputable def descendBilinearPairing (q₁ : G₁ →* Q₁) (hq₁ : Function.Surjective q₁)
    (q₂ : G₂ →* Q₂) (hq₂ : Function.Surjective q₂) (b : G₁ →* G₂ →* M)
    (hker₁ : q₁.ker ≤ b.ker) (hker₂ : ∀ g₁ : G₁, q₂.ker ≤ (b g₁).ker) : Q₁ →* Q₂ →* M where
  toFun x₁ :=
    { toFun := fun x₂ ↦ b (hq₁ x₁).choose (hq₂ x₂).choose
      map_one' := by
        rw [eq_of_ker_le q₂ (b (hq₁ x₁).choose) (hker₂ _)
          ((hq₂ 1).choose_spec.trans (map_one q₂).symm), map_one]
      map_mul' := fun x₂ y₂ ↦ by
        rw [eq_of_ker_le q₂ (b (hq₁ x₁).choose) (hker₂ _)
          (y := (hq₂ x₂).choose * (hq₂ y₂).choose)
          (by rw [map_mul, (hq₂ x₂).choose_spec, (hq₂ y₂).choose_spec, (hq₂ _).choose_spec]),
          map_mul] }
  map_one' := MonoidHom.ext fun x₂ ↦ by
    change b (hq₁ 1).choose (hq₂ x₂).choose = 1
    rw [eq_of_ker_le q₁ b hker₁ (y := 1) ((hq₁ 1).choose_spec.trans (map_one q₁).symm)]; simp
  map_mul' x₁ y₁ := MonoidHom.ext fun x₂ ↦ by
    change b (hq₁ (x₁ * y₁)).choose (hq₂ x₂).choose =
      b (hq₁ x₁).choose (hq₂ x₂).choose * b (hq₁ y₁).choose (hq₂ x₂).choose
    rw [eq_of_ker_le q₁ b hker₁ (y := (hq₁ x₁).choose * (hq₁ y₁).choose)
      ((hq₁ (x₁ * y₁)).choose_spec.trans
        (by rw [map_mul, (hq₁ x₁).choose_spec, (hq₁ y₁).choose_spec]))]; simp

@[simp, grind =] theorem descendBilinearPairing_apply (q₁ : G₁ →* Q₁) (hq₁ : Function.Surjective q₁)
    (q₂ : G₂ →* Q₂) (hq₂ : Function.Surjective q₂) (b : G₁ →* G₂ →* M)
    (hker₁ : q₁.ker ≤ b.ker) (hker₂ : ∀ g₁ : G₁, q₂.ker ≤ (b g₁).ker) (g₁ : G₁) (g₂ : G₂) :
    descendBilinearPairing q₁ hq₁ q₂ hq₂ b hker₁ hker₂ (q₁ g₁) (q₂ g₂) = b g₁ g₂ := by
  change b (hq₁ (q₁ g₁)).choose (hq₂ (q₂ g₂)).choose = b g₁ g₂
  rw [eq_of_ker_le q₁ b hker₁ (hq₁ (q₁ g₁)).choose_spec]
  exact eq_of_ker_le q₂ (b g₁) (hker₂ g₁) (hq₂ (q₂ g₂)).choose_spec

theorem compBilinear_descendBilinearPairing (q₁ : G₁ →* Q₁) (hq₁ : Function.Surjective q₁)
    (q₂ : G₂ →* Q₂) (hq₂ : Function.Surjective q₂) (b : G₁ →* G₂ →* M) (hker₁ : q₁.ker ≤ b.ker)
    (hker₂ : ∀ g₁ : G₁, q₂.ker ≤ (b g₁).ker) :
    (descendBilinearPairing q₁ hq₁ q₂ hq₂ b hker₁ hker₂).compBilinear q₁ q₂ = b := by
  ext _ _; exact descendBilinearPairing_apply q₁ hq₁ q₂ hq₂ b hker₁ hker₂ _ _

theorem descendBilinearPairing_unique (q₁ : G₁ →* Q₁) (hq₁ : Function.Surjective q₁)
    (q₂ : G₂ →* Q₂) (hq₂ : Function.Surjective q₂) {bbar₁ bbar₂ : Q₁ →* Q₂ →* M}
    (h : bbar₁.compBilinear q₁ q₂ = bbar₂.compBilinear q₁ q₂) : bbar₁ = bbar₂ := by
  ext x₁ x₂; obtain ⟨g₁, rfl⟩ := hq₁ x₁; obtain ⟨g₂, rfl⟩ := hq₂ x₂
  exact DFunLike.congr_fun (DFunLike.congr_fun h g₁) g₂

/-- Equivalence `(G₁ →* G₂ →* M) ≃* (Q₁ →* Q₂ →* M)` for surjections with commutator kernels. -/
noncomputable def bilinearQuotientEquivOfLeCommutator (q₁ : G₁ →* Q₁)
    (hq₁ : Function.Surjective q₁) (hq₁ker : q₁.ker ≤ commutator G₁)
    (q₂ : G₂ →* Q₂) (hq₂ : Function.Surjective q₂) (hq₂ker : q₂.ker ≤ commutator G₂) :
    (G₁ →* G₂ →* M) ≃* (Q₁ →* Q₂ →* M) where
  toFun b := descendBilinearPairing q₁ hq₁ q₂ hq₂ b
    (hq₁ker.trans (Group.Abelianization.commutator_le_ker b))
    (fun g₁ ↦ hq₂ker.trans (Group.Abelianization.commutator_le_ker (b g₁)))
  invFun bbar := bbar.compBilinear q₁ q₂
  left_inv b := compBilinear_descendBilinearPairing q₁ hq₁ q₂ hq₂ b _ _
  right_inv _ := descendBilinearPairing_unique q₁ hq₁ q₂ hq₂ (by ext _ _; simp)
  map_mul' _ _ := descendBilinearPairing_unique q₁ hq₁ q₂ hq₂ (by ext _ _; simp)

@[simp, grind =] theorem bilinearQuotientEquivOfLeCommutator_apply (q₁ : G₁ →* Q₁)
    (hq₁ : Function.Surjective q₁) (hq₁ker : q₁.ker ≤ commutator G₁)
    (q₂ : G₂ →* Q₂) (hq₂ : Function.Surjective q₂) (hq₂ker : q₂.ker ≤ commutator G₂)
    (b : G₁ →* G₂ →* M) (g₁ : G₁) (g₂ : G₂) :
    bilinearQuotientEquivOfLeCommutator q₁ hq₁ hq₁ker q₂ hq₂ hq₂ker b (q₁ g₁) (q₂ g₂) = b g₁ g₂ :=
  descendBilinearPairing_apply q₁ hq₁ q₂ hq₂ b
    (hq₁ker.trans (Group.Abelianization.commutator_le_ker b))
    (fun x₁ ↦ hq₂ker.trans (Group.Abelianization.commutator_le_ker (b x₁))) g₁ g₂

@[simp, grind =] theorem bilinearQuotientEquivOfLeCommutator_symm_apply (q₁ : G₁ →* Q₁)
    (hq₁ : Function.Surjective q₁) (hq₁ker : q₁.ker ≤ commutator G₁)
    (q₂ : G₂ →* Q₂) (hq₂ : Function.Surjective q₂) (hq₂ker : q₂.ker ≤ commutator G₂)
    (bbar : Q₁ →* Q₂ →* M) : (bilinearQuotientEquivOfLeCommutator q₁ hq₁ hq₁ker q₂ hq₂ hq₂ker).symm
      bbar = bbar.compBilinear q₁ q₂ := by rfl

end QuotientDescent
end groupCohomology

/-! ## 2. Bilinear Factor Sets and Extracted Commutator Pairings -/

namespace TauCeti.FactorSet
section BilinearFactorSet
variable {G₁ G₂ M : Type*} [Group G₁] [Group G₂] [CommGroup M] [MulDistribMulAction (G₁ × G₂) M]

/-- The **bilinear factor set** attached to `b : G₁ →* G₂ →* M` under a trivial action of
`G₁ × G₂` on `M`, defined by `((g₁, g₂), (g₁', g₂')) ↦ b g₁' g₂`. -/
def bilinearFactorSet (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (b : G₁ →* G₂ →* M) :
    FactorSet (G₁ × G₂) M where
  toFun p := b p.2.1 p.1.2
  isMulCocycle₂' x y z := by
    simp only [htriv, Prod.fst_mul, Prod.snd_mul, map_mul, MonoidHom.mul_apply]
    apply Additive.ofMul.injective; simp only [ofMul_mul]; abel
  map_one_one' := by simp

theorem bilinearFactorSet_def (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (b : G₁ →* G₂ →* M)
    (p : (G₁ × G₂) × (G₁ × G₂)) : bilinearFactorSet htriv b p = b p.2.1 p.1.2 := by rfl

@[simp, grind =] theorem bilinearFactorSet_apply (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (b : G₁ →* G₂ →* M) (g₁ g₁' : G₁) (g₂ g₂' : G₂) :
    bilinearFactorSet htriv b ((g₁, g₂), (g₁', g₂')) = b g₁' g₂ := by rfl

@[simp] theorem bilinearFactorSet_one (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) :
    bilinearFactorSet htriv (1 : G₁ →* G₂ →* M) = 1 := by ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp

@[simp] theorem bilinearFactorSet_mul (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (b₁ b₂ : G₁ →* G₂ →* M) : bilinearFactorSet htriv (b₁ * b₂) =
      bilinearFactorSet htriv b₁ * bilinearFactorSet htriv b₂ := by ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp

@[simp] theorem bilinearFactorSet_inv (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (b : G₁ →* G₂ →* M) :
    bilinearFactorSet htriv b⁻¹ = (bilinearFactorSet htriv b)⁻¹ := by ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp

@[simp] theorem bilinearFactorSet_zpow (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (b : G₁ →* G₂ →* M) (k : ℤ) :
    bilinearFactorSet htriv (b ^ k) = bilinearFactorSet htriv b ^ k := by ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp

/-- Pulling back `bilinearFactorSet htriv b` along `f₁.prodMap f₂`. -/
theorem bilinearFactorSet_comap {G₁' G₂' : Type*} [Group G₁'] [Group G₂']
    [MulDistribMulAction (G₁' × G₂') M] (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (htriv' : ∀ (g' : G₁' × G₂') (m : M), g' • m = m) (b : G₁ →* G₂ →* M)
    (f₁ : G₁' →* G₁) (f₂ : G₂' →* G₂) :
    (bilinearFactorSet htriv b).comap (f₁.prodMap f₂) (fun _ _ ↦ by rw [htriv', htriv]) =
      bilinearFactorSet htriv' (b.compBilinear f₁ f₂) := by ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp

@[simp] theorem bilinearFactorSet_comap_inl [MulDistribMulAction G₁ M]
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m)
    (b : G₁ →* G₂ →* M) : (bilinearFactorSet htriv b).comap (MonoidHom.inl G₁ G₂)
      (fun _ _ ↦ by rw [htriv₁, htriv]) = 1 := by ext ⟨_, _⟩; simp

@[simp] theorem bilinearFactorSet_comap_inr [MulDistribMulAction G₂ M]
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m)
    (b : G₁ →* G₂ →* M) : (bilinearFactorSet htriv b).comap (MonoidHom.inr G₁ G₂)
      (fun _ _ ↦ by rw [htriv₂, htriv]) = 1 := by ext ⟨_, _⟩; simp

/-- Pushing forward `bilinearFactorSet htriv b` along an equivariant map `φ : M →*[...] M'`. -/
theorem bilinearFactorSet_map {M' : Type*} [CommGroup M'] [MulDistribMulAction (G₁ × G₂) M']
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (htriv' : ∀ (g : G₁ × G₂) (m' : M'), g • m' = m') (b : G₁ →* G₂ →* M)
    (φ : M →*[G₁ × G₂] M') : (bilinearFactorSet htriv b).map φ = bilinearFactorSet htriv'
      { toFun := fun g₁ ↦ φ.toMonoidHom.comp (b g₁)
        map_one' := by ext _; simp, map_mul' := fun _ _ ↦ by ext _; simp } := by
  ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp

/-- Commutator in `(bilinearFactorSet htriv b).Extension` of lifts of `(1, g₂)` and `(g₁, 1)`. -/
theorem commutatorElement_bilinearFactorSet_canonicalSection
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (b : G₁ →* G₂ →* M) (g₁ : G₁) (g₂ : G₂) :
    ⁅(bilinearFactorSet htriv b).canonicalSection (1, g₂),
      (bilinearFactorSet htriv b).canonicalSection (g₁, 1)⁆ =
      inl (bilinearFactorSet htriv b) (b g₁ g₂) := by
  have hcomm : (bilinearFactorSet htriv b).canonicalSection (1, g₂) *
        (bilinearFactorSet htriv b).canonicalSection (g₁, 1) =
      inl (bilinearFactorSet htriv b) (b g₁ g₂) *
        ((bilinearFactorSet htriv b).canonicalSection (g₁, 1) *
          (bilinearFactorSet htriv b).canonicalSection (1, g₂)) := by
    rw [canonicalSection_mul, canonicalSection_mul]
    simp [show ((1, g₂) : G₁ × G₂) * (g₁, 1) = (g₁, g₂) by ext <;> simp,
      show ((g₁, 1) : G₁ × G₂) * (1, g₂) = (g₁, g₂) by ext <;> simp]
  rw [commutatorElement_def, hcomm]; group

end BilinearFactorSet

section BilinearPairing
variable {G₁ G₂ M : Type*} [Group G₁] [Group G₂] [CommGroup M] [MulDistribMulAction (G₁ × G₂) M]

private lemma inl_bilinearPairing_aux (α : FactorSet (G₁ × G₂) M) (g₁ : G₁) (g₂ : G₂) :
    inl α (α ((1, g₂), (g₁, 1)) / α ((g₁, 1), (1, g₂))) =
      ⁅α.canonicalSection (1, g₂), α.canonicalSection (g₁, 1)⁆ := by
  have hcomm : α.canonicalSection (1, g₂) * α.canonicalSection (g₁, 1) =
      inl α (α ((1, g₂), (g₁, 1)) / α ((g₁, 1), (1, g₂))) *
        (α.canonicalSection (g₁, 1) * α.canonicalSection (1, g₂)) := by
    rw [canonicalSection_mul, canonicalSection_mul,
      show ((1, g₂) : G₁ × G₂) * (g₁, 1) = (g₁, g₂) by ext <;> simp,
      show ((g₁, 1) : G₁ × G₂) * (1, g₂) = (g₁, g₂) by ext <;> simp,
      ← mul_assoc, ← map_mul (inl α), div_mul_cancel]
  rw [commutatorElement_def, hcomm]; group

private lemma bilinearPairing_mul_right (α : FactorSet (G₁ × G₂) M)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (g₁ : G₁) (g₂ g₂' : G₂) :
    α ((1, g₂ * g₂'), (g₁, 1)) / α ((g₁, 1), (1, g₂ * g₂')) =
      (α ((1, g₂), (g₁, 1)) / α ((g₁, 1), (1, g₂))) *
        (α ((1, g₂'), (g₁, 1)) / α ((g₁, 1), (1, g₂'))) := by
  apply inl_injective α
  rw [map_mul, inl_bilinearPairing_aux, inl_bilinearPairing_aux, inl_bilinearPairing_aux]
  have hcent := α.range_inl_le_center_iff.mpr htriv
  have hz : inl α (α ((1, g₂), (1, g₂'))) ∈ Subgroup.center α.Extension := hcent ⟨_, rfl⟩
  have hmul : α.canonicalSection (1, g₂) * α.canonicalSection (1, g₂') =
      α.canonicalSection (1, g₂ * g₂') * inl α (α ((1, g₂), (1, g₂'))) := by
    have h := α.canonicalSection_mul (1, g₂) (1, g₂')
    rwa [show ((1, g₂) : G₁ × G₂) * (1, g₂') = (1, g₂ * g₂') by ext <;> simp,
      ← Subgroup.mem_center_iff.mp hz _] at h
  have hc1 : ⁅α.canonicalSection (1, g₂'), α.canonicalSection (g₁, 1)⁆ ∈
      Subgroup.center α.Extension := by rw [← inl_bilinearPairing_aux]; exact hcent ⟨_, rfl⟩
  have hcp := TauCeti.commutatorElement_mul_mul_of_mem_center
    (a := α.canonicalSection (1, g₂ * g₂')) (c := α.canonicalSection (g₁, 1)) hz
    (Subgroup.one_mem _)
  rw [mul_one, ← hmul] at hcp; rw [← hcp, commutatorElement_mul_left_eq_conj_mul,
    Subgroup.mem_center_iff.mp hc1 (α.canonicalSection (1, g₂)), mul_inv_cancel_right]
  exact (Subgroup.mem_center_iff.mp hc1 _).symm

private lemma bilinearPairing_mul_left (α : FactorSet (G₁ × G₂) M)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (g₁ g₁' : G₁) (g₂ : G₂) :
    α ((1, g₂), (g₁ * g₁', 1)) / α ((g₁ * g₁', 1), (1, g₂)) =
      (α ((1, g₂), (g₁, 1)) / α ((g₁, 1), (1, g₂))) *
        (α ((1, g₂), (g₁', 1)) / α ((g₁', 1), (1, g₂))) := by
  apply inl_injective α
  rw [map_mul, inl_bilinearPairing_aux, inl_bilinearPairing_aux, inl_bilinearPairing_aux]
  have hcent := α.range_inl_le_center_iff.mpr htriv
  have hz : inl α (α ((g₁, 1), (g₁', 1))) ∈ Subgroup.center α.Extension := hcent ⟨_, rfl⟩
  have hmul : α.canonicalSection (g₁, 1) * α.canonicalSection (g₁', 1) =
      α.canonicalSection (g₁ * g₁', 1) * inl α (α ((g₁, 1), (g₁', 1))) := by
    have h := α.canonicalSection_mul (g₁, 1) (g₁', 1)
    rwa [show ((g₁, 1) : G₁ × G₂) * (g₁', 1) = (g₁ * g₁', 1) by ext <;> simp,
      ← Subgroup.mem_center_iff.mp hz _] at h
  have hc1 : ⁅α.canonicalSection (1, g₂), α.canonicalSection (g₁', 1)⁆ ∈
      Subgroup.center α.Extension := by rw [← inl_bilinearPairing_aux]; exact hcent ⟨_, rfl⟩
  have hcp := TauCeti.commutatorElement_mul_mul_of_mem_center (a := α.canonicalSection (1, g₂))
    (c := α.canonicalSection (g₁ * g₁', 1)) (Subgroup.one_mem _) hz
  rw [mul_one, ← hmul] at hcp; rw [← hcp, commutatorElement_mul_right_eq_mul_conj,
    mul_assoc ⁅α.canonicalSection (1, g₂), α.canonicalSection (g₁, 1)⁆,
    Subgroup.mem_center_iff.mp hc1 (α.canonicalSection (g₁, 1)), ← mul_assoc,
    mul_assoc _ (α.canonicalSection (g₁, 1)), mul_inv_cancel, mul_one]

/-- The **commutator bilinear pairing** `G₁ →* G₂ →* M` extracted from `α : FactorSet (G₁ × G₂) M`
under a trivial action: `(g₁, g₂) ↦ α ((1, g₂), (g₁, 1)) / α ((g₁, 1), (1, g₂))`. -/
def bilinearPairing (α : FactorSet (G₁ × G₂) M)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) : G₁ →* G₂ →* M where
  toFun g₁ :=
    { toFun := fun g₂ ↦ α ((1, g₂), (g₁, 1)) / α ((g₁, 1), (1, g₂))
      map_one' := by
        change α (1, (g₁, 1)) / α ((g₁, 1), 1) = 1; rw [α.map_one_fst, α.map_one_snd, div_one]
      map_mul' := fun g₂ g₂' ↦ bilinearPairing_mul_right α htriv g₁ g₂ g₂' }
  map_one' := by
    ext _; change α ((1, _), 1) / α (1, (1, _)) = 1; rw [α.map_one_snd, α.map_one_fst, div_one]
  map_mul' g₁ g₁' := by ext g₂; exact bilinearPairing_mul_left α htriv g₁ g₁' g₂

theorem bilinearPairing_def (α : FactorSet (G₁ × G₂) M)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (g₁ : G₁) (g₂ : G₂) :
    α.bilinearPairing htriv g₁ g₂ = α ((1, g₂), (g₁, 1)) / α ((g₁, 1), (1, g₂)) := by rfl

@[simp, grind =] theorem bilinearPairing_apply (α : FactorSet (G₁ × G₂) M)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (g₁ : G₁) (g₂ : G₂) :
    α.bilinearPairing htriv g₁ g₂ = α ((1, g₂), (g₁, 1)) / α ((g₁, 1), (1, g₂)) := by rfl

@[simp] theorem bilinearPairing_one (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) :
    (1 : FactorSet (G₁ × G₂) M).bilinearPairing htriv = 1 := by ext _ _; simp

@[simp] theorem bilinearPairing_mul (α β : FactorSet (G₁ × G₂) M)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) : (α * β).bilinearPairing htriv =
      α.bilinearPairing htriv * β.bilinearPairing htriv := by ext _ _; simp [div_mul_div_comm]

@[simp] theorem bilinearPairing_inv (α : FactorSet (G₁ × G₂) M)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) : α⁻¹.bilinearPairing htriv =
      (α.bilinearPairing htriv)⁻¹ := by ext _ _; simp [div_eq_mul_inv, mul_comm]

@[simp] theorem bilinearPairing_bilinearFactorSet (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (b : G₁ →* G₂ →* M) : (bilinearFactorSet htriv b).bilinearPairing htriv = b := by ext _ _; simp

@[simp] theorem bilinearPairing_comap_fst [MulDistribMulAction G₁ M]
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m)
    (α₁ : FactorSet G₁ M) :
    (α₁.comap (MonoidHom.fst G₁ G₂) (fun _ _ ↦ by rw [htriv, htriv₁])).bilinearPairing htriv = 1 :=
  by ext _ _; simp

@[simp] theorem bilinearPairing_comap_snd [MulDistribMulAction G₂ M]
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m)
    (α₂ : FactorSet G₂ M) :
    (α₂.comap (MonoidHom.snd G₁ G₂) (fun _ _ ↦ by rw [htriv, htriv₂])).bilinearPairing htriv = 1 :=
  by ext _ _; simp

theorem bilinearPairing_comap {G₁' G₂' : Type*} [Group G₁'] [Group G₂']
    [MulDistribMulAction (G₁' × G₂') M] (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (htriv' : ∀ (g' : G₁' × G₂') (m : M), g' • m = m) (α : FactorSet (G₁ × G₂) M)
    (f₁ : G₁' →* G₁) (f₂ : G₂' →* G₂) :
    (α.comap (f₁.prodMap f₂) (fun _ _ ↦ by rw [htriv', htriv])).bilinearPairing htriv' =
      (α.bilinearPairing htriv).compBilinear f₁ f₂ := by ext _ _; simp

/-- Cohomologous factor sets on `G₁ × G₂` induce the same commutator bilinear pairing. -/
theorem bilinearPairing_eq_of_isMulCoboundary₂ {α β : FactorSet (G₁ × G₂) M}
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (h : groupCohomology.IsMulCoboundary₂ fun p : (G₁ × G₂) × (G₁ × G₂) ↦ α p / β p) :
    α.bilinearPairing htriv = β.bilinearPairing htriv := by
  obtain ⟨c, hc⟩ := h; ext g₁ g₂
  have h1 := hc (1, g₂) (g₁, 1); have h2 := hc (g₁, 1) (1, g₂)
  rw [htriv, show ((1, g₂) : G₁ × G₂) * (g₁, 1) = (g₁, g₂) by ext <;> simp] at h1
  rw [htriv, show ((g₁, 1) : G₁ × G₂) * (1, g₂) = (g₁, g₂) by ext <;> simp] at h2
  have hc1 := congrArg Additive.ofMul h1; have hc2 := congrArg Additive.ofMul h2
  simp only [ofMul_mul, ofMul_div, bilinearPairing_apply] at hc1 hc2 ⊢
  apply Additive.ofMul.injective; simp only [ofMul_div]
  linear_combination (norm := abel) -hc1 + hc2

/-- **Explicit coboundary decomposition of a factor set on `G₁ × G₂`**: every `α` is
cohomologous to `(fst^* α₁) * (snd^* α₂) * bilinearFactorSet (α.bilinearPairing)`. -/
theorem isMulCoboundary₂_div_prod_decomp [MulDistribMulAction G₁ M] [MulDistribMulAction G₂ M]
    (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m) (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (α : FactorSet (G₁ × G₂) M) :
    let α₁ := α.comap (MonoidHom.inl G₁ G₂) (fun _ _ ↦ by rw [htriv₁, htriv])
    let α₂ := α.comap (MonoidHom.inr G₁ G₂) (fun _ _ ↦ by rw [htriv₂, htriv])
    let β := α₁.comap (MonoidHom.fst G₁ G₂) (fun _ _ ↦ by rw [htriv, htriv₁]) *
      α₂.comap (MonoidHom.snd G₁ G₂) (fun _ _ ↦ by rw [htriv, htriv₂]) *
      bilinearFactorSet htriv (α.bilinearPairing htriv)
    groupCohomology.IsMulCoboundary₂ (fun p ↦ α p / β p) := by
  intro α₁ α₂ β; let c : G₁ × G₂ → M := fun g ↦ α ((g.1, 1), (1, g.2))
  refine ⟨fun g ↦ (c g)⁻¹, fun g h ↦ ?_⟩
  let σ' : G₁ × G₂ → α.Extension :=
    fun x ↦ α.canonicalSection (x.1, 1) * α.canonicalSection (1, x.2)
  have hσ'_eq (x : G₁ × G₂) : σ' x = inl α (c x) * α.canonicalSection x := by
    dsimp [σ', c]; rw [canonicalSection_mul,
      show (x.1, (1 : G₂)) * ((1 : G₁), x.2) = x by ext <;> simp]
  have hcomm_inl (m : M) (y : α.Extension) : y * inl α m = inl α m * y := by rw [mul_inl, htriv]
  have hswap : α.canonicalSection (1, g.2) * α.canonicalSection (h.1, 1) =
      inl α (α.bilinearPairing htriv h.1 g.2) *
        (α.canonicalSection (h.1, 1) * α.canonicalSection (1, g.2)) := by
    have hc := congrArg (· * (α.canonicalSection (h.1, 1) * α.canonicalSection (1, g.2)))
      (inl_bilinearPairing_aux α h.1 g.2)
    rw [commutatorElement_def] at hc; simpa [mul_assoc] using hc.symm
  have hβ_eq : inl α (α.bilinearPairing htriv h.1 g.2) * inl α (α₁ (g.1, h.1)) *
      inl α (α₂ (g.2, h.2)) = inl α (β (g, h)) := by
    simp only [β, mul_apply, comap_apply, MonoidHom.coe_fst, MonoidHom.coe_snd]
    rw [bilinearFactorSet_def, ← map_mul, ← map_mul]; congr 1
    apply Additive.ofMul.injective; simp only [ofMul_mul]; abel
  have hσ'_mul : σ' g * σ' h = inl α (β (g, h)) * σ' (g * h) := calc
    σ' g * σ' h = α.canonicalSection (g.1, 1) * (α.canonicalSection (1, g.2) *
        α.canonicalSection (h.1, 1)) * α.canonicalSection (1, h.2) := by simp only [σ', mul_assoc]
    _ = inl α (α.bilinearPairing htriv h.1 g.2) * ((α.canonicalSection (g.1, 1) *
        α.canonicalSection (h.1, 1)) * (α.canonicalSection (1, g.2) *
        α.canonicalSection (1, h.2))) := by rw [hswap, ← mul_assoc, hcomm_inl]; ac_rfl
    _ = (inl α (α.bilinearPairing htriv h.1 g.2) * inl α (α₁ (g.1, h.1)) * inl α (α₂ (g.2, h.2))) *
          (α.canonicalSection ((g * h).1, 1) * α.canonicalSection (1, (g * h).2)) := by
        rw [canonicalSection_mul, canonicalSection_mul,
          show (g.1, (1 : G₂)) * (h.1, 1) = ((g * h).1, 1) by ext <;> simp,
          show ((1 : G₁), g.2) * (1, h.2) = (1, (g * h).2) by ext <;> simp]
        simp only [α₁, α₂, comap_apply, MonoidHom.inl_apply, MonoidHom.inr_apply]
        rw [mul_assoc (inl α (α ((g.1, 1), (h.1, 1)))),
          ← mul_assoc (α.canonicalSection ((g * h).1, 1)),
          hcomm_inl (α ((1, g.2), (1, h.2)))]; simp only [mul_assoc]
    _ = inl α (β (g, h)) * σ' (g * h) := by rw [hβ_eq]
  have hEq : inl α (c g * c h * α (g, h)) * α.canonicalSection (g * h) =
      inl α (β (g, h) * c (g * h)) * α.canonicalSection (g * h) := calc
    inl α (c g * c h * α (g, h)) * α.canonicalSection (g * h)
        = (inl α (c g) * α.canonicalSection g) * (inl α (c h) * α.canonicalSection h) := by
          rw [map_mul, map_mul, mul_assoc (inl α (c g)), mul_assoc (inl α (c g)),
            mul_assoc (inl α (c h)), ← canonicalSection_mul, ← mul_assoc (inl α (c h)),
            ← hcomm_inl (c h) (α.canonicalSection g)]; simp only [mul_assoc]
    _ = inl α (β (g, h) * c (g * h)) * α.canonicalSection (g * h) := by
        rw [← hσ'_eq, ← hσ'_eq, hσ'_mul, hσ'_eq, ← mul_assoc, ← map_mul (inl α)]
  have ha := congrArg Additive.ofMul (inl_injective α (mul_right_cancel hEq))
  rw [htriv]; apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_inv] at ha ⊢; linear_combination (norm := abel) -ha

end BilinearPairing
end TauCeti.FactorSet

/-! ## 3. Direct-Product Schur Multiplier Decomposition -/

namespace groupCohomology

section DirectProductBilinear
variable {G₁ G₂ M : Type} [Group G₁] [Group G₂] [CommGroup M] [MulDistribMulAction (G₁ × G₂) M]

private noncomputable def h2MapOfTriv {H G N : Type} [Group H] [Group G] [CommGroup N]
    [MulDistribMulAction H N] [MulDistribMulAction G N] (f : H →* G)
    (htrivH : ∀ (h : H) (n : N), h • n = n) (htrivG : ∀ (g : G) (n : N), g • n = n) :
    H2 (Rep.ofMulDistribMulAction G N) →ₗ[ℤ] H2 (Rep.ofMulDistribMulAction H N) :=
  (groupCohomology.map f
    (Rep.resOfMulDistribMulActionHom f (fun _ _ ↦ by rw [htrivH, htrivG])) 2).hom

/-- The **commutator bilinear pairing** `H²(G₁ × G₂, M) →+ Additive (G₁ →* G₂ →* M)`. -/
noncomputable def directProductBilinearPair (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) :
    H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M) →+ Additive (G₁ →* G₂ →* M) where
  toFun c := Quotient.liftOn ((FactorSet.cohomologyClassAddEquiv (G₁ × G₂) M).symm c)
    (fun α : FactorSet (G₁ × G₂) M ↦ Additive.ofMul (α.bilinearPairing htriv))
    fun _ _ h ↦ congrArg Additive.ofMul <| FactorSet.bilinearPairing_eq_of_isMulCoboundary₂ htriv
      ((FactorSet.cohomologyClass_eq_iff _ _).mp
        (FactorSet.isCohomologous_iff_cohomologyClass_eq.mp
          (FactorSet.isCohomologousSetoid_apply.mp h)))
  map_zero' := by
    rw [map_zero, ← FactorSet.mk_one_isCohomologousSetoid]
    change Additive.ofMul ((1 : FactorSet (G₁ × G₂) M).bilinearPairing htriv) = 0
    rw [FactorSet.bilinearPairing_one, ofMul_one]
  map_add' x y := by
    rw [map_add]
    generalize (FactorSet.cohomologyClassAddEquiv (G₁ × G₂) M).symm x = qx
    generalize (FactorSet.cohomologyClassAddEquiv (G₁ × G₂) M).symm y = qy
    refine Quotient.inductionOn₂ qx qy fun α β ↦ ?_; rw [← FactorSet.mk_mul_isCohomologousSetoid]
    change Additive.ofMul ((α * β).bilinearPairing htriv) =
      Additive.ofMul (α.bilinearPairing htriv) + Additive.ofMul (β.bilinearPairing htriv)
    rw [FactorSet.bilinearPairing_mul, ofMul_mul]

@[simp, grind =] theorem directProductBilinearPair_cohomologyClass
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (α : FactorSet (G₁ × G₂) M) :
    directProductBilinearPair htriv α.cohomologyClass =
      Additive.ofMul (α.bilinearPairing htriv) := by
  change Quotient.liftOn ((FactorSet.cohomologyClassAddEquiv (G₁ × G₂) M).symm
    α.cohomologyClass) _ _ = _; rw [FactorSet.cohomologyClassAddEquiv_symm_apply]; rfl

/-- Additive inclusion `Additive (G₁ →* G₂ →* M) →+ H²(G₁ × G₂, M)` via `bilinearFactorSet`. -/
noncomputable def bilinearH2Hom (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) :
    Additive (G₁ →* G₂ →* M) →+ H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M) where
  toFun b := (FactorSet.bilinearFactorSet htriv (Additive.toMul b)).cohomologyClass
  map_zero' := by rw [toMul_zero, FactorSet.bilinearFactorSet_one, FactorSet.cohomologyClass_one]
  map_add' _ _ := by rw [toMul_add, FactorSet.bilinearFactorSet_mul, FactorSet.cohomologyClass_mul]

@[simp, grind =] theorem bilinearH2Hom_apply (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (b : G₁ →* G₂ →* M) : bilinearH2Hom htriv (Additive.ofMul b) =
      (FactorSet.bilinearFactorSet htriv b).cohomologyClass := by rfl

/-- Tensor-product inclusion
`(Additive G₁ᵃᵇ ⊗[ℤ] Additive G₂ᵃᵇ →+ Additive M) →+ H²(G₁ × G₂, M)`. -/
noncomputable def bilinearH2TensorHom (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) :
    (Additive (Group.Abelianization G₁) ⊗[ℤ] Additive (Group.Abelianization G₂) →+ Additive M) →+
      H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M) :=
  (bilinearH2Hom htriv).comp (bilinearTensorAddEquiv G₁ G₂ M).symm.toAddMonoidHom

@[simp, grind =] theorem bilinearH2TensorHom_apply (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (f : Additive (Group.Abelianization G₁) ⊗[ℤ] Additive (Group.Abelianization G₂) →+ Additive M) :
    bilinearH2TensorHom htriv f = (FactorSet.bilinearFactorSet htriv
      (Additive.toMul ((bilinearTensorAddEquiv G₁ G₂ M).symm f))).cohomologyClass := by rfl

@[simp] theorem directProductBilinearPair_bilinearH2Hom
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (b : Additive (G₁ →* G₂ →* M)) :
    directProductBilinearPair htriv (bilinearH2Hom htriv b) = b := by
  change directProductBilinearPair htriv
    (FactorSet.bilinearFactorSet htriv (Additive.toMul b)).cohomologyClass = b
  rw [directProductBilinearPair_cohomologyClass, FactorSet.bilinearPairing_bilinearFactorSet,
    ofMul_toMul]

theorem bilinearH2Hom_injective (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) :
    Function.Injective (bilinearH2Hom htriv) :=
  Function.LeftInverse.injective (directProductBilinearPair_bilinearH2Hom htriv)

/-- The **bilinear cohomology subgroup** of `H²(G₁ × G₂, M)`. -/
noncomputable def bilinearH2 (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) :
    AddSubgroup (H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M)) := (bilinearH2Hom htriv).range

@[simp, grind =] theorem mem_bilinearH2_iff (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    {c : H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M)} : c ∈ bilinearH2 htriv ↔
      ∃ b : G₁ →* G₂ →* M, (FactorSet.bilinearFactorSet htriv b).cohomologyClass = c := by
  change c ∈ (bilinearH2Hom htriv).range ↔ _
  simp only [AddMonoidHom.mem_range, Additive.exists, bilinearH2Hom_apply]

theorem mem_bilinearH2_iff_exists_tensor (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    {c : H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M)} : c ∈ bilinearH2 htriv ↔
      ∃ f : Additive (Group.Abelianization G₁) ⊗[ℤ]
        Additive (Group.Abelianization G₂) →+ Additive M,
        bilinearH2TensorHom htriv f = c := by
  rw [mem_bilinearH2_iff]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨bilinearTensorAddEquiv G₁ G₂ M (Additive.ofMul b), by simp [hb]⟩,
    fun ⟨f, hf⟩ ↦ ⟨Additive.toMul ((bilinearTensorAddEquiv G₁ G₂ M).symm f), hf⟩⟩

/-- Additive isomorphism `bilinearH2 htriv ≃+ Additive (G₁ →* G₂ →* M)`. -/
noncomputable def bilinearH2EquivPairing (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) :
    bilinearH2 htriv ≃+ Additive (G₁ →* G₂ →* M) :=
  (AddEquiv.ofBijective ((bilinearH2Hom htriv).codRestrict (bilinearH2 htriv) (fun b ↦ ⟨b, rfl⟩))
    ⟨fun _ _ h ↦ bilinearH2Hom_injective htriv (congrArg Subtype.val h),
      fun ⟨_, b, hb⟩ ↦ ⟨b, Subtype.ext hb⟩⟩).symm

@[simp, grind =] theorem bilinearH2EquivPairing_apply
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (c : bilinearH2 htriv) :
    bilinearH2EquivPairing htriv c = directProductBilinearPair htriv c.val := by
  obtain ⟨_, b, rfl⟩ := c
  exact (AddEquiv.eq_symm_apply (bilinearH2EquivPairing htriv)).mp (Subtype.ext
    (congrArg (bilinearH2Hom htriv) (directProductBilinearPair_bilinearH2Hom htriv b)).symm)

@[simp, grind =] theorem bilinearH2EquivPairing_symm_apply
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (b : Additive (G₁ →* G₂ →* M)) :
    ((bilinearH2EquivPairing htriv).symm b : H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M)) =
      bilinearH2Hom htriv b := by rfl

/-- Additive isomorphism `bilinearH2 htriv ≃+ Hom(G₁ᵃᵇ ⊗ G₂ᵃᵇ, M)`. -/
noncomputable def bilinearH2EquivTensor (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) :
    bilinearH2 htriv ≃+
      (Additive (Group.Abelianization G₁) ⊗[ℤ] Additive (Group.Abelianization G₂) →+ Additive M) :=
  (bilinearH2EquivPairing htriv).trans (bilinearTensorAddEquiv G₁ G₂ M)

/-- Naturality of `directProductBilinearPair` under `f₁.prodMap f₂`. -/
theorem directProductBilinearPair_map_prodMap {G₁' G₂' : Type} [Group G₁'] [Group G₂']
    [MulDistribMulAction (G₁' × G₂') M] (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (htriv' : ∀ (g' : G₁' × G₂') (m : M), g' • m = m) (f₁ : G₁' →* G₁) (f₂ : G₂' →* G₂)
    (c : H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M)) :
    directProductBilinearPair htriv' ((groupCohomology.map (f₁.prodMap f₂)
      (Rep.resOfMulDistribMulActionHom (f₁.prodMap f₂) (fun _ _ ↦ by rw [htriv', htriv])) 2).hom
      c) = Additive.ofMul
        ((Additive.toMul (directProductBilinearPair htriv c)).compBilinear f₁ f₂) := by
  obtain ⟨α, rfl⟩ := FactorSet.exists_cohomologyClass_eq c
  rw [← FactorSet.cohomologyClass_comap α (f₁.prodMap f₂) _,
    directProductBilinearPair_cohomologyClass, directProductBilinearPair_cohomologyClass,
    FactorSet.bilinearPairing_comap htriv htriv' α f₁ f₂]; rfl

/-- Naturality of `bilinearH2Hom` under `f₁.prodMap f₂`. -/
theorem map_prodMap_bilinearH2Hom {G₁' G₂' : Type} [Group G₁'] [Group G₂']
    [MulDistribMulAction (G₁' × G₂') M] (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (htriv' : ∀ (g' : G₁' × G₂') (m : M), g' • m = m) (f₁ : G₁' →* G₁) (f₂ : G₂' →* G₂)
    (b : G₁ →* G₂ →* M) : (groupCohomology.map (f₁.prodMap f₂)
      (Rep.resOfMulDistribMulActionHom (f₁.prodMap f₂) (fun _ _ ↦ by rw [htriv', htriv])) 2).hom
      (bilinearH2Hom htriv (Additive.ofMul b)) =
      bilinearH2Hom htriv' (Additive.ofMul (b.compBilinear f₁ f₂)) := by
  rw [bilinearH2Hom_apply, bilinearH2Hom_apply, ← FactorSet.cohomologyClass_comap,
    FactorSet.bilinearFactorSet_comap htriv htriv' b f₁ f₂]

end DirectProductBilinear

section DirectProductDecomp
variable {G₁ G₂ M : Type} [Group G₁] [Group G₂] [CommGroup M]
  [MulDistribMulAction G₁ M] [MulDistribMulAction G₂ M] [MulDistribMulAction (G₁ × G₂) M]

/-- Restriction `H²(G₁ × G₂, M) →ₗ[ℤ] H²(G₁, M)` along `MonoidHom.inl G₁ G₂`. -/
noncomputable def directProductResLeft (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) :
    H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M) →ₗ[ℤ] H2 (Rep.ofMulDistribMulAction G₁ M) :=
  h2MapOfTriv (MonoidHom.inl G₁ G₂) htriv₁ htriv

/-- Restriction `H²(G₁ × G₂, M) →ₗ[ℤ] H²(G₂, M)` along `MonoidHom.inr G₁ G₂`. -/
noncomputable def directProductResRight (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) :
    H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M) →ₗ[ℤ] H2 (Rep.ofMulDistribMulAction G₂ M) :=
  h2MapOfTriv (MonoidHom.inr G₁ G₂) htriv₂ htriv

/-- Inflation `H²(G₁, M) →ₗ[ℤ] H²(G₁ × G₂, M)` along `MonoidHom.fst G₁ G₂`. -/
noncomputable def directProductInfLeft (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) :
    H2 (Rep.ofMulDistribMulAction G₁ M) →ₗ[ℤ] H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M) :=
  h2MapOfTriv (MonoidHom.fst G₁ G₂) htriv htriv₁

/-- Inflation `H²(G₂, M) →ₗ[ℤ] H²(G₁ × G₂, M)` along `MonoidHom.snd G₁ G₂`. -/
noncomputable def directProductInfRight (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) :
    H2 (Rep.ofMulDistribMulAction G₂ M) →ₗ[ℤ] H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M) :=
  h2MapOfTriv (MonoidHom.snd G₁ G₂) htriv htriv₂

omit [MulDistribMulAction G₂ M] in
@[simp, grind =] theorem directProductResLeft_cohomologyClass
    (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m) (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (α : FactorSet (G₁ × G₂) M) : directProductResLeft htriv₁ htriv α.cohomologyClass =
      (α.comap (MonoidHom.inl G₁ G₂) (fun _ _ ↦ by rw [htriv₁, htriv])).cohomologyClass :=
  (FactorSet.cohomologyClass_comap α (MonoidHom.inl G₁ G₂) _).symm

omit [MulDistribMulAction G₁ M] in
@[simp, grind =] theorem directProductResRight_cohomologyClass
    (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m) (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (α : FactorSet (G₁ × G₂) M) : directProductResRight htriv₂ htriv α.cohomologyClass =
      (α.comap (MonoidHom.inr G₁ G₂) (fun _ _ ↦ by rw [htriv₂, htriv])).cohomologyClass :=
  (FactorSet.cohomologyClass_comap α (MonoidHom.inr G₁ G₂) _).symm

omit [MulDistribMulAction G₂ M] in
@[simp, grind =] theorem directProductInfLeft_cohomologyClass
    (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m) (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (α₁ : FactorSet G₁ M) : directProductInfLeft htriv₁ htriv α₁.cohomologyClass =
      (α₁.comap (MonoidHom.fst G₁ G₂) (fun _ _ ↦ by rw [htriv, htriv₁])).cohomologyClass :=
  (FactorSet.cohomologyClass_comap α₁ (MonoidHom.fst G₁ G₂) _).symm

omit [MulDistribMulAction G₁ M] in
@[simp, grind =] theorem directProductInfRight_cohomologyClass
    (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m) (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (α₂ : FactorSet G₂ M) : directProductInfRight htriv₂ htriv α₂.cohomologyClass =
      (α₂.comap (MonoidHom.snd G₁ G₂) (fun _ _ ↦ by rw [htriv, htriv₂])).cohomologyClass :=
  (FactorSet.cohomologyClass_comap α₂ (MonoidHom.snd G₁ G₂) _).symm

omit [MulDistribMulAction G₂ M] in
@[simp] theorem directProductResLeft_comp_infLeft (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (c₁ : H2 (Rep.ofMulDistribMulAction G₁ M)) :
    directProductResLeft htriv₁ htriv (directProductInfLeft htriv₁ htriv c₁) = c₁ := by
  obtain ⟨α₁, rfl⟩ := FactorSet.exists_cohomologyClass_eq c₁
  rw [directProductInfLeft_cohomologyClass, directProductResLeft_cohomologyClass]
  congr 1; ext ⟨_, _⟩; simp

@[simp] theorem directProductResRight_comp_infLeft (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m)
    (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m) (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (c₁ : H2 (Rep.ofMulDistribMulAction G₁ M)) :
    directProductResRight htriv₂ htriv (directProductInfLeft htriv₁ htriv c₁) = 0 := by
  obtain ⟨α₁, rfl⟩ := FactorSet.exists_cohomologyClass_eq c₁
  rw [directProductInfLeft_cohomologyClass, directProductResRight_cohomologyClass,
    ← FactorSet.cohomologyClass_one]; congr 1; ext ⟨_, _⟩; simp

omit [MulDistribMulAction G₁ M] in
@[simp] theorem directProductResRight_comp_infRight (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (c₂ : H2 (Rep.ofMulDistribMulAction G₂ M)) :
    directProductResRight htriv₂ htriv (directProductInfRight htriv₂ htriv c₂) = c₂ := by
  obtain ⟨α₂, rfl⟩ := FactorSet.exists_cohomologyClass_eq c₂
  rw [directProductInfRight_cohomologyClass, directProductResRight_cohomologyClass]
  congr 1; ext ⟨_, _⟩; simp

@[simp] theorem directProductResLeft_comp_infRight (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m)
    (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m) (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (c₂ : H2 (Rep.ofMulDistribMulAction G₂ M)) :
    directProductResLeft htriv₁ htriv (directProductInfRight htriv₂ htriv c₂) = 0 := by
  obtain ⟨α₂, rfl⟩ := FactorSet.exists_cohomologyClass_eq c₂
  rw [directProductInfRight_cohomologyClass, directProductResLeft_cohomologyClass,
    ← FactorSet.cohomologyClass_one]; congr 1; ext ⟨_, _⟩; simp

omit [MulDistribMulAction G₂ M] in
@[simp] theorem directProductBilinearPair_infLeft (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (c₁ : H2 (Rep.ofMulDistribMulAction G₁ M)) :
    directProductBilinearPair htriv (directProductInfLeft htriv₁ htriv c₁) = 0 := by
  obtain ⟨α₁, rfl⟩ := FactorSet.exists_cohomologyClass_eq c₁
  rw [directProductInfLeft_cohomologyClass, directProductBilinearPair_cohomologyClass,
    FactorSet.bilinearPairing_comap_fst htriv htriv₁, ofMul_one]

omit [MulDistribMulAction G₁ M] in
@[simp] theorem directProductBilinearPair_infRight (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (c₂ : H2 (Rep.ofMulDistribMulAction G₂ M)) :
    directProductBilinearPair htriv (directProductInfRight htriv₂ htriv c₂) = 0 := by
  obtain ⟨α₂, rfl⟩ := FactorSet.exists_cohomologyClass_eq c₂
  rw [directProductInfRight_cohomologyClass, directProductBilinearPair_cohomologyClass,
    FactorSet.bilinearPairing_comap_snd htriv htriv₂, ofMul_one]

omit [MulDistribMulAction G₂ M] in
@[simp] theorem directProductResLeft_bilinearH2Hom (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (b : Additive (G₁ →* G₂ →* M)) :
    directProductResLeft htriv₁ htriv (bilinearH2Hom htriv b) = 0 := by
  change directProductResLeft htriv₁ htriv
    (FactorSet.bilinearFactorSet htriv (Additive.toMul b)).cohomologyClass = 0
  rw [directProductResLeft_cohomologyClass, FactorSet.bilinearFactorSet_comap_inl htriv htriv₁,
    FactorSet.cohomologyClass_one]

omit [MulDistribMulAction G₁ M] in
@[simp] theorem directProductResRight_bilinearH2Hom (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (b : Additive (G₁ →* G₂ →* M)) :
    directProductResRight htriv₂ htriv (bilinearH2Hom htriv b) = 0 := by
  change directProductResRight htriv₂ htriv
    (FactorSet.bilinearFactorSet htriv (Additive.toMul b)).cohomologyClass = 0
  rw [directProductResRight_cohomologyClass, FactorSet.bilinearFactorSet_comap_inr htriv htriv₂,
    FactorSet.cohomologyClass_one]

/-- **Main Schur–Künneth Decomposition of $H^2(G_1 \times G_2, M)$**:
$$H^2(G_1 \times G_2, M) \simeq_+ H^2(G_1, M) \times H^2(G_2, M) \times
\mathrm{Additive}(G_1 \to^* G_2 \to^* M).$$ -/
noncomputable def h2ProdAddEquiv (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m)
    (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m) (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) :
    H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M) ≃+
      H2 (Rep.ofMulDistribMulAction G₁ M) × H2 (Rep.ofMulDistribMulAction G₂ M) ×
        Additive (G₁ →* G₂ →* M) where
  toFun c := (directProductResLeft htriv₁ htriv c, directProductResRight htriv₂ htriv c,
    directProductBilinearPair htriv c)
  invFun p := directProductInfLeft htriv₁ htriv p.1 + directProductInfRight htriv₂ htriv p.2.1 +
    bilinearH2Hom htriv p.2.2
  left_inv c := by
    obtain ⟨α, rfl⟩ := FactorSet.exists_cohomologyClass_eq c; dsimp only
    rw [directProductResLeft_cohomologyClass, directProductResRight_cohomologyClass,
      directProductBilinearPair_cohomologyClass, directProductInfLeft_cohomologyClass,
      directProductInfRight_cohomologyClass, bilinearH2Hom_apply,
      ← FactorSet.cohomologyClass_mul, ← FactorSet.cohomologyClass_mul]
    exact ((FactorSet.cohomologyClass_eq_iff _ _).mpr
      (FactorSet.isMulCoboundary₂_div_prod_decomp htriv₁ htriv₂ htriv α)).symm
  right_inv p := by rcases p with ⟨_, _, _⟩; ext <;> simp
  map_add' _ _ := by ext <;> simp

@[simp, grind =] theorem h2ProdAddEquiv_apply (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m)
    (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m) (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (c : H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M)) :
    h2ProdAddEquiv htriv₁ htriv₂ htriv c = (directProductResLeft htriv₁ htriv c,
      directProductResRight htriv₂ htriv c, directProductBilinearPair htriv c) := by rfl

@[simp, grind =] theorem h2ProdAddEquiv_symm_apply (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m)
    (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m) (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (p : H2 (Rep.ofMulDistribMulAction G₁ M) × H2 (Rep.ofMulDistribMulAction G₂ M) ×
      Additive (G₁ →* G₂ →* M)) : (h2ProdAddEquiv htriv₁ htriv₂ htriv).symm p =
      directProductInfLeft htriv₁ htriv p.1 + directProductInfRight htriv₂ htriv p.2.1 +
        bilinearH2Hom htriv p.2.2 := by rfl

/-- Explicit cocycle formula for `(h2ProdAddEquiv ...).symm` on factor sets. -/
theorem h2ProdAddEquiv_symm_cohomologyClass (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m)
    (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m) (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (α₁ : FactorSet G₁ M) (α₂ : FactorSet G₂ M) (b : G₁ →* G₂ →* M) :
    (h2ProdAddEquiv htriv₁ htriv₂ htriv).symm
        (α₁.cohomologyClass, α₂.cohomologyClass, Additive.ofMul b) =
      (α₁.comap (MonoidHom.fst G₁ G₂) (fun _ _ ↦ by rw [htriv, htriv₁]) *
        α₂.comap (MonoidHom.snd G₁ G₂) (fun _ _ ↦ by rw [htriv, htriv₂]) *
        FactorSet.bilinearFactorSet htriv b).cohomologyClass := by simp

/-- **Tensor-product Schur decomposition of $H^2(G_1 \times G_2, M)$**:
$$H^2(G_1 \times G_2, M) \simeq_+ H^2(G_1, M) \times H^2(G_2, M) \times
\mathrm{Hom}\bigl(G_1^{\mathrm{ab}} \otimes_{\mathbb{Z}} G_2^{\mathrm{ab}}, M\bigr).$$ -/
noncomputable def h2ProdTensorAddEquiv (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m)
    (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m) (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) :
    H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M) ≃+
      H2 (Rep.ofMulDistribMulAction G₁ M) × H2 (Rep.ofMulDistribMulAction G₂ M) ×
        (Additive (Group.Abelianization G₁) ⊗[ℤ]
          Additive (Group.Abelianization G₂) →+ Additive M) :=
  (h2ProdAddEquiv htriv₁ htriv₂ htriv).trans
    (AddEquiv.refl _ |>.prodCongr ((AddEquiv.refl _).prodCongr (bilinearTensorAddEquiv G₁ G₂ M)))

@[simp, grind =] theorem h2ProdTensorAddEquiv_apply (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m)
    (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m) (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (c : H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M)) :
    h2ProdTensorAddEquiv htriv₁ htriv₂ htriv c = (directProductResLeft htriv₁ htriv c,
      directProductResRight htriv₂ htriv c,
      bilinearTensorAddEquiv G₁ G₂ M (directProductBilinearPair htriv c)) := by rfl

@[simp, grind =] theorem h2ProdTensorAddEquiv_symm_apply
    (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m) (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (p : H2 (Rep.ofMulDistribMulAction G₁ M) × H2 (Rep.ofMulDistribMulAction G₂ M) ×
      (Additive (Group.Abelianization G₁) ⊗[ℤ] Additive (Group.Abelianization G₂) →+ Additive M)) :
    (h2ProdTensorAddEquiv htriv₁ htriv₂ htriv).symm p =
      directProductInfLeft htriv₁ htriv p.1 + directProductInfRight htriv₂ htriv p.2.1 +
        bilinearH2TensorHom htriv p.2.2 := by rfl

/-- Characterization of `bilinearH2 htriv` by vanishing of both factor restrictions. -/
theorem mem_bilinearH2_iff_res_eq_zero (htriv₁ : ∀ (g₁ : G₁) (m : M), g₁ • m = m)
    (htriv₂ : ∀ (g₂ : G₂) (m : M), g₂ • m = m) (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    {c : H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M)} :
    c ∈ bilinearH2 htriv ↔
      directProductResLeft htriv₁ htriv c = 0 ∧ directProductResRight htriv₂ htriv c = 0 := by
  constructor
  · intro hc; obtain ⟨b, rfl⟩ := (mem_bilinearH2_iff htriv).mp hc
    exact ⟨directProductResLeft_bilinearH2Hom htriv₁ htriv (Additive.ofMul b),
      directProductResRight_bilinearH2Hom htriv₂ htriv (Additive.ofMul b)⟩
  · rintro ⟨h1, h2⟩
    have hc := ((h2ProdAddEquiv htriv₁ htriv₂ htriv).symm_apply_apply c).symm
    rw [h2ProdAddEquiv_apply, h1, h2, h2ProdAddEquiv_symm_apply, map_zero, map_zero, zero_add,
      zero_add] at hc
    rw [hc]; exact ⟨directProductBilinearPair htriv c, rfl⟩

end DirectProductDecomp

section SchurMultiplierSpecialization
attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- **Schur multiplier decomposition of a direct product** over any commutative semiring `k`. -/
noncomputable def schurMultiplierProdAddEquiv (k G₁ G₂ : Type) [CommSemiring k]
    [Group G₁] [Group G₂] : TauCeti.schurMultiplier k (G₁ × G₂) ≃+
      TauCeti.schurMultiplier k G₁ × TauCeti.schurMultiplier k G₂ ×
        (Additive (Group.Abelianization G₁) ⊗[ℤ]
          Additive (Group.Abelianization G₂) →+ Additive kˣ) :=
  h2ProdTensorAddEquiv (M := kˣ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The bilinear subgroup of `TauCeti.schurMultiplier k (G₁ × G₂)`. -/
noncomputable def schurMultiplierBilinear (k G₁ G₂ : Type) [CommSemiring k]
    [Group G₁] [Group G₂] : AddSubgroup (TauCeti.schurMultiplier k (G₁ × G₂)) :=
  bilinearH2 (G₁ := G₁) (G₂ := G₂) (M := kˣ) (fun _ _ ↦ rfl)

@[simp, grind =] theorem mem_schurMultiplierBilinear_iff (k G₁ G₂ : Type) [CommSemiring k]
    [Group G₁] [Group G₂] {c : TauCeti.schurMultiplier k (G₁ × G₂)} :
    c ∈ schurMultiplierBilinear k G₁ G₂ ↔ ∃ b : G₁ →* G₂ →* kˣ,
      (FactorSet.bilinearFactorSet (fun _ _ ↦ rfl) b).cohomologyClass = c :=
  mem_bilinearH2_iff (fun _ _ ↦ rfl)

end SchurMultiplierSpecialization
end groupCohomology

/-! ## 4. Abelianization/Quotient Inflation and Stem-Central Transgression -/

namespace groupCohomology

section BilinearInflation
variable {G₁ G₂ Q₁ Q₂ M : Type} [Group G₁] [Group G₂] [Group Q₁] [Group Q₂] [CommGroup M]
  [MulDistribMulAction (G₁ × G₂) M] [MulDistribMulAction (Q₁ × Q₂) M]

/-- Pullback along `q₁.prodMap q₂` maps `bilinearH2 htrivQ` into `bilinearH2 htriv`. -/
noncomputable def bilinearH2Pullback (htrivQ : ∀ (q : Q₁ × Q₂) (m : M), q • m = m)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (q₁ : G₁ →* Q₁) (q₂ : G₂ →* Q₂) :
    bilinearH2 htrivQ →+ bilinearH2 htriv where
  toFun c := ⟨h2MapOfTriv (q₁.prodMap q₂) htriv htrivQ c.val, by
    obtain ⟨b, hb⟩ := (mem_bilinearH2_iff htrivQ).mp c.property
    rw [← hb, ← bilinearH2Hom_apply]
    exact ⟨Additive.ofMul (b.compBilinear q₁ q₂),
      (map_prodMap_bilinearH2Hom htrivQ htriv q₁ q₂ b).symm⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)

@[simp, grind =] theorem coe_bilinearH2Pullback_apply
    (htrivQ : ∀ (q : Q₁ × Q₂) (m : M), q • m = m) (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (q₁ : G₁ →* Q₁) (q₂ : G₂ →* Q₂) (c : bilinearH2 htrivQ) :
    (bilinearH2Pullback htrivQ htriv q₁ q₂ c : H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M)) =
      (groupCohomology.map (q₁.prodMap q₂)
        (Rep.resOfMulDistribMulActionHom (q₁.prodMap q₂) (fun _ _ ↦ by rw [htriv, htrivQ])) 2).hom
        c.val := by rfl

private lemma bilinearH2Pullback_bijective (htrivQ : ∀ (q : Q₁ × Q₂) (m : M), q • m = m)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (q₁ : G₁ →* Q₁) (hq₁ : Function.Surjective q₁) (hq₁ker : q₁.ker ≤ commutator G₁)
    (q₂ : G₂ →* Q₂) (hq₂ : Function.Surjective q₂) (hq₂ker : q₂.ker ≤ commutator G₂) :
    Function.Bijective (bilinearH2Pullback htrivQ htriv q₁ q₂) :=
  ⟨fun x y hxy ↦ by
    apply (bilinearH2EquivPairing htrivQ).injective; apply Additive.toMul.injective
    have hpair := congrArg (directProductBilinearPair htriv) (congrArg Subtype.val hxy)
    simp only [coe_bilinearH2Pullback_apply] at hpair
    rw [directProductBilinearPair_map_prodMap (htriv := htrivQ) (htriv' := htriv),
      directProductBilinearPair_map_prodMap (htriv := htrivQ) (htriv' := htriv),
      ← bilinearH2EquivPairing_apply htrivQ x, ← bilinearH2EquivPairing_apply htrivQ y] at hpair
    exact descendBilinearPairing_unique q₁ hq₁ q₂ hq₂ (Additive.ofMul.injective hpair),
  fun y ↦ by
    obtain ⟨b, hb⟩ := (mem_bilinearH2_iff htriv).mp y.property
    let e := bilinearQuotientEquivOfLeCommutator (M := M) q₁ hq₁ hq₁ker q₂ hq₂ hq₂ker
    refine ⟨⟨bilinearH2Hom htrivQ (Additive.ofMul (e b)),
      (mem_bilinearH2_iff htrivQ).mpr ⟨e b, rfl⟩⟩, Subtype.ext ?_⟩
    rw [coe_bilinearH2Pullback_apply, map_prodMap_bilinearH2Hom htrivQ htriv q₁ q₂ (e b),
      bilinearH2Hom_apply]
    change (FactorSet.bilinearFactorSet htriv (e.symm (e b))).cohomologyClass = y.val
    rw [e.symm_apply_apply, hb]⟩

/-- Inflation isomorphism `bilinearH2 htrivQ ≃+ bilinearH2 htriv` for surjections with kernels
inside the commutator subgroups. -/
noncomputable def bilinearH2QuotientEquiv (htrivQ : ∀ (q : Q₁ × Q₂) (m : M), q • m = m)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (q₁ : G₁ →* Q₁) (hq₁ : Function.Surjective q₁) (hq₁ker : q₁.ker ≤ commutator G₁)
    (q₂ : G₂ →* Q₂) (hq₂ : Function.Surjective q₂) (hq₂ker : q₂.ker ≤ commutator G₂) :
    bilinearH2 htrivQ ≃+ bilinearH2 htriv :=
  AddEquiv.ofBijective (bilinearH2Pullback htrivQ htriv q₁ q₂)
    (bilinearH2Pullback_bijective htrivQ htriv q₁ hq₁ hq₁ker q₂ hq₂ hq₂ker)

@[simp, grind =] theorem bilinearH2QuotientEquiv_apply
    (htrivQ : ∀ (q : Q₁ × Q₂) (m : M), q • m = m) (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (q₁ : G₁ →* Q₁) (hq₁ : Function.Surjective q₁) (hq₁ker : q₁.ker ≤ commutator G₁)
    (q₂ : G₂ →* Q₂) (hq₂ : Function.Surjective q₂) (hq₂ker : q₂.ker ≤ commutator G₂)
    (c : bilinearH2 htrivQ) : (bilinearH2QuotientEquiv htrivQ htriv q₁ hq₁ hq₁ker q₂ hq₂ hq₂ker c :
      H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M)) =
      (bilinearH2Pullback htrivQ htriv q₁ q₂ c : _) := by rfl

/-- **Inflation isomorphism on bilinear cocycles along abelianization**. -/
noncomputable def bilinearH2AbelianizationEquiv
    [MulDistribMulAction (Group.Abelianization G₁ × Group.Abelianization G₂) M]
    (htrivAb : ∀ (q : Group.Abelianization G₁ × Group.Abelianization G₂) (m : M), q • m = m)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) : bilinearH2 htrivAb ≃+ bilinearH2 htriv :=
  AddEquiv.ofBijective
    (bilinearH2Pullback htrivAb htriv Group.Abelianization.of Group.Abelianization.of)
    (bilinearH2Pullback_bijective htrivAb htriv
      Group.Abelianization.of (fun x ↦ Quot.inductionOn x fun g ↦ ⟨g, rfl⟩)
      (Group.Abelianization.ker_of G₁).le
      Group.Abelianization.of (fun x ↦ Quot.inductionOn x fun g ↦ ⟨g, rfl⟩)
      (Group.Abelianization.ker_of G₂).le)

@[simp, grind =] theorem bilinearH2AbelianizationEquiv_apply
    [MulDistribMulAction (Group.Abelianization G₁ × Group.Abelianization G₂) M]
    (htrivAb : ∀ (q : Group.Abelianization G₁ × Group.Abelianization G₂) (m : M), q • m = m)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m) (c : bilinearH2 htrivAb) :
    (bilinearH2AbelianizationEquiv htrivAb htriv c : H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M)) =
      (bilinearH2Pullback htrivAb htriv Group.Abelianization.of Group.Abelianization.of c : _) :=
  by rfl

/-- **Finite-order bilinear quotient inflation**. -/
theorem exists_bilinear_map_quotient (htrivQ : ∀ (q : Q₁ × Q₂) (m : M), q • m = m)
    (htriv : ∀ (g : G₁ × G₂) (m : M), g • m = m)
    (q₁ : G₁ →* Q₁) (hq₁ : Function.Surjective q₁) (q₂ : G₂ →* Q₂) (hq₂ : Function.Surjective q₂)
    {n : ℕ} {c : H2 (Rep.ofMulDistribMulAction (G₁ × G₂) M)}
    (hc : c ∈ bilinearH2 htriv) (hcn : n • c = 0)
    (hq₁n : q₁.ker ≤ Subgroup.normalClosure {x : G₁ | ∃ g : G₁, g ^ n = x})
    (hq₂n : q₂.ker ≤ Subgroup.normalClosure {x : G₂ | ∃ g : G₂, g ^ n = x}) :
    ∃ cQ : H2 (Rep.ofMulDistribMulAction (Q₁ × Q₂) M), cQ ∈ bilinearH2 htrivQ ∧
      (groupCohomology.map (q₁.prodMap q₂)
        (Rep.resOfMulDistribMulActionHom (q₁.prodMap q₂) (fun _ _ ↦ by rw [htriv, htrivQ])) 2).hom
        cQ = c := by
  obtain ⟨b, rfl⟩ := (mem_bilinearH2_iff htriv).mp hc
  have hbn : n • (Additive.ofMul b) = 0 := bilinearH2Hom_injective htriv <| by
    rw [map_nsmul, bilinearH2Hom_apply]; exact hcn.trans (map_zero _).symm
  have hbn' : b ^ n = 1 := Additive.ofMul.injective (by rwa [ofMul_pow, ofMul_one])
  have hpow (g₁ : G₁) (g₂ : G₂) : b g₁ g₂ ^ n = 1 := by
    simpa [MonoidHom.pow_apply] using DFunLike.congr_fun (DFunLike.congr_fun hbn' g₁) g₂
  have hker₁ : q₁.ker ≤ b.ker := hq₁n.trans (Subgroup.normalClosure_le_normal fun x ⟨g, hg⟩ ↦ by
    subst hg; rw [SetLike.mem_coe, MonoidHom.mem_ker]; ext g₂; simpa [map_pow] using hpow g g₂)
  have hker₂ (g₁ : G₁) : q₂.ker ≤ (b g₁).ker :=
    hq₂n.trans (Subgroup.normalClosure_le_normal fun x ⟨g, hg⟩ ↦ by
      subst hg; rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]; exact hpow g₁ g)
  let bQ := descendBilinearPairing q₁ hq₁ q₂ hq₂ b hker₁ hker₂
  refine ⟨bilinearH2Hom htrivQ (Additive.ofMul bQ), ⟨Additive.ofMul bQ, rfl⟩, ?_⟩
  rw [map_prodMap_bilinearH2Hom htrivQ htriv q₁ q₂ bQ,
    compBilinear_descendBilinearPairing q₁ hq₁ q₂ hq₂ b hker₁ hker₂, bilinearH2Hom_apply]

end BilinearInflation

/-! ## 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def dihedralSignHom (n : ℕ) : DihedralGroup n →* Multiplicative (ZMod 2) where
  toFun | .r _ => 1 | .sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' a b := by
    cases a <;> cases b <;> simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, mul_one, one_mul, ← ofAdd_add]
    exact congrArg Multiplicative.ofAdd (by decide : (0 : ZMod 2) = 1 + 1)

/-- Concrete non-abelian direct-product bilinear witness on `DihedralGroup 3 × DihedralGroup 3`
with coefficients in `Multiplicative (ZMod 2)`. -/
theorem dihedralThreeProd_bilinear_witness :
    let _ := TauCeti.trivialMulDistribMulAction (DihedralGroup 3) (Multiplicative (ZMod 2))
    let _ := TauCeti.trivialMulDistribMulAction (DihedralGroup 3 × DihedralGroup 3)
      (Multiplicative (ZMod 2))
    let _ := TauCeti.trivialMulDistribMulAction (Group.Abelianization (DihedralGroup 3) ×
      Group.Abelianization (DihedralGroup 3)) (Multiplicative (ZMod 2))
    ∃ c : H2 (Rep.ofMulDistribMulAction (DihedralGroup 3 × DihedralGroup 3)
        (Multiplicative (ZMod 2))),
      c ≠ 0 ∧ c ∈ bilinearH2 (fun _ _ ↦ rfl) ∧
        directProductResLeft (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) c = 0 ∧
        directProductResRight (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) c = 0 ∧
        ∃ cAb : bilinearH2 (G₁ := Group.Abelianization (DihedralGroup 3))
          (G₂ := Group.Abelianization (DihedralGroup 3)) (M := Multiplicative (ZMod 2))
          (fun _ _ ↦ rfl),
          (bilinearH2AbelianizationEquiv (G₁ := DihedralGroup 3) (G₂ := DihedralGroup 3)
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) cAb :
            H2 (Rep.ofMulDistribMulAction (DihedralGroup 3 × DihedralGroup 3)
              (Multiplicative (ZMod 2)))) = c := by
  intro _ _ _; let sgn := dihedralSignHom 3
  let b : DihedralGroup 3 →* DihedralGroup 3 →* Multiplicative (ZMod 2) :=
    { toFun := fun g₁ ↦
        { toFun := fun g₂ ↦
            Multiplicative.ofAdd (Multiplicative.toAdd (sgn g₁) * Multiplicative.toAdd (sgn g₂))
          map_one' := by simp, map_mul' := fun _ _ ↦ by simp [map_mul, mul_add, ← ofAdd_add] }
      map_one' := by ext _; simp
      map_mul' := fun _ _ ↦ by ext _; simp [map_mul, add_mul, ← ofAdd_add] }
  let c := bilinearH2Hom (fun _ _ ↦ rfl) (Additive.ofMul b)
  have hbne : b ≠ 1 := fun h1 ↦ by
    have hev := congrArg Multiplicative.toAdd
      (DFunLike.congr_fun (DFunLike.congr_fun h1 (.sr 0)) (.sr 0))
    have hs : Multiplicative.toAdd (sgn (.sr 0)) = 1 := rfl
    simp only [b, MonoidHom.coe_mk, OneHom.coe_mk, hs, mul_one, toAdd_ofAdd,
      MonoidHom.one_apply, toAdd_one] at hev; revert hev; decide
  have hcne : c ≠ 0 := fun hc0 ↦ hbne (Additive.ofMul.injective <| by
    rw [ofMul_one, ← directProductBilinearPair_bilinearH2Hom (fun _ _ ↦ rfl) (Additive.ofMul b)]
    change directProductBilinearPair (fun _ _ ↦ rfl) c = 0; rw [hc0, map_zero])
  obtain ⟨cAb, hcAb⟩ := (bilinearH2AbelianizationEquiv (G₁ := DihedralGroup 3)
    (G₂ := DihedralGroup 3) (M := Multiplicative (ZMod 2))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).surjective ⟨c, ⟨Additive.ofMul b, rfl⟩⟩
  exact ⟨c, hcne, ⟨Additive.ofMul b, rfl⟩, directProductResLeft_bilinearH2Hom _ _ _,
    directProductResRight_bilinearH2Hom _ _ _, cAb, congrArg Subtype.val hcAb⟩


end Witnesses
end groupCohomology
