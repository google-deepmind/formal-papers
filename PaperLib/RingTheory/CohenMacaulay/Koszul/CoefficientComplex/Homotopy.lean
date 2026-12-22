module

public import PaperLib.RingTheory.CohenMacaulay.Koszul.CoefficientComplex.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
# Structural isomorphisms and homotopy annihilation for coefficient Koszul complexes

This file establishes canonical structural isomorphisms and exterior-multiplication homotopy
annihilation for the coefficient Koszul complex `K(φ; N)`:
* unit coefficients `K(φ; R) ≅ K(φ)` and `H_n(K(φ; R)) ≃ₗ[R] H_n(K(φ))`;
* binary products `K(φ; N₁ × N₂) ≅ K(φ; N₁) ⊞ K(φ; N₂)` and
  `H_n(K(φ; N₁ × N₂)) ≃ₗ[R] H_n(K(φ; N₁)) × H_n(K(φ; N₂))`;
* reindexing permutations `K(x ∘ e; N) ≅ K(x; N)` and `H_n(K(x ∘ e; N)) ≃ₗ[R] H_n(K(x; N))`;
* the exterior-multiplication chain nullhomotopy `smulHomotopy φ N m` witnessing that both
  `LinearMap.range φ` and `Module.annihilator R N` annihilate `H_n(K(φ; N))`, together with
  comaximality, surjectivity, and Nakayama vanishing criteria.

## Main definitions

* `PaperLib.koszulModuleComplex.unitIso` and `PaperLib.koszulModuleComplex.homologyUnitEquiv`:
  canonical identifications `K(φ; R) ≅ K(φ)` and `H_n(K(φ; R)) ≃ₗ[R] H_n(K(φ))` for unit
  coefficients `N = R`.
* `PaperLib.koszulModuleComplex.prodRightIso` and
  `PaperLib.koszulModuleComplex.homologyProdEquiv`: canonical identifications
  `K(φ; N₁ × N₂) ≅ K(φ; N₁) ⊞ K(φ; N₂)` and
  `H_n(K(φ; N₁ × N₂)) ≃ₗ[R] H_n(K(φ; N₁)) × H_n(K(φ; N₂))` for binary direct sums.
* `PaperLib.koszulModuleComplex.permIso` and `PaperLib.koszulModuleComplex.homologyPermEquiv`:
  reindexing invariance `K(x ∘ e; N) ≅ K(x; N)` and `H_n(K(x ∘ e; N)) ≃ₗ[R] H_n(K(x; N))`
  under bijections `e : α ≃ β` of finite index sets.
* `PaperLib.koszulModuleComplex.smulHomotopy`: the exterior-multiplication chain nullhomotopy of
  `φ m • 𝟙 (koszulModuleComplex φ N)` for `m : M`.

## Main results

* `PaperLib.koszulModuleComplex.unitIso_hom_f`, `PaperLib.koszulModuleComplex.unitIso_inv_f`,
  `PaperLib.koszulModuleComplex.homologyUnitEquiv_apply`, and
  `PaperLib.koszulModuleComplex.homologyUnitEquiv_symm_apply`: degreewise evaluation and homology
  action of the unit-coefficient isomorphism.
* `PaperLib.koszulModuleComplex.prodRightIso_hom_comp_fst`,
  `PaperLib.koszulModuleComplex.prodRightIso_hom_comp_snd`,
  `PaperLib.koszulModuleComplex.inl_comp_prodRightIso_inv`,
  `PaperLib.koszulModuleComplex.inr_comp_prodRightIso_inv`,
  `PaperLib.koszulModuleComplex.homologyProdEquiv_apply`, and
  `PaperLib.koszulModuleComplex.homologyProdEquiv_symm_apply`: universal-property and homology
  evaluation identities for binary product splitting.
* `PaperLib.koszulModuleComplex.linearCombination_comp_funCongrLeft`,
  `PaperLib.koszulModuleComplex.permIso_hom`, `PaperLib.koszulModuleComplex.permIso_inv`,
  `PaperLib.koszulModuleComplex.homologyPermEquiv_apply`, and
  `PaperLib.koszulModuleComplex.homologyPermEquiv_symm_apply`: compatibility of finite linear
  combinations with reindexing and degreewise evaluation of `permIso`.
* `PaperLib.koszulModuleComplex.smulHomotopy_hom`,
  `PaperLib.koszulModuleComplex.smul_homology_eq_zero`,
  `PaperLib.koszulModuleComplex.range_le_annihilator_homology`,
  `PaperLib.koszulModuleComplex.span_le_annihilator_homology`,
  `PaperLib.koszulModuleComplex.annihilator_le_annihilator_homology`,
  `PaperLib.koszulModuleComplex.sup_annihilator_le_annihilator_homology`, and
  `PaperLib.koszulModuleComplex.primaryComponent_homology_eq_top`: degreewise homotopy formula,
  annihilation of `H_n(K(φ; N))` by `LinearMap.range φ ⊔ Module.annihilator R N`, and
  power-torsion of Koszul homology.
* `PaperLib.koszulModuleComplex.subsingleton_homology_of_sup_annihilator_eq_top`,
  `PaperLib.koszulModuleComplex.subsingleton_homology_of_range_eq_top`, and
  `PaperLib.koszulModuleComplex.subsingleton_homology_of_smul_top_eq_top`: comaximality,
  surjectivity, and Nakayama vanishing criteria for `H_n(K(φ; N))`.

## References

* J.-L. Koszul, *Homologie et cohomologie des algèbres de Lie*,
  Bull. Soc. Math. France **78** (1950), 65–127. DOI: `10.24033/bsmf.1410`.
* W. Bruns and J. Herzog, *Cohen-Macaulay Rings*, Revised ed.,
  Cambridge Stud. Adv. Math. **39**, Cambridge Univ. Press, 1998. ISBN `0-521-56674-6`.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*,
  Grad. Texts in Math. **150**, Springer-Verlag, New York, 1995. ISBN `978-0-387-94268-1`.
* H. Matsumura, *Commutative Ring Theory*,
  Cambridge Stud. Adv. Math. **8**, Cambridge Univ. Press, 1987. ISBN `978-0-521-36764-6`.
* C. A. Weibel, *An Introduction to Homological Algebra*,
  Cambridge Stud. Adv. Math. **38**, Cambridge Univ. Press, 1994. ISBN `978-0-521-43500-0`.
-/

public section

noncomputable section

universe u v w

namespace PaperLib

open CategoryTheory Limits TauCeti
open scoped TensorProduct

namespace koszulModuleComplex

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

section StructuralIsos

/-- Right-unit cancellation `⋀[R]^n M ⊗[R] R ≃ₗ[R] ⋀[R]^n M` assembles into a canonical chain
isomorphism `K(φ; R) ≅ K(φ)`. -/
def unitIso (φ : Module.Dual R M) : koszulModuleComplex φ R ≅ koszulComplex φ where
  hom := ChainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom (TensorProduct.rid R (⋀[R]^n M)).toLinearMap) fun n ↦ by
      rw [koszulModuleComplex_d, koszulComplex_d]
      refine ModuleCat.hom_ext (TensorProduct.ext' fun x r ↦ ?_)
      change koszulDifferential φ n ((TensorProduct.rid R (⋀[R]^(n + 1) M)) (x ⊗ₜ[R] r)) =
        (TensorProduct.rid R (⋀[R]^n M)) (koszulModuleDifferential φ R n (x ⊗ₜ[R] r))
      simp
  inv := ChainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom (TensorProduct.rid R (⋀[R]^n M)).symm.toLinearMap) fun n ↦ by
      rw [koszulComplex_d, koszulModuleComplex_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun (x : ⋀[R]^(n + 1) M) ↦ ?_)
      change koszulModuleDifferential φ R n ((TensorProduct.rid R (⋀[R]^(n + 1) M)).symm x) =
        (TensorProduct.rid R (⋀[R]^n M)).symm (koszulDifferential φ n x)
      rw [TensorProduct.rid_symm_apply, TensorProduct.rid_symm_apply,
        koszulModuleDifferential_tmul]
  hom_inv_id := by
    ext n : 1
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x r ↦ ?_)
    change (TensorProduct.rid R (⋀[R]^n M)).symm
      ((TensorProduct.rid R (⋀[R]^n M)) (x ⊗ₜ[R] r)) = x ⊗ₜ[R] r
    exact (TensorProduct.rid R (⋀[R]^n M)).symm_apply_apply _
  inv_hom_id := by
    ext n : 1
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    change (TensorProduct.rid R (⋀[R]^n M))
      ((TensorProduct.rid R (⋀[R]^n M)).symm x) = x
    exact (TensorProduct.rid R (⋀[R]^n M)).apply_symm_apply x

/-- In degree `n`, `(unitIso φ).hom` is right-unit cancellation `TensorProduct.rid`. -/
@[simp]
theorem unitIso_hom_f (φ : Module.Dual R M) (n : ℕ) :
    (unitIso φ).hom.f n = ModuleCat.ofHom (TensorProduct.rid R (⋀[R]^n M)).toLinearMap :=
  (rfl)

/-- In degree `n`, `(unitIso φ).inv` is the inverse of `TensorProduct.rid`. -/
@[simp]
theorem unitIso_inv_f (φ : Module.Dual R M) (n : ℕ) :
    (unitIso φ).inv.f n = ModuleCat.ofHom (TensorProduct.rid R (⋀[R]^n M)).symm.toLinearMap :=
  (rfl)

/-- The canonical `R`-linear equivalence `H_n(K(φ; R)) ≃ₗ[R] H_n(K(φ))` induced by `unitIso φ`. -/
def homologyUnitEquiv (φ : Module.Dual R M) (n : ℕ) :
    (koszulModuleComplex φ R).homology n ≃ₗ[R] (koszulComplex φ).homology n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R)
    (ComplexShape.down ℕ) n).mapIso (unitIso φ)).toLinearEquiv

/-- Forward evaluation of `homologyUnitEquiv`. -/
@[simp]
theorem homologyUnitEquiv_apply (φ : Module.Dual R M) (n : ℕ)
    (z : (koszulModuleComplex φ R).homology n) :
    homologyUnitEquiv φ n z = (HomologicalComplex.homologyMap (unitIso φ).hom n).hom z :=
  (rfl)

/-- Inverse evaluation of `homologyUnitEquiv`. -/
@[simp]
theorem homologyUnitEquiv_symm_apply (φ : Module.Dual R M) (n : ℕ)
    (z : (koszulComplex φ).homology n) :
    (homologyUnitEquiv φ n).symm z = (HomologicalComplex.homologyMap (unitIso φ).inv n).hom z :=
  (rfl)

/-- Distributivity of tensor products over binary products induces a canonical isomorphism
`K(φ; N₁ × N₂) ≅ K(φ; N₁) ⊞ K(φ; N₂)` of chain complexes. -/
def prodRightIso (φ : Module.Dual R M) (N₁ N₂ : Type w) [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] :
    koszulModuleComplex φ (N₁ × N₂) ≅
      biprod (koszulModuleComplex φ N₁) (koszulModuleComplex φ N₂) where
  hom := biprod.lift (mapRight φ (LinearMap.fst R N₁ N₂)) (mapRight φ (LinearMap.snd R N₁ N₂))
  inv := biprod.desc (mapRight φ (LinearMap.inl R N₁ N₂)) (mapRight φ (LinearMap.inr R N₁ N₂))
  hom_inv_id := by
    have hid :
        LinearMap.inl R N₁ N₂ ∘ₗ LinearMap.fst R N₁ N₂ +
          LinearMap.inr R N₁ N₂ ∘ₗ LinearMap.snd R N₁ N₂ = LinearMap.id := by
      ext p <;> simp
    rw [biprod.lift_desc, ← mapRight_comp, ← mapRight_comp, ← mapRight_add, hid, mapRight_id]
  inv_hom_id := by
    refine biprod.hom_ext' _ _ ?_ ?_ <;> refine biprod.hom_ext _ _ ?_ ?_
    · simp [← mapRight_comp]
    · simp [← mapRight_comp]
    · simp [← mapRight_comp]
    · simp [← mapRight_comp]

/-- First projection of `(prodRightIso φ N₁ N₂).hom`. -/
@[reassoc (attr := simp)]
theorem prodRightIso_hom_comp_fst (φ : Module.Dual R M) (N₁ N₂ : Type w) [AddCommGroup N₁]
    [Module R N₁] [AddCommGroup N₂] [Module R N₂] :
    (prodRightIso φ N₁ N₂).hom ≫ biprod.fst = mapRight φ (LinearMap.fst R N₁ N₂) :=
  biprod.lift_fst _ _

/-- Second projection of `(prodRightIso φ N₁ N₂).hom`. -/
@[reassoc (attr := simp)]
theorem prodRightIso_hom_comp_snd (φ : Module.Dual R M) (N₁ N₂ : Type w) [AddCommGroup N₁]
    [Module R N₁] [AddCommGroup N₂] [Module R N₂] :
    (prodRightIso φ N₁ N₂).hom ≫ biprod.snd = mapRight φ (LinearMap.snd R N₁ N₂) :=
  biprod.lift_snd _ _

/-- First inclusion into `(prodRightIso φ N₁ N₂).inv`. -/
@[reassoc (attr := simp)]
theorem inl_comp_prodRightIso_inv (φ : Module.Dual R M) (N₁ N₂ : Type w) [AddCommGroup N₁]
    [Module R N₁] [AddCommGroup N₂] [Module R N₂] :
    biprod.inl ≫ (prodRightIso φ N₁ N₂).inv = mapRight φ (LinearMap.inl R N₁ N₂) :=
  biprod.inl_desc _ _

/-- Second inclusion into `(prodRightIso φ N₁ N₂).inv`. -/
@[reassoc (attr := simp)]
theorem inr_comp_prodRightIso_inv (φ : Module.Dual R M) (N₁ N₂ : Type w) [AddCommGroup N₁]
    [Module R N₁] [AddCommGroup N₂] [Module R N₂] :
    biprod.inr ≫ (prodRightIso φ N₁ N₂).inv = mapRight φ (LinearMap.inr R N₁ N₂) :=
  biprod.inr_desc _ _

private theorem homologyMap_mapRight_comp_apply {N₁ N₂ N₃ : Type w} [AddCommGroup N₁]
    [Module R N₁] [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₃] [Module R N₃]
    (φ : Module.Dual R M) (f : N₁ →ₗ[R] N₂) (g : N₂ →ₗ[R] N₃) (n : ℕ)
    (z : (koszulModuleComplex φ N₁).homology n) :
    (HomologicalComplex.homologyMap (mapRight φ g) n).hom
        ((HomologicalComplex.homologyMap (mapRight φ f) n).hom z) =
      (HomologicalComplex.homologyMap (mapRight φ (g ∘ₗ f)) n).hom z := by
  have h := congr(($(HomologicalComplex.homologyMap_comp (mapRight φ f) (mapRight φ g) n)).hom z)
  rw [← mapRight_comp] at h
  exact h.symm

/-- Koszul homology commutes with binary products of coefficient modules:
`H_n(K(φ; N₁ × N₂)) ≃ₗ[R] H_n(K(φ; N₁)) × H_n(K(φ; N₂))`. -/
def homologyProdEquiv (φ : Module.Dual R M) (N₁ N₂ : Type w) [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (n : ℕ) :
    (koszulModuleComplex φ (N₁ × N₂)).homology n ≃ₗ[R]
      ((koszulModuleComplex φ N₁).homology n × (koszulModuleComplex φ N₂).homology n) where
  toFun z :=
    ((HomologicalComplex.homologyMap (mapRight φ (LinearMap.fst R N₁ N₂)) n).hom z,
      (HomologicalComplex.homologyMap (mapRight φ (LinearMap.snd R N₁ N₂)) n).hom z)
  map_add' z₁ z₂ := Prod.ext (map_add _ z₁ z₂) (map_add _ z₁ z₂)
  map_smul' r z := Prod.ext (map_smul _ r z) (map_smul _ r z)
  invFun p :=
    (HomologicalComplex.homologyMap (mapRight φ (LinearMap.inl R N₁ N₂)) n).hom p.1 +
      (HomologicalComplex.homologyMap (mapRight φ (LinearMap.inr R N₁ N₂)) n).hom p.2
  left_inv z := by
    dsimp only
    have hid :
        LinearMap.inl R N₁ N₂ ∘ₗ LinearMap.fst R N₁ N₂ +
          LinearMap.inr R N₁ N₂ ∘ₗ LinearMap.snd R N₁ N₂ = LinearMap.id := by
      ext q <;> simp
    rw [homologyMap_mapRight_comp_apply, homologyMap_mapRight_comp_apply]
    have hsum := congr(($(HomologicalComplex.homologyMap_add
      (mapRight φ (LinearMap.inl R N₁ N₂ ∘ₗ LinearMap.fst R N₁ N₂))
      (mapRight φ (LinearMap.inr R N₁ N₂ ∘ₗ LinearMap.snd R N₁ N₂)) n)).hom z)
    rw [ModuleCat.hom_add, LinearMap.add_apply] at hsum
    rw [← hsum, ← mapRight_add, hid, mapRight_id, HomologicalComplex.homologyMap_id,
      ModuleCat.hom_id, LinearMap.id_apply]
  right_inv p := Prod.ext
    (by
      dsimp only
      rw [map_add, homologyMap_mapRight_comp_apply, homologyMap_mapRight_comp_apply,
        LinearMap.fst_comp_inl, LinearMap.fst_comp_inr, mapRight_id, mapRight_zero,
        HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero,
        ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.id_apply, LinearMap.zero_apply, add_zero])
    (by
      dsimp only
      rw [map_add, homologyMap_mapRight_comp_apply, homologyMap_mapRight_comp_apply,
        LinearMap.snd_comp_inl, LinearMap.snd_comp_inr, mapRight_id, mapRight_zero,
        HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero,
        ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.id_apply, LinearMap.zero_apply, zero_add])

/-- Forward evaluation of `homologyProdEquiv` via the two coordinate projections. -/
@[simp]
theorem homologyProdEquiv_apply (φ : Module.Dual R M) (N₁ N₂ : Type w) [AddCommGroup N₁]
    [Module R N₁] [AddCommGroup N₂] [Module R N₂] (n : ℕ)
    (z : (koszulModuleComplex φ (N₁ × N₂)).homology n) :
    homologyProdEquiv φ N₁ N₂ n z =
      ((HomologicalComplex.homologyMap (mapRight φ (LinearMap.fst R N₁ N₂)) n).hom z,
        (HomologicalComplex.homologyMap (mapRight φ (LinearMap.snd R N₁ N₂)) n).hom z) :=
  (rfl)

/-- Inverse evaluation of `homologyProdEquiv` via the two coordinate inclusions. -/
@[simp]
theorem homologyProdEquiv_symm_apply (φ : Module.Dual R M) (N₁ N₂ : Type w) [AddCommGroup N₁]
    [Module R N₁] [AddCommGroup N₂] [Module R N₂] (n : ℕ)
    (p : (koszulModuleComplex φ N₁).homology n × (koszulModuleComplex φ N₂).homology n) :
    (homologyProdEquiv φ N₁ N₂ n).symm p =
      (HomologicalComplex.homologyMap (mapRight φ (LinearMap.inl R N₁ N₂)) n).hom p.1 +
        (HomologicalComplex.homologyMap (mapRight φ (LinearMap.inr R N₁ N₂)) n).hom p.2 :=
  (rfl)

/-- Precomposing `Fintype.linearCombination R x` with `funCongrLeft e.symm` gives
`Fintype.linearCombination R (x ∘ e)`. -/
theorem linearCombination_comp_funCongrLeft {α β : Type v} [Fintype α] [Fintype β]
    (e : α ≃ β) (x : β → R) :
    Fintype.linearCombination R x ∘ₗ (LinearEquiv.funCongrLeft R R e.symm).toLinearMap =
      Fintype.linearCombination R (x ∘ e) := by
  ext v
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearEquiv.funCongrLeft_apply, Fintype.linearCombination_apply]
  rw [← e.sum_comp]
  simp

/-- Reindexing a finite sequence `x : β → R` along a bijection `e : α ≃ β` induces a canonical
chain isomorphism `K(x ∘ e; N) ≅ K(x; N)`. -/
def permIso {α β : Type v} [Fintype α] [Fintype β] (e : α ≃ β) (x : β → R) (N : Type w)
    [AddCommGroup N] [Module R N] :
    koszulModuleComplex (Fintype.linearCombination R (x ∘ e)) N ≅
      koszulModuleComplex (Fintype.linearCombination R x) N :=
  mapLeftIso (LinearEquiv.funCongrLeft R R e.symm) (linearCombination_comp_funCongrLeft e x) N

/-- Forward chain map of `permIso`. -/
@[simp]
theorem permIso_hom {α β : Type v} [Fintype α] [Fintype β] (e : α ≃ β) (x : β → R) (N : Type w)
    [AddCommGroup N] [Module R N] :
    (permIso e x N).hom =
      mapLeft (LinearEquiv.funCongrLeft R R e.symm).toLinearMap
        (linearCombination_comp_funCongrLeft e x) N :=
  mapLeftIso_hom _ _ _

/-- Inverse chain map of `permIso`. -/
@[simp]
theorem permIso_inv {α β : Type v} [Fintype α] [Fintype β] (e : α ≃ β) (x : β → R) (N : Type w)
    [AddCommGroup N] [Module R N] :
    (permIso e x N).inv =
      mapLeft (LinearEquiv.funCongrLeft R R e.symm).symm.toLinearMap
        (by
          rw [← linearCombination_comp_funCongrLeft e x, LinearMap.comp_assoc,
            LinearEquiv.comp_symm, LinearMap.comp_id]) N :=
  mapLeftIso_inv _ _ _

/-- Reindexing a finite sequence `x : β → R` along a bijection `e : α ≃ β` induces an `R`-linear
equivalence `H_n(K(x ∘ e; N)) ≃ₗ[R] H_n(K(x; N))` in every degree `n`. -/
def homologyPermEquiv {α β : Type v} [Fintype α] [Fintype β] (e : α ≃ β) (x : β → R) (N : Type w)
    [AddCommGroup N] [Module R N] (n : ℕ) :
    (koszulModuleComplex (Fintype.linearCombination R (x ∘ e)) N).homology n ≃ₗ[R]
      (koszulModuleComplex (Fintype.linearCombination R x) N).homology n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{max u v w} R)
    (ComplexShape.down ℕ) n).mapIso (permIso e x N)).toLinearEquiv

/-- Forward evaluation of `homologyPermEquiv`. -/
@[simp]
theorem homologyPermEquiv_apply {α β : Type v} [Fintype α] [Fintype β] (e : α ≃ β) (x : β → R)
    (N : Type w) [AddCommGroup N] [Module R N] (n : ℕ)
    (z : (koszulModuleComplex (Fintype.linearCombination R (x ∘ e)) N).homology n) :
    homologyPermEquiv e x N n z =
      (HomologicalComplex.homologyMap (permIso e x N).hom n).hom z :=
  (rfl)

/-- Inverse evaluation of `homologyPermEquiv`. -/
@[simp]
theorem homologyPermEquiv_symm_apply {α β : Type v} [Fintype α] [Fintype β] (e : α ≃ β)
    (x : β → R) (N : Type w) [AddCommGroup N] [Module R N] (n : ℕ)
    (z : (koszulModuleComplex (Fintype.linearCombination R x) N).homology n) :
    (homologyPermEquiv e x N n).symm z =
      (HomologicalComplex.homologyMap (permIso e x N).inv n).hom z :=
  (rfl)

end StructuralIsos

section Homotopy

variable (φ : Module.Dual R M) (N : Type w) [AddCommGroup N] [Module R N]

/-- **Koszul homotopy with module coefficients**: for `m : M`, exterior multiplication
`(m ∧ ·) ⊗ id_N` is a chain nullhomotopy of scalar multiplication by `φ m` on `K(φ; N)`. -/
def smulHomotopy (m : M) : Homotopy (φ m • 𝟙 (koszulModuleComplex φ N)) 0 :=
  Homotopy.mkChainComplex _
    (fun n ↦ ModuleCat.ofHom (LinearMap.rTensor N (ExteriorAlgebra.wedgeLeft m n)))
    (by
      rw [koszulModuleComplex_d]
      exact ModuleCat.hom_ext (koszulModuleDifferential_comp_wedgeLeft_rTensor_zero φ N m).symm)
    fun n ↦ by
      rw [koszulModuleComplex_d, koszulModuleComplex_d]
      exact ModuleCat.hom_ext (wedgeLeft_rTensor_comp_koszulModuleDifferential_add φ N m n).symm

/-- In degree `n`, `smulHomotopy φ N m` is `LinearMap.rTensor N (ExteriorAlgebra.wedgeLeft m n)`. -/
@[simp]
theorem smulHomotopy_hom (m : M) (n : ℕ) :
    (smulHomotopy φ N m).hom n (n + 1) =
      ModuleCat.ofHom (LinearMap.rTensor N (ExteriorAlgebra.wedgeLeft m n)) :=
  Homotopy.mkChainComplex_hom_succ _ _ _ _ n

/-- Every value `φ m` of the functional annihilates the Koszul homology `H_n(K(φ; N))` in every
degree `n`. -/
theorem smul_homology_eq_zero (m : M) (n : ℕ) (z : (koszulModuleComplex φ N).homology n) :
    φ m • z = 0 := by
  have h := (smulHomotopy φ N m).homologyMap_eq n
  rw [HomologicalComplex.homologyMap_smul, HomologicalComplex.homologyMap_id,
    HomologicalComplex.homologyMap_zero] at h
  simpa using congr(($h).hom z)

/-- The image ideal `LinearMap.range φ` annihilates `H_n(K(φ; N))` in every degree `n`. -/
theorem range_le_annihilator_homology (n : ℕ) :
    LinearMap.range φ ≤ Module.annihilator R ((koszulModuleComplex φ N).homology n) := by
  rintro _ ⟨m, rfl⟩
  exact Module.mem_annihilator.mpr (smul_homology_eq_zero φ N m n)

/-- For any finite sequence `x : ι → R`, the ideal `Ideal.span (Set.range x)` annihilates the
sequence Koszul homology `H_n(K(x; N))` in every degree `n`. -/
theorem span_le_annihilator_homology {ι : Type v} [Fintype ι] (x : ι → R) (n : ℕ) :
    Ideal.span (Set.range x) ≤
      Module.annihilator R
        ((koszulModuleComplex (Fintype.linearCombination R x) N).homology n) := by
  simpa only [Fintype.range_linearCombination] using
    range_le_annihilator_homology (Fintype.linearCombination R x) N n

/-- Every scalar annihilating the coefficient module `N` also annihilates `H_n(K(φ; N))`. -/
theorem annihilator_le_annihilator_homology (n : ℕ) :
    Module.annihilator R N ≤ Module.annihilator R ((koszulModuleComplex φ N).homology n) := by
  intro r hr
  rw [Module.mem_annihilator] at hr ⊢
  have hzero : r • 𝟙 (koszulModuleComplex φ N) = 0 := by
    ext k : 1
    rw [HomologicalComplex.smul_f_apply, HomologicalComplex.id_f,
      HomologicalComplex.zero_f_apply]
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y ↦ ?_)
    change r • (x ⊗ₜ[R] y) = 0
    rw [← TensorProduct.tmul_smul, hr y, TensorProduct.tmul_zero]
  have hmap := congrArg (fun f ↦ HomologicalComplex.homologyMap f n) hzero
  rw [HomologicalComplex.homologyMap_smul, HomologicalComplex.homologyMap_id,
    HomologicalComplex.homologyMap_zero] at hmap
  intro z
  simpa using congr(($hmap).hom z)

/-- Both `LinearMap.range φ` and `Module.annihilator R N` lie in the annihilator of
`H_n(K(φ; N))`. -/
theorem sup_annihilator_le_annihilator_homology (n : ℕ) :
    LinearMap.range φ ⊔ Module.annihilator R N ≤
      Module.annihilator R ((koszulModuleComplex φ N).homology n) :=
  sup_le (range_le_annihilator_homology φ N n) (annihilator_le_annihilator_homology φ N n)

/-- Koszul homology with coefficients in `N` is power-torsion for `LinearMap.range φ`. -/
@[simp]
theorem primaryComponent_homology_eq_top (n : ℕ) :
    Ideal.primaryComponent ((koszulModuleComplex φ N).homology n) (LinearMap.range φ) = ⊤ :=
  Ideal.primaryComponent_eq_top_of_le_annihilator _ (n := 1)
    ((pow_one _).trans_le (range_le_annihilator_homology φ N n))

variable {φ N}

/-- If `LinearMap.range φ` and `Module.annihilator R N` are comaximal in `R`, then `H_n(K(φ; N))`
is trivial in every degree `n`. -/
theorem subsingleton_homology_of_sup_annihilator_eq_top
    (h : LinearMap.range φ ⊔ Module.annihilator R N = ⊤) (n : ℕ) :
    Subsingleton ((koszulModuleComplex φ N).homology n) := by
  have h1 : (1 : R) ∈ Module.annihilator R ((koszulModuleComplex φ N).homology n) :=
    sup_annihilator_le_annihilator_homology φ N n (h ▸ Submodule.mem_top)
  rw [Module.mem_annihilator] at h1
  exact subsingleton_of_forall_eq 0 fun z ↦ by rw [← one_smul R z, h1 z]

/-- If `φ` is surjective (`LinearMap.range φ = ⊤`), then `H_n(K(φ; N))` vanishes in every degree
`n` for arbitrary coefficient modules `N`. -/
theorem subsingleton_homology_of_range_eq_top (h : LinearMap.range φ = ⊤) (n : ℕ) :
    Subsingleton ((koszulModuleComplex φ N).homology n) :=
  subsingleton_homology_of_sup_annihilator_eq_top (by simp [h]) n

/-- When `N` is a finitely generated `R`-module and `LinearMap.range φ • ⊤ = ⊤`, Nakayama's lemma
implies that `H_n(K(φ; N))` vanishes in every degree `n : ℕ`. -/
theorem subsingleton_homology_of_smul_top_eq_top [Module.Finite R N]
    (h : LinearMap.range φ • (⊤ : Submodule R N) = ⊤) (n : ℕ) :
    Subsingleton ((koszulModuleComplex φ N).homology n) := by
  obtain ⟨r, hr₁, hr₂⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (LinearMap.range φ) (⊤ : Submodule R N) Module.Finite.fg_top (by rw [h])
  refine subsingleton_homology_of_sup_annihilator_eq_top ?_ n
  rw [Ideal.eq_top_iff_one]
  have h1 : 1 - r ∈ LinearMap.range φ := by simpa only [neg_sub] using neg_mem hr₁
  have h2 : r ∈ Module.annihilator R N :=
    Module.mem_annihilator.mpr fun y ↦ hr₂ y Submodule.mem_top
  simpa only [sub_add_cancel] using Submodule.add_mem_sup h1 h2

end Homotopy

end koszulModuleComplex

end PaperLib
