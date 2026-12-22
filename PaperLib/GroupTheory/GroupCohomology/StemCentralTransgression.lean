module

public import PaperLib.GroupTheory.GroupCohomology.BaerSum
public import PaperLib.GroupTheory.GroupExtension.StemExtension
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.GroupCohomology.FiveTerm
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Stem-Central Transgression and Inflation Exactness

Central transgression for central subgroups `N ≤ center G` and surjective central/stem extensions
`p : E →* Q`:

1. **Quotient Section Factor Sets**: `groupCohomology.quotientSectionFactorSet` for `N ≤ center G`.
2. **Central Transgression & Section Formula**: `groupCohomology.centralTransgression`,
   `groupCohomology.centralTransgression_apply_section`, exactness
   `groupCohomology.range_centralTransgression_eq_ker_inf`, and stem injectivity
   `groupCohomology.centralTransgression_injective_of_le_commutator`.
3. **Extension Transgression**: `groupCohomology.extensionTransgression`, exactness
   `groupCohomology.range_extensionTransgression_eq_ker_map`, and stem injectivity
   `groupCohomology.extensionTransgression_injective_of_isStemExtension`.
4. **Witnesses**: `D₈ / Z(D₈)` nontrivial stem transgression and `C₂ × C₂` non-stem sharpness.

## References

* Sumana Hatui, *On Projective representations of direct product of groups*, arXiv:2311.11049
  (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement
open CategoryTheory TauCeti

/-! ## 1. Central Transgression and Exactness -/

namespace groupCohomology
section StemCentralTransgression
variable {G M : Type} [Group G] [CommGroup M] [MulDistribMulAction G M]

private lemma isTrivial_ofMulDistribMulAction (htriv : ∀ (g : G) (m : M), g • m = m) :
    (Rep.ofMulDistribMulAction G M).IsTrivial :=
  ⟨fun g ↦ LinearMap.ext fun m ↦ congrArg Additive.ofMul (htriv g (Additive.toMul m))⟩

private def linearMapOfIntAddHom {U W : Type*} [AddCommGroup U] [AddCommGroup W]
    (mU : Module ℤ U) (mW : Module ℤ W) (f : U →+ W) :
    @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) U W _ _ mU mW where
  toFun := f; map_add' := f.map_add
  map_smul' := by
    have hU : mU = AddCommGroup.toIntModule U := Subsingleton.elim _ _
    have hW : mW = AddCommGroup.toIntModule W := Subsingleton.elim _ _
    cases hU; cases hW; exact map_zsmul f

private def addHomToModuleCat {U : Type*} [AddCommGroup U] [mU : Module ℤ U]
    {W : ModuleCat ℤ} (f : U →+ W) : U →ₗ[ℤ] W :=
  linearMapOfIntAddHom mU W.isModule f

private lemma quotientToInvariants_equivariant (N : Subgroup G) [N.Normal]
    [MulDistribMulAction (G ⧸ N) M]
    (htriv : ∀ (g : G) (m : M), g • m = m) (htrivQ : ∀ (q : G ⧸ N) (m : M), q • m = m)
    [Representation.IsTrivial ((Rep.ofMulDistribMulAction G M).ρ.comp N.subtype)]
    (e : G ⧸ N →* G ⧸ N) (he : ∀ q, e q = q) (q : G ⧸ N) :
    let A := Rep.ofMulDistribMulAction G M
    let eLin : (Rep.ofMulDistribMulAction (G ⧸ N) M).V ≃ₗ[ℤ] (A.quotientToInvariants N).V :=
      (LinearEquiv.ofTop (Representation.invariants (A.ρ.comp N.subtype))
        (Representation.invariants_eq_top _)).symm
    eLin.toLinearMap ∘ₗ (Rep.ofMulDistribMulAction (G ⧸ N) M).ρ q =
      (A.quotientToInvariants N).ρ (e q) ∘ₗ eLin.toLinearMap := by
  intro A eLin; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine LinearMap.ext fun x ↦ Subtype.ext ?_; let x' : Additive M := x
  change Additive.ofMul ((g : G ⧸ N) • Additive.toMul x') =
    ((A.quotientToInvariants N).ρ (e (g : G ⧸ N)) (eLin x) : A)
  rw [he, htrivQ, Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
    LinearMap.restrict_apply]; exact (congrArg Additive.ofMul (htriv g (Additive.toMul x'))).symm

private noncomputable def quotientToInvariantsCoeffHom (N : Subgroup G) [N.Normal]
    [MulDistribMulAction (G ⧸ N) M]
    (htriv : ∀ (g : G) (m : M), g • m = m) (htrivQ : ∀ (q : G ⧸ N) (m : M), q • m = m)
    [Representation.IsTrivial ((Rep.ofMulDistribMulAction G M).ρ.comp N.subtype)] :
    Rep.res (MonoidHom.id (G ⧸ N)) (Rep.ofMulDistribMulAction (G ⧸ N) M) ⟶
      (Rep.ofMulDistribMulAction G M).quotientToInvariants N :=
  let A := Rep.ofMulDistribMulAction G M
  Rep.ofHom ⟨(LinearEquiv.ofTop (Representation.invariants (A.ρ.comp N.subtype))
    (Representation.invariants_eq_top _)).symm.toLinearMap,
    quotientToInvariants_equivariant N htriv htrivQ (MonoidHom.id _) (fun _ ↦ rfl)⟩

private noncomputable def quotientToInvariantsH2IsoOfTrivial (N : Subgroup G) [N.Normal]
    [MulDistribMulAction (G ⧸ N) M]
    (htriv : ∀ (g : G) (m : M), g • m = m) (htrivQ : ∀ (q : G ⧸ N) (m : M), q • m = m)
    [Representation.IsTrivial ((Rep.ofMulDistribMulAction G M).ρ.comp N.subtype)] :
    H2 (Rep.ofMulDistribMulAction (G ⧸ N) M) ≅
      H2 ((Rep.ofMulDistribMulAction G M).quotientToInvariants N) :=
  let A := Rep.ofMulDistribMulAction G M
  groupCohomology.mapIso (MulEquiv.refl (G ⧸ N))
    (LinearEquiv.ofTop (Representation.invariants (A.ρ.comp N.subtype))
      (Representation.invariants_eq_top _)).symm
    (quotientToInvariants_equivariant N htriv htrivQ (MulEquiv.refl _).toMonoidHom (fun _ ↦ rfl)) 2

private theorem quotientToInvariantsH2IsoOfTrivial_hom_eq (N : Subgroup G) [N.Normal]
    [MulDistribMulAction (G ⧸ N) M]
    (htriv : ∀ (g : G) (m : M), g • m = m) (htrivQ : ∀ (q : G ⧸ N) (m : M), q • m = m)
    [Representation.IsTrivial ((Rep.ofMulDistribMulAction G M).ρ.comp N.subtype)] :
    (quotientToInvariantsH2IsoOfTrivial N htriv htrivQ).hom = groupCohomology.map
      (MonoidHom.id (G ⧸ N)) (quotientToInvariantsCoeffHom N htriv htrivQ) 2 :=
  groupCohomology.map_congr (by ext; rfl) (by ext; rfl) 2

private theorem quotientToInvariantsH2Iso_comp_HInfRes (N : Subgroup G) [N.Normal]
    [MulDistribMulAction (G ⧸ N) M]
    (htriv : ∀ (g : G) (m : M), g • m = m) (htrivQ : ∀ (q : G ⧸ N) (m : M), q • m = m)
    [Representation.IsTrivial ((Rep.ofMulDistribMulAction G M).ρ.comp N.subtype)] :
    (quotientToInvariantsH2IsoOfTrivial N htriv htrivQ).hom ≫
        (HInfRes (Rep.ofMulDistribMulAction G M) N 2).f = groupCohomology.map (QuotientGroup.mk' N)
      (Rep.resOfMulDistribMulActionHom (QuotientGroup.mk' N) (fun _ _ ↦ by rw [htriv, htrivQ]))
      2 := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun ξ ↦ ?_
  induction ξ using H2_induction_on with | @h z =>
  rw [ModuleCat.hom_comp, LinearMap.comp_apply,
    quotientToInvariantsH2IsoOfTrivial_hom_eq N htriv htrivQ, HInfRes_f, H2π_comp_map_apply,
    H2π_comp_map_apply, H2π_comp_map_apply]; congr 1

private theorem conjInvariants_eq_top_of_le_center {N : Subgroup G} [N.Normal]
    (htriv : ∀ (g : G) (m : M), g • m = m) (hcent : N ≤ Subgroup.center G) (n : ℕ) :
    conjInvariants (Rep.ofMulDistribMulAction G M) N n = ⊤ := by
  let A := Rep.ofMulDistribMulAction G M
  rw [eq_top_iff]; intro x _; rw [mem_conjInvariants_iff]; intro g
  have hconj : normalConjHom N g = MonoidHom.id N := MonoidHom.ext fun y ↦ Subtype.ext <| by
    simp only [coe_normalConjHom_apply, MonoidHom.id_apply]
    rw [mul_assoc, ← Subgroup.mem_center_iff.mp (hcent y.property) g, inv_mul_cancel_left]
  have hmap : conjActMap A N g n = 𝟙 (groupCohomology (Rep.res N.subtype A) n) := by
    rw [conjActMap_def, ← groupCohomology.map_id (G := N) (B := Rep.res N.subtype A) n]
    refine groupCohomology.map_congr hconj (LinearMap.ext fun a ↦ ?_) n
    change (normalConjResHom A N g).hom a = a; rw [normalConjResHom_hom_apply]
    let a' : Additive M := a; exact congrArg Additive.ofMul (htriv g (Additive.toMul a'))
  rw [hmap, ModuleCat.hom_id, LinearMap.id_apply]

private def centralHomToAdd (N : Subgroup G) (χ : N →* M) :
    Additive N →+ ↑(Rep.res N.subtype (Rep.ofMulDistribMulAction G M)) where
  toFun a := (Additive.ofMul (χ a.toMul) : Additive M)
  map_zero' := by change (Additive.ofMul (χ (Additive.toMul 0)) : Additive M) = 0; simp
  map_add' a b := by
    change (Additive.ofMul (χ (Additive.toMul (a + b))) : Additive M) =
      (Additive.ofMul (χ a.toMul) : Additive M) + Additive.ofMul (χ b.toMul); simp

private noncomputable def centralH1ConjInvariantsAddEquiv {N : Subgroup G} [N.Normal]
    (htriv : ∀ (g : G) (m : M), g • m = m) (hcent : N ≤ Subgroup.center G)
    [(Rep.res N.subtype (Rep.ofMulDistribMulAction G M)).IsTrivial] :
    Additive (N →* M) ≃+ conjInvariants (Rep.ofMulDistribMulAction G M) N 1 :=
  let A := Rep.ofMulDistribMulAction G M
  let eHom : Additive (N →* M) ≃+ (Additive N →+ ↑(Rep.res N.subtype A)) :=
    { toFun := fun χ ↦ centralHomToAdd N (Additive.toMul χ)
      invFun := fun φ ↦ Additive.ofMul
        { toFun := fun x ↦ Additive.toMul (φ (Additive.ofMul x) : Additive M)
          map_one' := by
            let y : Additive M := φ 0; have hy : y = 0 := map_zero φ
            change Additive.toMul y = 1; rw [hy]; rfl
          map_mul' := fun x y ↦ by
            let a : Additive M := φ (Additive.ofMul x); let b : Additive M := φ (Additive.ofMul y)
            let c : Additive M := φ (Additive.ofMul (x * y))
            have hc : c = a + b := by dsimp only [a, b, c]; rw [ofMul_mul, map_add]; rfl
            change Additive.toMul c = Additive.toMul a * Additive.toMul b; rw [hc]; rfl }
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let iso2 := (H1IsoOfIsTrivial (Rep.res N.subtype A)).symm
  let e2 : (Additive N →+ ↑(Rep.res N.subtype A)) ≃+ groupCohomology (Rep.res N.subtype A) 1 :=
    { toFun := iso2.hom.hom, invFun := iso2.inv.hom, map_add' := fun _ _ ↦ map_add _ _ _
      left_inv := fun x ↦ by change (iso2.hom ≫ iso2.inv).hom x = x; rw [Iso.hom_inv_id]; rfl
      right_inv := fun y ↦ by change (iso2.inv ≫ iso2.hom).hom y = y; rw [Iso.inv_hom_id]; rfl }
  let htop := conjInvariants_eq_top_of_le_center htriv hcent 1
  let eTop : groupCohomology (Rep.res N.subtype A) 1 ≃+ conjInvariants A N 1 :=
    { toFun := fun x ↦ ⟨x, by rw [htop]; trivial⟩, invFun := Subtype.val
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  eHom.trans (e2.trans eTop)

/-- The commutative group structure on a central subgroup `N ≤ Subgroup.center G`. -/
@[expose, instance_reducible]
def centralSubgroupCommGroup {N : Subgroup G} (hcent : N ≤ Subgroup.center G) :
    CommGroup N :=
  { mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hcent a.property) b.val).symm }

private theorem resSubtypeIsTrivial (N : Subgroup G) (htriv : ∀ (g : G) (m : M), g • m = m) :
    Representation.IsTrivial ((Rep.ofMulDistribMulAction G M).ρ.comp N.subtype) :=
  ⟨fun x ↦ LinearMap.ext fun m ↦ congrArg Additive.ofMul (htriv x.val (Additive.toMul m))⟩

private def centralCocycle₁ {H : Type} [Group H] [MulDistribMulAction H M]
    (htriv : ∀ (h : H) (m : M), h • m = m) (φ : H →* M) :
    cocycles₁ (Rep.ofMulDistribMulAction H M) :=
  ⟨fun x ↦ Additive.ofMul (φ x), (mem_cocycles₁_iff _).2 fun x y ↦ by
    have hρ : (Rep.ofMulDistribMulAction H M).ρ x (Additive.ofMul (φ y)) = Additive.ofMul (φ y) :=
      congrArg Additive.ofMul (htriv x (φ y))
    have hxy : Additive.ofMul (φ (x * y)) = Additive.ofMul (φ y) + Additive.ofMul (φ x) := by
      rw [map_mul, ofMul_mul, add_comm]
    exact hxy.trans (congrArg (· + Additive.ofMul (φ x)) hρ.symm)⟩

private def centralResCocycle₁ {N : Subgroup G}
    (htriv : ∀ (g : G) (m : M), g • m = m) (χ : N →* M) :
    cocycles₁ (Rep.res N.subtype (Rep.ofMulDistribMulAction G M)) :=
  ⟨fun x ↦ Additive.ofMul (χ x), (mem_cocycles₁_iff _).2 fun x y ↦ by
    have hρ : (Rep.res N.subtype (Rep.ofMulDistribMulAction G M)).ρ x (Additive.ofMul (χ y)) =
        Additive.ofMul (χ y) :=
      congrArg Additive.ofMul (htriv x.val (χ y))
    have hxy : Additive.ofMul (χ (x * y)) = Additive.ofMul (χ y) + Additive.ofMul (χ x) := by
      rw [map_mul, ofMul_mul, add_comm]
    exact hxy.trans (congrArg (· + Additive.ofMul (χ x)) hρ.symm)⟩

private lemma H1π_centralCocycle_eq {N : Subgroup G} [N.Normal]
    (htriv : ∀ (g : G) (m : M), g • m = m) (hcent : N ≤ Subgroup.center G) (χ : N →* M) :
    let _ := resSubtypeIsTrivial N htriv
    let A := Rep.ofMulDistribMulAction G M
    H1π (Rep.res N.subtype A) (centralResCocycle₁ htriv χ) =
      (centralH1ConjInvariantsAddEquiv htriv hcent (Additive.ofMul χ)).val := by
  let _ := resSubtypeIsTrivial N htriv
  let A := Rep.ofMulDistribMulAction G M
  apply (ModuleCat.mono_iff_injective (H1IsoOfIsTrivial (Rep.res N.subtype A)).hom).1 inferInstance
  have hinv : (H1IsoOfIsTrivial (Rep.res N.subtype A)).hom
      ((H1IsoOfIsTrivial (Rep.res N.subtype A)).symm.hom (centralHomToAdd N χ)) =
      centralHomToAdd N χ := by
    change ((H1IsoOfIsTrivial (Rep.res N.subtype A)).symm.hom ≫
      (H1IsoOfIsTrivial (Rep.res N.subtype A)).hom) (centralHomToAdd N χ) = _
    rw [Iso.symm_hom, Iso.inv_hom_id]; rfl
  change _ = (H1IsoOfIsTrivial (Rep.res N.subtype A)).hom.hom
    ((H1IsoOfIsTrivial (Rep.res N.subtype A)).symm.hom (centralHomToAdd N χ))
  dsimp only [A] at hinv ⊢; rw [hinv]; refine AddMonoidHom.ext fun a ↦ ?_
  change (H1IsoOfIsTrivial (Rep.res N.subtype A)).hom (H1π _ _) a = _
  rw [H1IsoOfIsTrivial_H1π_apply_apply]; rfl

/-- Factor set on `G ⧸ N` with values in `N ≤ center G` attached to a normalized section `μ`. -/
def quotientSectionFactorSet {N : Subgroup G} [N.Normal] (hcent : N ≤ Subgroup.center G)
    (μ : (G ⧸ N) → G) (hμ1 : μ 1 = 1) (hμ : ∀ q : G ⧸ N, (μ q : G ⧸ N) = q) :
    let _ := centralSubgroupCommGroup hcent
    let _ := TauCeti.trivialMulDistribMulAction (G ⧸ N) N
    FactorSet (G ⧸ N) N :=
  let _ := centralSubgroupCommGroup hcent
  let _ := TauCeti.trivialMulDistribMulAction (G ⧸ N) N
  have hmem (q₁ q₂ : G ⧸ N) : μ q₁ * μ q₂ * (μ (q₁ * q₂))⁻¹ ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, hμ, hμ, hμ, mul_inv_cancel]
  { toFun := fun p ↦ ⟨μ p.1 * μ p.2 * (μ (p.1 * p.2))⁻¹, hmem p.1 p.2⟩
    isMulCocycle₂' := fun q₁ q₂ q₃ ↦ Subtype.ext <| by
      rw [TauCeti.trivialMulDistribMulAction_smul]
      change (μ (q₁ * q₂) * μ q₃ * (μ (q₁ * q₂ * q₃))⁻¹) * (μ q₁ * μ q₂ * (μ (q₁ * q₂))⁻¹) =
        (μ q₂ * μ q₃ * (μ (q₂ * q₃))⁻¹) * (μ q₁ * μ (q₂ * q₃) * (μ (q₁ * (q₂ * q₃)))⁻¹)
      have hc1 := Subgroup.mem_center_iff.mp (hcent (hmem q₁ q₂))
        (μ (q₁ * q₂) * μ q₃ * (μ (q₁ * q₂ * q₃))⁻¹)
      have hc2 := (Subgroup.mem_center_iff.mp (hcent (hmem q₂ q₃)) (μ q₁)).symm
      rw [hc1, ← mul_assoc (μ q₂ * μ q₃ * (μ (q₂ * q₃))⁻¹) (μ q₁ * μ (q₂ * q₃)),
        ← mul_assoc (μ q₂ * μ q₃ * (μ (q₂ * q₃))⁻¹) (μ q₁) (μ (q₂ * q₃)), hc2]
      simp only [mul_assoc, inv_mul_cancel_left]
    map_one_one' := Subtype.ext (by simp [hμ1]) }

@[simp] theorem coe_quotientSectionFactorSet_apply {N : Subgroup G} [N.Normal]
    (hcent : N ≤ Subgroup.center G) (μ : (G ⧸ N) → G) (hμ1 : μ 1 = 1)
    (hμ : ∀ q : G ⧸ N, (μ q : G ⧸ N) = q) (q₁ q₂ : G ⧸ N) :
    let _ := centralSubgroupCommGroup hcent
    let _ := TauCeti.trivialMulDistribMulAction (G ⧸ N) N
    (quotientSectionFactorSet hcent μ hμ1 hμ (q₁, q₂) : G) =
      μ q₁ * μ q₂ * (μ (q₁ * q₂))⁻¹ := by rfl

/-- The **central transgression homomorphism** `Additive (N →* M) →ₗ[ℤ] H²(G ⧸ N, M)` for
`N ≤ center G`. -/
noncomputable def centralTransgression {N : Subgroup G} [N.Normal]
    [MulDistribMulAction (G ⧸ N) M]
    (htriv : ∀ (g : G) (m : M), g • m = m) (htrivQ : ∀ (q : G ⧸ N) (m : M), q • m = m)
    (hcent : N ≤ Subgroup.center G) :
    Additive (N →* M) →ₗ[ℤ] H2 (Rep.ofMulDistribMulAction (G ⧸ N) M) :=
  let _ := resSubtypeIsTrivial N htriv
  addHomToModuleCat
    (-((quotientToInvariantsH2IsoOfTrivial N htriv htrivQ).inv.hom.toAddMonoidHom.comp
      ((transgression (Rep.ofMulDistribMulAction G M) N).hom.toAddMonoidHom.comp
        (centralH1ConjInvariantsAddEquiv htriv hcent).toAddMonoidHom)))

/-- **Explicit section formula for `centralTransgression`**. -/
theorem centralTransgression_apply_section {N : Subgroup G} [N.Normal]
    [MulDistribMulAction (G ⧸ N) M]
    (htriv : ∀ (g : G) (m : M), g • m = m) (htrivQ : ∀ (q : G ⧸ N) (m : M), q • m = m)
    (hcent : N ≤ Subgroup.center G) (μ : (G ⧸ N) → G) (hμ1 : μ 1 = 1)
    (hμ : ∀ q : G ⧸ N, (μ q : G ⧸ N) = q) (χ : N →* M) :
    let _ := centralSubgroupCommGroup hcent
    let _ := TauCeti.trivialMulDistribMulAction (G ⧸ N) N
    let χ' : N →*[G ⧸ N] M :=
      { toFun := χ
        map_one' := χ.map_one
        map_mul' := χ.map_mul
        map_smul' := fun q x ↦ by rw [htrivQ, TauCeti.trivialMulDistribMulAction_smul] }
    centralTransgression htriv htrivQ hcent (Additive.ofMul χ) =
      ((quotientSectionFactorSet hcent μ hμ1 hμ).map χ').cohomologyClass := by
  let _ := centralSubgroupCommGroup hcent
  let _ := TauCeti.trivialMulDistribMulAction (G ⧸ N) N
  let _ := resSubtypeIsTrivial N htriv
  let A := Rep.ofMulDistribMulAction G M
  let χ' : N →*[G ⧸ N] M :=
    { toFun := χ
      map_one' := χ.map_one
      map_mul' := χ.map_mul
      map_smul' := fun q x ↦ by rw [htrivQ, TauCeti.trivialMulDistribMulAction_smul] }
  let κ : G → N := fun g ↦ ⟨(μ (g : G ⧸ N))⁻¹ * g, by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hμ, inv_mul_cancel]⟩
  have hκ_mul (g : G) (x : N) : κ (g * x) = κ g * x := Subtype.ext <| by
    have hx : ((g * x : G) : G ⧸ N) = (g : G ⧸ N) := by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 x.property, mul_one]
    simp only [κ, Subgroup.coe_mul, hx, mul_assoc]
  have hκ_mul_left (g₁ g₂ : G) :
      κ (g₁ * g₂) = quotientSectionFactorSet hcent μ hμ1 hμ ((g₁ : G ⧸ N), (g₂ : G ⧸ N)) *
        (κ g₁ * κ g₂) := Subtype.ext <| by
    let q₁ : G ⧸ N := g₁; let q₂ : G ⧸ N := g₂
    have hc1 := (Subgroup.mem_center_iff.mp (hcent (κ g₁).property) (μ q₂)).symm
    have hcs := Subgroup.mem_center_iff.mp
      (hcent (quotientSectionFactorSet hcent μ hμ1 hμ (q₁, q₂)).property) (μ (q₁ * q₂))
    rw [coe_quotientSectionFactorSet_apply] at hcs
    change (μ ((g₁ * g₂ : G) : G ⧸ N))⁻¹ * (g₁ * g₂) =
      (μ q₁ * μ q₂ * (μ (q₁ * q₂))⁻¹) * ((κ g₁ : G) * (κ g₂ : G))
    rw [QuotientGroup.mk_mul]; change (μ (q₁ * q₂))⁻¹ * (g₁ * g₂) = _
    conv_lhs => rw [show g₁ = μ q₁ * (κ g₁ : G) by simp [κ, q₁],
      show g₂ = μ q₂ * (κ g₂ : G) by simp [κ, q₂]]
    rw [mul_assoc (μ q₁), ← mul_assoc (κ g₁ : G), hc1, mul_assoc (μ q₂), ← mul_assoc (μ q₁),
      ← mul_assoc (μ (q₁ * q₂))⁻¹]; congr 1
    calc (μ (q₁ * q₂))⁻¹ * (μ q₁ * μ q₂)
        = (μ (q₁ * q₂))⁻¹ * ((μ q₁ * μ q₂ * (μ (q₁ * q₂))⁻¹) * μ (q₁ * q₂)) := by group
      _ = (μ (q₁ * q₂))⁻¹ * (μ (q₁ * q₂) * (μ q₁ * μ q₂ * (μ (q₁ * q₂))⁻¹)) := by rw [← hcs]
      _ = μ q₁ * μ q₂ * (μ (q₁ * q₂))⁻¹ := by group
  let f : G → A := fun g ↦ Additive.ofMul (χ (κ g))
  let y := centralH1ConjInvariantsAddEquiv htriv hcent (Additive.ofMul χ)
  let c₁ : cocycles₁ (Rep.res N.subtype A) := centralResCocycle₁ htriv χ
  have hc₁ : H1π (Rep.res N.subtype A) c₁ = y.val := H1π_centralCocycle_eq htriv hcent χ
  have hf : IsTransgressionLift A N c₁ f := isTransgressionLift_iff.2
    ⟨fun g x ↦ by
      change Additive.ofMul (χ (κ (g * x))) = f g + A.ρ g (Additive.ofMul (χ x))
      rw [hκ_mul, map_mul, ofMul_mul]
      exact congrArg (f g + ·) (congrArg Additive.ofMul (htriv g (χ x))).symm,
    fun g x ↦ by
      have hconj : normalConjHom N g x = x := Subtype.ext <| by
        rw [coe_normalConjHom_apply, mul_assoc, ← Subgroup.mem_center_iff.mp (hcent x.property) g,
          inv_mul_cancel_left]
      have hρg : A.ρ g (c₁ (normalConjHom N g x)) = c₁ x := by
        rw [hconj]; exact congrArg Additive.ofMul (htriv g (χ x))
      have hρx : d₀₁ (Rep.res N.subtype A) (f g) x = 0 := by
        change A.ρ (x : G) (f g) - f g = 0
        rw [show A.ρ (x : G) (f g) = f g from congrArg Additive.ofMul (htriv x (χ (κ g))), sub_self]
      rw [hρg, sub_self, hρx]⟩
  have htrans : (transgression A N).hom y =
      -((quotientToInvariantsH2IsoOfTrivial N htriv htrivQ).hom.hom
        (((quotientSectionFactorSet hcent μ hμ1 hμ).map χ').cohomologyClass)) := by
    rw [transgression_eq_H2π y c₁ hc₁ hf, FactorSet.cohomologyClass_def,
      quotientToInvariantsH2IsoOfTrivial_hom_eq, ← map_neg, ← map_neg, H2π_comp_map_apply]
    congr 1; refine cocycles₂_ext fun q₁ q₂ ↦ ?_
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    apply Subtype.ext
    rw [hf.coe_descendCocycle_apply_mk, TauCeti.groupCohomology.mapCocycles₂_apply]
    let cs : A := Additive.ofMul (χ (quotientSectionFactorSet hcent μ hμ1 hμ (↑g₁, ↑g₂)))
    have hρ : A.ρ g₁ (f g₂) = f g₂ := congrArg Additive.ofMul (htriv g₁ (χ (κ g₂)))
    have hf12 : f (g₁ * g₂) = f g₁ + f g₂ + cs := by
      have h1 : Additive.ofMul (χ (κ (g₁ * g₂))) =
          Additive.ofMul (χ (κ g₁)) + Additive.ofMul (χ (κ g₂)) +
            Additive.ofMul (χ (quotientSectionFactorSet hcent μ hμ1 hμ (↑g₁, ↑g₂))) := by
        rw [hκ_mul_left, MonoidHom.map_mul, MonoidHom.map_mul, ofMul_mul, ofMul_mul]; abel
      exact h1
    have hneg : (-((quotientSectionFactorSet hcent μ hμ1 hμ).map χ').toCocycles₂) (↑g₁, ↑g₂) =
        (-cs : Rep.ofMulDistribMulAction (G ⧸ N) M) := by
      change -(((quotientSectionFactorSet hcent μ hμ1 hμ).map χ').toCocycles₂ (↑g₁, ↑g₂)) = _
      rw [FactorSet.coe_toCocycles₂]; dsimp only; rw [FactorSet.map_apply]; rfl
    change A.ρ g₁ (f g₂) - f (g₁ * g₂) + f g₁ = (((quotientToInvariantsCoeffHom N htriv htrivQ).hom
      ((-((quotientSectionFactorSet hcent μ hμ1 hμ).map χ').toCocycles₂) (↑g₁, ↑g₂)) : _).val : A)
    rw [hneg]; change A.ρ g₁ (f g₂) - f (g₁ * g₂) + f g₁ = -cs; rw [hρ, hf12]; abel
  change -((quotientToInvariantsH2IsoOfTrivial N htriv htrivQ).inv.hom
    ((transgression A N).hom y)) = _
  rw [htrans, map_neg, neg_neg, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.hom_inv_id,
    ModuleCat.hom_id, LinearMap.id_apply]

/-- **Exactness of the central transgression–inflation sequence**:
`range (centralTransgression) = ker (inf)`. -/
theorem range_centralTransgression_eq_ker_inf {N : Subgroup G} [N.Normal]
    [MulDistribMulAction (G ⧸ N) M]
    (htriv : ∀ (g : G) (m : M), g • m = m) (htrivQ : ∀ (q : G ⧸ N) (m : M), q • m = m)
    (hcent : N ≤ Subgroup.center G) :
    LinearMap.range (centralTransgression htriv htrivQ hcent) =
      LinearMap.ker (groupCohomology.map (QuotientGroup.mk' N)
        (Rep.resOfMulDistribMulActionHom (QuotientGroup.mk' N)
          (fun _ _ ↦ by rw [htriv, htrivQ])) 2).hom := by
  let _ := resSubtypeIsTrivial N htriv
  let A := Rep.ofMulDistribMulAction G M
  let iso := quotientToInvariantsH2IsoOfTrivial N htriv htrivQ
  let e1 := centralH1ConjInvariantsAddEquiv htriv hcent
  have hcompat := quotientToInvariantsH2Iso_comp_HInfRes N htriv htrivQ
  refine SetLike.ext fun ξ ↦ ?_; rw [LinearMap.mem_range, LinearMap.mem_ker]
  have hinf : (groupCohomology.map (QuotientGroup.mk' N) (Rep.resOfMulDistribMulActionHom
      (QuotientGroup.mk' N) (fun _ _ ↦ by rw [htriv, htrivQ])) 2).hom ξ =
      (HInfRes A N 2).f.hom (iso.hom.hom ξ) := by
    rw [← hcompat, ModuleCat.hom_comp, LinearMap.comp_apply]
  have hmem := SetLike.ext_iff.mp
    (range_transgression_eq_ker_HInfRes_two_f A N).symm (iso.hom.hom ξ)
  have htg (χ : Additive (N →* M)) : centralTransgression htriv htrivQ hcent χ =
      -(iso.inv.hom ((transgression A N).hom (e1 χ))) := rfl
  constructor
  · rintro ⟨χ, rfl⟩
    have hrg : ∃ y, (transgression A N).hom y =
        iso.hom.hom (centralTransgression htriv htrivQ hcent χ) := ⟨e1 (-χ), by
      rw [e1.map_neg, LinearMap.map_neg, htg, iso.hom.hom.map_neg]
      congr 1; change (transgression A N).hom (e1 χ) =
        (iso.inv ≫ iso.hom).hom ((transgression A N).hom (e1 χ)); rw [Iso.inv_hom_id]; rfl⟩
    exact hinf ▸ LinearMap.mem_ker.mp (hmem.mpr hrg)
  · intro h0; obtain ⟨y, hy⟩ := hmem.mp (LinearMap.mem_ker.mpr (hinf ▸ h0))
    refine ⟨e1.symm (-y), ?_⟩
    rw [htg, e1.apply_symm_apply, LinearMap.map_neg,
      iso.inv.hom.map_neg, neg_neg, hy]
    change (iso.hom ≫ iso.inv).hom ξ = ξ; rw [Iso.hom_inv_id]; rfl

/-- **Injectivity of transgression for stem subgroups**: when `N ≤ center G ⊓ commutator G`,
`centralTransgression` is injective. -/
theorem centralTransgression_injective_of_le_commutator {N : Subgroup G} [N.Normal]
    [MulDistribMulAction (G ⧸ N) M]
    (htriv : ∀ (g : G) (m : M), g • m = m) (htrivQ : ∀ (q : G ⧸ N) (m : M), q • m = m)
    (hcent : N ≤ Subgroup.center G) (hstem : N ≤ commutator G) :
    Function.Injective (centralTransgression htriv htrivQ hcent) := by
  let _ := resSubtypeIsTrivial N htriv
  let _ := isTrivial_ofMulDistribMulAction htriv
  let A := Rep.ofMulDistribMulAction G M
  have hres0 : resToConjInvariants A N 1 = 0 := by
    refine ModuleCat.hom_ext (DFunLike.coe_injective (funext fun x ↦ ?_))
    induction x using H1_induction_on with | @h c =>
    change (resToConjInvariants A N 1).hom (H1π A c) = 0
    apply Subtype.ext; rw [coe_resToConjInvariants_apply, H1π_comp_map_apply]
    change H1π (Rep.res N.subtype A) _ = 0
    rw [← (H1IsoOfIsTrivial (Rep.res N.subtype A)).toLinearEquiv.injective.eq_iff, map_zero]
    refine AddMonoidHom.ext fun a ↦ ?_
    let φ : G →* Multiplicative A := ((H1IsoOfIsTrivial A).hom (H1π A c)).toMultiplicativeRight
    have hmem : (a.toMul : G) ∈ φ.ker :=
      (hstem.trans (Group.Abelianization.commutator_le_ker φ)) a.toMul.property
    rw [MonoidHom.mem_ker] at hmem
    change (H1IsoOfIsTrivial (Rep.res N.subtype A)).hom.hom (H1π (Rep.res N.subtype A) _) a = 0
    rw [H1IsoOfIsTrivial_H1π_apply_apply, TauCeti.groupCohomology.mapCocycles₁_apply]
    have hφ : c (a.toMul : G) = Multiplicative.toAdd (φ (a.toMul : G)) :=
      (H1IsoOfIsTrivial_H1π_apply_apply (A := A) c (Additive.ofMul (a.toMul : G))).symm
    change (𝟙 (Rep.res N.subtype A) : _ ⟶ _).hom (c (a.toMul : G)) = 0
    rw [Rep.hom_id, Representation.IntertwiningMap.id_apply, hφ, hmem, toAdd_one]
  have hmono : Mono (transgression A N) := (mono_transgression_iff A N).2 hres0
  have hinj_tg := (ModuleCat.mono_iff_injective (transgression A N)).1 hmono
  have hinj_inv : Function.Injective (quotientToInvariantsH2IsoOfTrivial N htriv htrivQ).inv.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  intro χ₁ χ₂ h
  exact (centralH1ConjInvariantsAddEquiv htriv hcent).injective (hinj_tg (hinj_inv (neg_inj.mp h)))

end StemCentralTransgression

section ExtensionTransgression

private noncomputable def extensionQuotientH2Iso {E Q M : Type} [Group E] [Group Q] [CommGroup M]
    [MulDistribMulAction Q M] (htrivQ : ∀ (q : Q) (m : M), q • m = m)
    {p : E →* Q} (hp : Function.Surjective p) :
    let _ := TauCeti.trivialMulDistribMulAction (E ⧸ p.ker) M
    H2 (Rep.ofMulDistribMulAction (E ⧸ p.ker) M) ≅ H2 (Rep.ofMulDistribMulAction Q M) :=
  let _ := TauCeti.trivialMulDistribMulAction (E ⧸ p.ker) M
  let eQ : E ⧸ p.ker ≃* Q := QuotientGroup.quotientKerEquivOfSurjective p hp
  let eLin : (Rep.ofMulDistribMulAction (E ⧸ p.ker) M).V ≃ₗ[ℤ]
      (Rep.ofMulDistribMulAction Q M).V := LinearEquiv.refl ℤ (Additive M)
  groupCohomology.mapIso eQ eLin (fun q ↦ LinearMap.ext fun m ↦ by
    let m' : Additive M := m
    change eLin ((Rep.ofMulDistribMulAction (E ⧸ p.ker) M).ρ q m') =
      (Rep.ofMulDistribMulAction Q M).ρ (eQ q) (eLin m')
    exact (congrArg Additive.ofMul (htrivQ (eQ q) (Additive.toMul m'))).symm) 2

/-- **Central transgression for a surjective central extension `p : E →* Q`**. -/
noncomputable def extensionTransgression {E Q M : Type} [Group E] [Group Q] [CommGroup M]
    [MulDistribMulAction E M] [MulDistribMulAction Q M]
    (htrivE : ∀ (e : E) (m : M), e • m = m) (htrivQ : ∀ (q : Q) (m : M), q • m = m)
    {p : E →* Q} (hp : p.IsCentralExtension) :
    Additive (p.ker →* M) →ₗ[ℤ] H2 (Rep.ofMulDistribMulAction Q M) :=
  let _ := TauCeti.trivialMulDistribMulAction (E ⧸ p.ker) M
  (extensionQuotientH2Iso htrivQ hp.surjective).hom.hom ∘ₗ
    centralTransgression htrivE (fun _ _ ↦ rfl) hp.ker_le_center

/-- **Exactness of the stem-central extension transgression–inflation sequence**
(`\eqref{Hochschild}`). -/
theorem range_extensionTransgression_eq_ker_map {E Q M : Type} [Group E] [Group Q] [CommGroup M]
    [MulDistribMulAction E M] [MulDistribMulAction Q M]
    (htrivE : ∀ (e : E) (m : M), e • m = m) (htrivQ : ∀ (q : Q) (m : M), q • m = m)
    {p : E →* Q} (hp : p.IsCentralExtension) :
    LinearMap.range (extensionTransgression htrivE htrivQ hp) =
      LinearMap.ker (groupCohomology.map p
        (Rep.resOfMulDistribMulActionHom p (fun _ _ ↦ by rw [htrivE, htrivQ])) 2).hom := by
  let _ := TauCeti.trivialMulDistribMulAction (E ⧸ p.ker) M
  let eQ : E ⧸ p.ker ≃* Q := QuotientGroup.quotientKerEquivOfSurjective p hp.surjective
  let iso := extensionQuotientH2Iso htrivQ hp.surjective
  let cHom : Rep.res eQ.symm.toMonoidHom (Rep.ofMulDistribMulAction (E ⧸ p.ker) M) ⟶
      Rep.ofMulDistribMulAction Q M :=
    Rep.resOfMulDistribMulActionHom eQ.symm.toMonoidHom (fun _ _ ↦ by rw [htrivQ]; rfl)
  have hiso : iso.hom = groupCohomology.map eQ.symm.toMonoidHom cHom 2 :=
    groupCohomology.map_congr (by ext; rfl) (by ext; rfl) 2
  have hcomp : (groupCohomology.map p
        (Rep.resOfMulDistribMulActionHom p (fun _ _ ↦ by rw [htrivE, htrivQ])) 2).hom ∘ₗ
        iso.hom.hom =
      (groupCohomology.map (QuotientGroup.mk' p.ker) (Rep.resOfMulDistribMulActionHom
        (QuotientGroup.mk' p.ker) (fun _ _ ↦ by rw [htrivE]; rfl)) 2).hom := by
    ext x; induction x using H2_induction_on with | @h z =>
    rw [LinearMap.comp_apply, hiso, H2π_comp_map_apply, H2π_comp_map_apply, H2π_comp_map_apply]
    congr 1; refine cocycles₂_ext fun e₁ e₂ ↦ ?_
    change z (eQ.symm (p e₁), eQ.symm (p e₂)) = z ((e₁ : E ⧸ p.ker), (e₂ : E ⧸ p.ker))
    have he (e : E) : eQ.symm (p e) = (e : E ⧸ p.ker) :=
      eQ.symm_apply_eq.mpr (QuotientGroup.kerLift_mk p e).symm
    rw [he e₁, he e₂]
  have hiso_inv (ξ) : iso.hom.hom (iso.inv.hom ξ) = ξ := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
      LinearMap.id_apply]
  refine SetLike.ext fun ξ ↦ ?_; rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨χ, rfl⟩
    change ((groupCohomology.map p _ 2).hom ∘ₗ iso.hom.hom)
      (centralTransgression _ _ hp.ker_le_center χ) = 0
    rw [hcomp, ← LinearMap.mem_ker,
      ← range_centralTransgression_eq_ker_inf htrivE (fun _ _ ↦ rfl) hp.ker_le_center]
    exact ⟨χ, rfl⟩
  · intro hξ
    have hmem : iso.inv.hom ξ ∈ LinearMap.ker (groupCohomology.map (QuotientGroup.mk' p.ker)
        (Rep.resOfMulDistribMulActionHom (QuotientGroup.mk' p.ker)
          (fun _ _ ↦ by rw [htrivE]; rfl)) 2).hom := by
      rw [LinearMap.mem_ker, ← hcomp, LinearMap.comp_apply, hiso_inv]; exact hξ
    rw [← range_centralTransgression_eq_ker_inf htrivE (fun _ _ ↦ rfl) hp.ker_le_center] at hmem
    obtain ⟨χ, hχ⟩ := hmem
    exact ⟨χ, by
      change iso.hom.hom (centralTransgression _ _ hp.ker_le_center χ) = ξ
      rw [hχ, hiso_inv]⟩

/-- Injectivity of `extensionTransgression` for a stem central extension `p : E →* Q`. -/
theorem extensionTransgression_injective_of_isStemExtension {E Q M : Type}
    [Group E] [Group Q] [CommGroup M] [MulDistribMulAction E M] [MulDistribMulAction Q M]
    (htrivE : ∀ (e : E) (m : M), e • m = m) (htrivQ : ∀ (q : Q) (m : M), q • m = m)
    {p : E →* Q} (hp : p.IsStemExtension) :
    Function.Injective (extensionTransgression htrivE htrivQ hp.isCentralExtension) := by
  let _ := TauCeti.trivialMulDistribMulAction (E ⧸ p.ker) M
  exact ((ModuleCat.mono_iff_injective (extensionQuotientH2Iso htrivQ hp.surjective).hom).1
    inferInstance).comp (centralTransgression_injective_of_le_commutator htrivE (fun _ _ ↦ rfl)
    hp.ker_le_center hp.ker_le_commutator)

end ExtensionTransgression

/-! ## 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses


private lemma dihedralFour_r2_mem_center :
    DihedralGroup.r (2 : ZMod 4) ∈ Subgroup.center (DihedralGroup 4) := by
  rw [Subgroup.mem_center_iff]; rintro (i | i) <;>
    simp only [DihedralGroup.r_mul_r, DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr]
  · rw [add_comm]
  · congr 1; fin_cases i <;> decide

private lemma dihedralFour_r2_sq : DihedralGroup.r (2 : ZMod 4) ^ (2 : ℕ) = 1 := by
  simp only [DihedralGroup.r_pow, Nat.cast_ofNat]; decide

private lemma dihedralFour_mem_zpowers_r2 (x : Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4))) :
    (x : DihedralGroup 4) = 1 ∨ (x : DihedralGroup 4) = DihedralGroup.r 2 := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.property; rw [← hk]
  rw [← zpow_mod_orderOf, orderOf_eq_prime dihedralFour_r2_sq (by decide)]
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h <;> [left; right] <;> simp [h]

/-- Concrete stem-central transgression witness on `DihedralGroup 4` (`D₈`) with stem subgroup
`⟨r 2⟩ ≤ Z(D₈) ∩ [D₈, D₈]` of order `2`. -/
theorem dihedralFour_stem_transgression_witness :
    let N : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.r 2)
    have hN : N.Normal := ⟨fun n hn g ↦ by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
      have hz := Subgroup.mem_center_iff.mp (Subgroup.zpow_mem (Subgroup.center _)
        dihedralFour_r2_mem_center k) g
      exact ⟨k, by change (DihedralGroup.r 2 : DihedralGroup 4) ^ k = g * _ * g⁻¹; rw [hz]; simp⟩⟩
    let _ := TauCeti.trivialMulDistribMulAction (DihedralGroup 4) (Multiplicative (ZMod 2))
    let _ := TauCeti.trivialMulDistribMulAction (DihedralGroup 4 ⧸ N) (Multiplicative (ZMod 2))
    N ≤ Subgroup.center (DihedralGroup 4) ∧ N ≤ commutator (DihedralGroup 4) ∧
      ∃ ξ : H2 (Rep.ofMulDistribMulAction (DihedralGroup 4 ⧸ N) (Multiplicative (ZMod 2))),
        ξ ≠ 0 ∧ (groupCohomology.map (QuotientGroup.mk' N)
          (Rep.resOfMulDistribMulActionHom (QuotientGroup.mk' N)
            (fun _ _ ↦ rfl)) 2).hom ξ = 0 := by
  intro N hN _ _
  have hcent : N ≤ Subgroup.center (DihedralGroup 4) :=
    Subgroup.zpowers_le.mpr dihedralFour_r2_mem_center
  have hcomm_r2 : ⁅(DihedralGroup.sr 0 : DihedralGroup 4), (DihedralGroup.r 1 : DihedralGroup 4)⁆ =
      DihedralGroup.r 2 := by rw [commutatorElement_def]; decide
  have hstem : N ≤ commutator (DihedralGroup 4) := Subgroup.zpowers_le.mpr
    (hcomm_r2 ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have h12 : (1 : DihedralGroup 4) ≠ DihedralGroup.r 2 := by decide
  let χ : N →* Multiplicative (ZMod 2) :=
    { toFun := fun x ↦ if x.val = DihedralGroup.r 2 then Multiplicative.ofAdd 1 else 1
      map_one' := by simp [h12]
      map_mul' := fun x y ↦ by
        rcases dihedralFour_mem_zpowers_r2 x with hx | hx <;>
          rcases dihedralFour_mem_zpowers_r2 y with hy | hy <;>
          simp only [Subgroup.coe_mul, hx, hy, mul_one, one_mul, h12, ↓reduceIte]
        · have hr22 : DihedralGroup.r (2 : ZMod 4) * DihedralGroup.r 2 = 1 := by
            simpa [sq] using dihedralFour_r2_sq
          have hm : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
            rw [← ofAdd_add]; decide
          simp [hr22, h12, hm] }
  have hχ_ne : χ ≠ 1 := fun h1 ↦ by
    have hev := DFunLike.congr_fun h1 ⟨DihedralGroup.r 2, Subgroup.mem_zpowers _⟩
    change (if DihedralGroup.r (2 : ZMod 4) = DihedralGroup.r 2 then
      Multiplicative.ofAdd (1 : ZMod 2) else 1) = 1 at hev
    simp only [↓reduceIte] at hev; revert hev; decide
  refine ⟨hcent, hstem, centralTransgression (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hcent
    (Additive.ofMul χ), fun h0 ↦ hχ_ne (Additive.ofMul.injective
      (centralTransgression_injective_of_le_commutator (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hcent hstem
        (h0.trans (map_zero _).symm))), ?_⟩
  rw [← LinearMap.mem_ker, ← range_centralTransgression_eq_ker_inf (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) hcent]; exact ⟨Additive.ofMul χ, rfl⟩

/-- Sharpness witness for `centralTransgression_injective_of_le_commutator`. -/
theorem abelian_non_stem_transgression_zero_witness :
    let G := Multiplicative (ZMod 2 × ZMod 2)
    let N : Subgroup G :=
      { carrier := {x : G | (Multiplicative.toAdd x).2 = 0}
        mul_mem' := fun {a b} ha hb ↦ by
          change (Multiplicative.toAdd (a * b)).2 = 0
          rw [toAdd_mul, Prod.snd_add, ha, hb, add_zero]
        one_mem' := rfl
        inv_mem' := fun {a} ha ↦ by
          change (Multiplicative.toAdd a⁻¹).2 = 0; rw [toAdd_inv, Prod.snd_neg, ha, neg_zero] }
    let _ := TauCeti.trivialMulDistribMulAction G (Multiplicative (ZMod 2))
    let _ := TauCeti.trivialMulDistribMulAction (G ⧸ N) (Multiplicative (ZMod 2))
    N ≤ Subgroup.center G ∧ ¬ N ≤ commutator G ∧
      ¬ Function.Injective (centralTransgression (G := G) (M := Multiplicative (ZMod 2))
        (N := N) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (le_top.trans_eq Subgroup.center_eq_top.symm)) := by
  intro G N _ _
  have hcent : N ≤ Subgroup.center G := le_top.trans_eq Subgroup.center_eq_top.symm
  have hnot_stem : ¬ N ≤ commutator G := fun hle ↦ by
    rw [commutator_eq_bot] at hle
    have h0 := congrArg (fun x : G ↦ x.toAdd.1) (Subgroup.mem_bot.mp
      (hle (show Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) ∈ N from rfl)))
    simp at h0
  refine ⟨hcent, hnot_stem, fun hinj ↦ ?_⟩
  let φ : G →* Multiplicative (ZMod 2) :=
    { toFun := fun x ↦ Multiplicative.ofAdd x.toAdd.1, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let χ : N →* Multiplicative (ZMod 2) := φ.comp N.subtype
  have hχ_ne : χ ≠ 1 := fun h1 ↦ by
    have hev := congrArg Multiplicative.toAdd
      (DFunLike.congr_fun h1 ⟨Multiplicative.ofAdd (1, 0), rfl⟩)
    simp [χ, φ] at hev
  let _ := isTrivial_ofMulDistribMulAction (G := G) (M := Multiplicative (ZMod 2)) (fun _ _ ↦ rfl)
  let _ := resSubtypeIsTrivial (G := G) (M := Multiplicative (ZMod 2)) N (fun _ _ ↦ rfl)
  let A := Rep.ofMulDistribMulAction G (Multiplicative (ZMod 2))
  let c : cocycles₁ A := centralCocycle₁ (H := G) (fun _ _ ↦ rfl) φ
  have hy : (resToConjInvariants A N 1).hom (H1π A c) =
      (centralH1ConjInvariantsAddEquiv (G := G) (M := Multiplicative (ZMod 2))
        (N := N) (fun _ _ ↦ rfl) hcent (Additive.ofMul χ)).val := by
    rw [coe_resToConjInvariants_apply, H1π_comp_map_apply]
    exact H1π_centralCocycle_eq (G := G) (M := Multiplicative (ZMod 2)) (fun _ _ ↦ rfl) hcent χ
  have hzero : centralTransgression (G := G) (M := Multiplicative (ZMod 2))
      (N := N) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hcent (Additive.ofMul χ) = 0 := by
    have hy' : centralH1ConjInvariantsAddEquiv (G := G) (M := Multiplicative (ZMod 2))
        (N := N) (fun _ _ ↦ rfl) hcent (Additive.ofMul χ) =
        (resToConjInvariants A N 1).hom (H1π A c) := Subtype.ext hy.symm
    change -((quotientToInvariantsH2IsoOfTrivial N (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).inv.hom
      ((transgression A N).hom (centralH1ConjInvariantsAddEquiv (G := G)
        (M := Multiplicative (ZMod 2)) (N := N) (fun _ _ ↦ rfl) hcent (Additive.ofMul χ)))) = 0
    have h0 := LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (resToConjInvariants_comp_transgression A N)) (H1π A c)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h0
    rw [hy', h0, map_zero, neg_zero]
  exact hχ_ne (Additive.ofMul.injective (hinj (hzero.trans (map_zero _).symm)))

end Witnesses
end groupCohomology
