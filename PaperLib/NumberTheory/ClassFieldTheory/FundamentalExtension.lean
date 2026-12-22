module

public import PaperLib.NumberTheory.ClassFieldTheory.ColumnSum
public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.GroupTheory.GroupExtension.Restriction

import TauCeti.Algebra.Module.CharacterModule
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.GroupExtension.Splitting
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Fundamental Weil Extensions and Reciprocity in Class Formations

This module constructs and characterizes fundamental Weil extensions of finite normal layers in
class formations, develops group-theoretic transfer on finite-quotient abelian-kernel extensions,
establishes the Weil transfer and reciprocity isomorphisms `Abelianization E ≃* M_F` lifting the
Artin map, proves the commutator–norm-kernel identity and abelianization exact sequence, proves the
splitting criterion `Nonempty S.Splitting ↔ L.degree = 1 ↔ L.top = L.ground`, and exhibits
domain-authentic `[Nontrivial]` witnesses at the real archimedean place of `ℚ`.

## Main declarations

* `TauCeti.ClassFieldTheory.exists_eq_inl_mul_of_rightHom_eq`, `extensionTransfer`,
  `extensionTransfer_restrict_conj`: left-kernel decomposition in group extensions, transfer
  `E →* M` on finite-quotient abelian-kernel extensions, and conjugation equivariance on normal
  subgroups.
* `TauCeti.ClassFieldTheory.ClassFormation.IsWeilExtension`, `fundamentalWeilExtension`,
  `isWeilExtension_subgroupRestriction`, `extensionTransfer_subgroupRestriction_coe`.
* `TauCeti.ClassFieldTheory.ClassFormation.IsWeilExtension.weilTransferEquiv`,
  `weilReciprocityEquiv`, `inl_mem_commutator_iff`, `exact_quotientKerNorm_abelianization`,
  `nonempty_splitting_iff_degree_eq_one`, `nonempty_splitting_iff_top_eq_ground`.
* `TauCeti.ClassFieldTheory.nonempty_splitting_trivialRealWeilExtension`,
  `not_nonempty_splitting_quadraticRealWeilExtension`, `not_isWeilExtension_trivialQuadraticReal`.
-/

public section
noncomputable section

open CategoryTheory MonoidalCategory Rep NumberField

namespace TauCeti.ClassFieldTheory

/-- If two elements of a group extension `1 → N → E → Γ → 1` have the same image under
`S.rightHom`, they differ on the left by an element of the kernel `N`. -/
theorem exists_eq_inl_mul_of_rightHom_eq {N E Γ : Type*} [Group N] [Group E] [Group Γ]
    (S : GroupExtension N E Γ) {e c : E} (h : S.rightHom e = S.rightHom c) :
    ∃ m : N, e = S.inl m * c := by
  obtain ⟨m, hm⟩ : e * c⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  exact ⟨m, by rw [hm, inv_mul_cancel_right]⟩

section GenTransfer

variable {Γ M E : Type} [Group Γ] [Group E]

private def extensionKerEquiv [Group M] (S : GroupExtension M E Γ) : S.inl.range ≃* M :=
  (MonoidHom.ofInjective S.inl_injective).symm

private theorem inl_extensionKerEquiv [Group M] (S : GroupExtension M E Γ) (x : S.inl.range) :
    S.inl (extensionKerEquiv S x) = x := MonoidHom.apply_ofInjective_symm S.inl_injective x

/-- Any section `σ` of `S : GroupExtension M E Γ` induces a bijection `Γ → E ⧸ S.inl.range`. -/
theorem bijective_mk_section [Group M] (S : GroupExtension M E Γ) (σ : S.Section) :
    Function.Bijective (fun g : Γ ↦ (σ g : E ⧸ S.inl.range)) := by
  refine ⟨fun g₁ g₂ h ↦ ?_, fun q ↦ ?_⟩
  · have hmem : (σ g₁)⁻¹ * σ g₂ ∈ S.inl.range := QuotientGroup.eq.mp h
    rwa [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
      σ.rightHom_section, σ.rightHom_section, inv_mul_eq_one] at hmem
  · obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨S.rightHom e, QuotientGroup.eq.mpr ?_⟩
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
      σ.rightHom_section, inv_mul_cancel]

/-- For a group extension `1 → M → E → Γ → 1` with finite `Γ`, `S.inl.range` has finite index. -/
instance instFiniteIndexRangeInl [Finite Γ] [Group M] (S : GroupExtension M E Γ) :
    S.inl.range.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ S.inl.range
  (Finite.of_equiv _ S.quotientRangeInlEquivRight.symm.toEquiv)

/-- Group-theoretic transfer `Ver_E : E →* M` associated to `S.inl.range ≤ E` and `S.inl⁻¹`. -/
def extensionTransfer [Fintype Γ] [CommGroup M] (S : GroupExtension M E Γ) : E →* M :=
  MonoidHom.transfer (extensionKerEquiv S).toMonoidHom

/-- Unfolded formula for `extensionTransfer`. -/
theorem extensionTransfer_def [Fintype Γ] [CommGroup M] (S : GroupExtension M E Γ) :
    extensionTransfer S =
      MonoidHom.transfer (MonoidHom.ofInjective S.inl_injective).symm.toMonoidHom := (rfl)

/-- On kernel elements `S.inl m`, `extensionTransfer S` evaluates to `∏ g : Γ, g • m`. -/
theorem extensionTransfer_inl [Fintype Γ] [CommGroup M] [MulDistribMulAction Γ M]
    (S : GroupExtension M E Γ) (hact : GroupExtension.InducesAction S) (m : M) :
    extensionTransfer S (S.inl m) = ∏ g : Γ, g • m := by
  let σ := TauCeti.GroupExtension.normalizeSection S.surjInvRightHom
  have hact' := (GroupExtension.inducesAction_iff (S := S)).mp hact
  have hπ (g : Γ) : (σ g : E ⧸ S.inl.range) = ((S.inl m * σ g : E) : E ⧸ S.inl.range) := by
    rw [QuotientGroup.eq]; refine ⟨g⁻¹ • m, ?_⟩
    have hconj := S.inl_conjAct_comm (e := (σ g)⁻¹) (n := m)
    rw [hact' (σ g)⁻¹ m, map_inv, σ.rightHom_section] at hconj; simpa [mul_assoc] using hconj
  rw [extensionTransfer, MonoidHom.transfer_eq_prod_of_bijective _ (fun g ↦ σ g)
    (bijective_mk_section S σ) (S.inl m) id hπ]
  refine Fintype.prod_equiv (Equiv.inv Γ) _ _ fun g ↦ S.inl_injective ?_
  rw [MulEquiv.coe_toMonoidHom, inl_extensionKerEquiv]
  have hconj := S.inl_conjAct_comm (e := (σ g)⁻¹) (n := m)
  rw [hact' (σ g)⁻¹ m, map_inv, σ.rightHom_section] at hconj
  simpa [Equiv.inv_apply, mul_assoc] using hconj.symm

/-- On a normalized section `σ g`, `extensionTransfer S` equals the factor-set column product. -/
theorem extensionTransfer_section [Fintype Γ] [CommGroup M] [MulDistribMulAction Γ M]
    (S : GroupExtension M E Γ) (hact : GroupExtension.InducesAction S)
    (σ : S.Section) (hσ : σ 1 = 1) (g : Γ) :
    extensionTransfer S (σ g) = ∏ γ : Γ, TauCeti.GroupExtension.factorSet σ hσ hact (γ, g) := by
  have hb := bijective_mk_section S σ
  have hbij : Function.Bijective (fun γ : Γ ↦ ((σ γ)⁻¹ : E ⧸ S.inl.range)) :=
    ⟨fun _ _ h ↦ hb.1 (by simpa [QuotientGroup.mk_inv] using congrArg Inv.inv h), fun q ↦
      let ⟨γ, hγ⟩ := hb.2 q⁻¹; ⟨γ, by simpa [QuotientGroup.mk_inv] using congrArg Inv.inv hγ⟩⟩
  have hπ (γ : Γ) : (((σ (γ * g⁻¹))⁻¹ : E) : E ⧸ S.inl.range) =
      ((σ g * (σ γ)⁻¹ : E) : E ⧸ S.inl.range) := by
    rw [QuotientGroup.eq]
    have hsec := TauCeti.GroupExtension.inl_factorSet σ hσ hact (γ * g⁻¹) g
    rw [inv_mul_cancel_right] at hsec
    exact ⟨TauCeti.GroupExtension.factorSet σ hσ hact (γ * g⁻¹, g), by rw [hsec]; group⟩
  rw [extensionTransfer, MonoidHom.transfer_eq_prod_of_bijective _ (fun γ ↦ (σ γ)⁻¹) hbij (σ g)
    (fun γ ↦ γ * g⁻¹) hπ]
  refine (Fintype.prod_equiv (Equiv.mulRight g) _ _ fun γ ↦ S.inl_injective ?_).symm
  rw [MulEquiv.coe_toMonoidHom, inl_extensionKerEquiv,
    TauCeti.GroupExtension.inl_factorSet σ hσ hact]
  change σ γ * σ g * (σ (γ * g))⁻¹ = ((σ ((γ * g) * g⁻¹))⁻¹)⁻¹ * (σ g * (σ (γ * g))⁻¹)
  simp [mul_assoc]

/-- Conjugation equivariance of `extensionTransfer` on a finite normal subgroup `N ◁ Γ`. -/
theorem extensionTransfer_restrict_conj [CommGroup M] [MulDistribMulAction Γ M]
    (S : GroupExtension M E Γ) (hact : GroupExtension.InducesAction S)
    (N : Subgroup Γ) [N.Normal] [Fintype N] (w : E) (x : N.comap S.rightHom) :
    extensionTransfer (S.restrict N) (MulAut.conjNormal w x) =
      S.rightHom w • extensionTransfer (S.restrict N) x := by
  have hact' := (GroupExtension.inducesAction_iff (S := S)).mp hact
  let e : N.comap S.rightHom ≃* N.comap S.rightHom := MulAut.conjNormal w
  have he : (S.restrict N).inl.range.map (e : N.comap S.rightHom →* N.comap S.rightHom) =
      (S.restrict N).inl.range := by
    ext y; rw [Subgroup.mem_map]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩; refine ⟨S.rightHom w • m, Subtype.ext ?_⟩
      have hc := S.inl_conjAct_comm (e := w) (n := m); rw [hact' w m] at hc
      simpa only [MonoidHom.coe_ofClass, e, MulAut.conjNormal_apply, GroupExtension.restrict_inl]
        using hc
    · rintro ⟨m, rfl⟩; refine ⟨(S.restrict N).inl ((S.rightHom w)⁻¹ • m), ⟨_, rfl⟩, Subtype.ext ?_⟩
      have hc := S.inl_conjAct_comm (e := w) (n := (S.rightHom w)⁻¹ • m)
      rw [hact' w, smul_inv_smul] at hc
      simpa only [MonoidHom.coe_ofClass, e, MulAut.conjNormal_apply, GroupExtension.restrict_inl]
        using hc.symm
  let smulHom : M →* M := (MulDistribMulAction.toMulAut Γ M (S.rightHom w)).toMonoidHom
  have hcomp := congrArg (fun f : N.comap S.rightHom →* M ↦ f x)
    (MonoidHom.transfer_comp (extensionKerEquiv (S.restrict N)).toMonoidHom smulHom).symm
  change smulHom (extensionTransfer (S.restrict N) x) =
    MonoidHom.transfer (smulHom.comp (extensionKerEquiv (S.restrict N)).toMonoidHom) x at hcomp
  rw [show S.rightHom w • extensionTransfer (S.restrict N) x =
      smulHom (extensionTransfer (S.restrict N) x) from rfl, hcomp]
  exact MonoidHom.transfer_apply_of_mulEquiv
    (smulHom.comp (extensionKerEquiv (S.restrict N)).toMonoidHom) e he
    (extensionKerEquiv (S.restrict N)).toMonoidHom (fun h ↦ S.inl_injective <| by
      let h' : (S.restrict N).inl.range := ⟨e h, he.le (Subgroup.mem_map_of_mem _ h.property)⟩
      have hinl1 := (S.restrict_inl N _).symm.trans
        (congrArg Subtype.val (inl_extensionKerEquiv (S.restrict N) h'))
      have hinl2 := (S.restrict_inl N _).symm.trans
        (congrArg Subtype.val (inl_extensionKerEquiv (S.restrict N) h))
      change S.inl (extensionKerEquiv (S.restrict N) h') =
        S.inl (S.rightHom w • extensionKerEquiv (S.restrict N) h)
      rw [hinl1, ← hact' w, GroupExtension.inl_conjAct_comm, hinl2]; rfl) x

end GenTransfer

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G}

namespace NormalLayer

variable (L : NormalLayer G) (F)

/-- Canonical `L.Gal`-action by group automorphisms on `Multiplicative (F.level L.top)`. -/
@[instance_reducible]
def multiplicativeLevelTopAction : MulDistribMulAction L.Gal (Multiplicative (F.level L.top)) where
  smul γ m := Multiplicative.ofAdd ((L.rep F).ρ γ m.toAdd)
  one_smul m := by change Multiplicative.ofAdd ((L.rep F).ρ 1 m.toAdd) = m; simp
  mul_smul γ δ m := by
    change Multiplicative.ofAdd ((L.rep F).ρ (γ * δ) m.toAdd) =
      Multiplicative.ofAdd ((L.rep F).ρ γ ((L.rep F).ρ δ m.toAdd)); simp
  smul_mul γ m₁ m₂ := by
    change Multiplicative.ofAdd ((L.rep F).ρ γ (m₁.toAdd + m₂.toAdd)) =
      Multiplicative.ofAdd ((L.rep F).ρ γ m₁.toAdd + (L.rep F).ρ γ m₂.toAdd); simp
  smul_one γ := by change Multiplicative.ofAdd ((L.rep F).ρ γ 0) = 1; simp

attribute [local instance] multiplicativeLevelTopAction

/-- Evaluating the `L.Gal`-action on `Multiplicative (F.level L.top)` additively agrees with
`(L.rep F).ρ`. -/
@[simp, grind =] theorem toAdd_gal_smul (γ : L.Gal) (m : Multiplicative (F.level L.top)) :
    (dsimp% only ((γ • m).toAdd)) = (L.rep F).ρ γ m.toAdd := (rfl)

/-- Isomorphism `Rep.ofMulDistribMulAction L.Gal (Multiplicative (F.level L.top)) ≅ L.rep F`. -/
def multiplicativeLevelTopRepIso :
    Rep.ofMulDistribMulAction L.Gal (Multiplicative (F.level L.top)) ≅ L.rep F :=
  Rep.mkIso (Representation.Equiv.mk
    (ρ := (Rep.ofMulDistribMulAction L.Gal (Multiplicative (F.level L.top))).ρ)
    (σ := (L.rep F).ρ)
    (AddEquiv.additiveMultiplicative (F.level L.top)).toIntLinearEquiv
    fun g ↦ LinearMap.ext fun x ↦ L.toAdd_gal_smul F g x.toMul)

/-- Unfolded formula for `multiplicativeLevelTopRepIso`. -/
theorem multiplicativeLevelTopRepIso_def : L.multiplicativeLevelTopRepIso F =
    Rep.mkIso (Representation.Equiv.mk
      (ρ := (Rep.ofMulDistribMulAction L.Gal (Multiplicative (F.level L.top))).ρ)
      (σ := (L.rep F).ρ)
      (AddEquiv.additiveMultiplicative (F.level L.top)).toIntLinearEquiv
      fun g ↦ LinearMap.ext fun x ↦ L.toAdd_gal_smul F g x.toMul) := (rfl)

/-- Isomorphism on `H²` induced by `multiplicativeLevelTopRepIso`. -/
def multiplicativeLevelTopH2Iso :
    groupCohomology.H2 (Rep.ofMulDistribMulAction L.Gal (Multiplicative (F.level L.top))) ≅
      L.H F 2 := (groupCohomology.functor ℤ L.Gal 2).mapIso (L.multiplicativeLevelTopRepIso F)

/-- Unfolded formula for `multiplicativeLevelTopH2Iso`. -/
theorem multiplicativeLevelTopH2Iso_def : L.multiplicativeLevelTopH2Iso F =
    (groupCohomology.functor ℤ L.Gal 2).mapIso (L.multiplicativeLevelTopRepIso F) := (rfl)

/-- Viewing a factor set on `L.Gal` additively gives a `2`-cocycle in `L.rep F`. -/
theorem factorSet_toAdd_mem_cocycles₂
    (α : TauCeti.FactorSet L.Gal (Multiplicative (F.level L.top))) :
    (fun p ↦ (α p).toAdd) ∈ groupCohomology.cocycles₂ (L.rep F) := by
  rw [groupCohomology.mem_cocycles₂_def]; intro g h j
  have hadd := congrArg Multiplicative.toAdd (α.isMulCocycle₂ g h j)
  rw [toAdd_mul, toAdd_mul, L.toAdd_gal_smul F] at hadd
  change (L.rep F).ρ g (α (h, j)).toAdd - (α (g * h, j)).toAdd + (α (g, h * j)).toAdd -
      (α (g, h)).toAdd = 0
  linear_combination (norm := abel) hadd.symm

/-- Multiplicative factor set on `L.Gal` bundled as a `2`-cocycle in `L.rep F`. -/
def factorSetToLayerCocycle (α : TauCeti.FactorSet L.Gal (Multiplicative (F.level L.top))) :
    groupCohomology.cocycles₂ (L.rep F) :=
  ⟨fun p ↦ (α p).toAdd, L.factorSet_toAdd_mem_cocycles₂ F α⟩

/-- Unfolded subtype formula for `factorSetToLayerCocycle`. -/
theorem factorSetToLayerCocycle_def (α : TauCeti.FactorSet L.Gal (Multiplicative (F.level L.top))) :
    L.factorSetToLayerCocycle F α = ⟨_, L.factorSet_toAdd_mem_cocycles₂ F α⟩ := (rfl)

/-- Pointwise evaluation of `factorSetToLayerCocycle` returns `(α p).toAdd`. -/
@[simp, grind =] theorem factorSetToLayerCocycle_apply
    (α : TauCeti.FactorSet L.Gal (Multiplicative (F.level L.top))) (p : L.Gal × L.Gal) :
    L.factorSetToLayerCocycle F α p = (α p).toAdd := (rfl)

/-- Under `multiplicativeLevelTopH2Iso`, the cohomology class of a factor set `α` maps to the
`H2π` class of `factorSetToLayerCocycle F α`. -/
@[simp, grind =] theorem multiplicativeLevelTopH2Iso_hom_cohomologyClass
    (α : TauCeti.FactorSet L.Gal (Multiplicative (F.level L.top))) :
    (dsimp% only ((L.multiplicativeLevelTopH2Iso F).hom α.cohomologyClass)) =
      groupCohomology.H2π (L.rep F) (L.factorSetToLayerCocycle F α) := by
  rw [multiplicativeLevelTopH2Iso, Functor.mapIso_hom, groupCohomology.functor_map,
    TauCeti.FactorSet.cohomologyClass_def, ← ModuleCat.comp_apply, groupCohomology.H2π_comp_map,
    ModuleCat.comp_apply]
  congr 1; exact groupCohomology.cocycles₂_ext fun p₁ p₂ ↦ by
    rw [TauCeti.groupCohomology.mapCocycles₂_apply]; simp [multiplicativeLevelTopRepIso]; rfl

end NormalLayer

namespace ClassFormation

attribute [local instance] NormalLayer.multiplicativeLevelTopAction

private theorem char_eq_zero_of_mem_ker_norm (cf : ClassFormation F) (L : NormalLayer G)
    (χ₀ : L.rep F ⟶ Rep.trivial ℤ L.Gal (AddCircle (1 : ℚ)))
    (hkill : groupCohomology.map (MonoidHom.id L.Gal) χ₀ 2 (cf.fundamentalClass L) = 0)
    {x : F.level L.top} (hx : L.norm F x = 0) : χ₀.hom x = 0 := by
  have hxker : x ∈ LinearMap.ker (L.rep F).ρ.norm := LinearMap.mem_ker.mpr <| Subtype.ext <| by
    have hcoe : ((L.norm F x : F.level L.ground) : F.toRep.V) = ((L.rep F).ρ.norm x : F.toRep.V) :=
      by rw [L.norm_apply_coe F x, Representation.norm, LinearMap.sum_apply]; simp
    exact hcoe.symm.trans (by simp [hx])
  let cls : L.TateH F (-3 + 2) := TauCeti.TateCohomology.HNegOneπ (L.rep F) ⟨x, hxker⟩
  obtain ⟨w, hw⟩ := (cf.tateIso L (-3)).surjective cls
  rw [cf.tateIso_apply, cf.cupFundamentalClass_apply, cupClass_apply] at hw
  let Q := Rep.trivial ℤ L.Gal (AddCircle (1 : ℚ))
  have hmap : (tateCohomologyFunctor (-3 + 2)).map χ₀ cls = 0 := by
    have hsq : (λ_ (L.rep F)).hom ≫ χ₀ =
        MonoidalCategory.whiskerLeft (Rep.trivial ℤ L.Gal ℤ) χ₀ ≫ (λ_ Q).hom :=
      (MonoidalCategory.leftUnitor_naturality χ₀).symm
    have hnat : (tateCohomologyFunctor (-3 + 2)).map (λ_ (L.rep F)).hom ≫
        (tateCohomologyFunctor (-3 + 2)).map χ₀ = (tateCohomologyFunctor (-3 + 2)).map
          (MonoidalCategory.whiskerLeft (Rep.trivial ℤ L.Gal ℤ) χ₀) ≫
          (tateCohomologyFunctor (-3 + 2)).map (λ_ Q).hom := by
      rw [← Functor.map_comp, ← Functor.map_comp, hsq]
    have hstep := ConcreteCategory.congr_hom hnat
      (TauCeti.TateCohomology.cup (Rep.trivial ℤ L.Gal ℤ) (L.rep F) (-3) 2 (-3 + 2) rfl w
        ((L.tateHIsoH F 2).inv (cf.fundamentalClass L)))
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hw,
      ← TauCeti.TateCohomology.cup_map_right χ₀ (-3) 2 (-3 + 2) rfl] at hstep
    have hkill_tate : (tateCohomologyFunctor 2).map χ₀
        ((L.tateHIsoH F 2).inv (cf.fundamentalClass L)) = 0 := by
      apply (ModuleCat.mono_iff_injective
        ((_root_.TateCohomology.isoGroupCohomology 2).hom.app Q)).mp inferInstance
      have hiso := ConcreteCategory.congr_hom
        ((_root_.TateCohomology.isoGroupCohomology 2).hom.naturality χ₀)
        (((L.tateHIsoH F 2).inv (cf.fundamentalClass L) : L.TateH F 2))
      simp only [ModuleCat.comp_apply, Nat.cast_ofNat] at hiso
      have hid := ((_root_.TateCohomology.isoGroupCohomology 2).app (L.rep F)).inv_hom_id_apply
        (cf.fundamentalClass L)
      change ((_root_.TateCohomology.isoGroupCohomology 2).hom.app (Rep.trivial ℤ L.Gal _))
          ((tateCohomologyFunctor 2).map χ₀ ((L.tateHIsoH F 2).inv (cf.fundamentalClass L))) = _
      rw [hiso]; erw [L.tateHIsoH_def F 2, hid]; rw [map_zero]; exact hkill
    rw [hkill_tate, map_zero, map_zero] at hstep; exact hstep
  have hφ : (L.rep F).ρ.IsIntertwiningMap
      (Q.ρ.comp ((MulEquiv.refl L.Gal : L.Gal ≃* L.Gal) : L.Gal →* L.Gal)) χ₀.hom.toLinearMap :=
    ⟨fun g v ↦ Rep.hom_comm_apply χ₀ g v⟩
  have hmap_eq : (tateCohomologyFunctor (-1)).map χ₀ = TauCeti.TateCohomology.map hφ (-1) := by
    rw [TauCeti.TateCohomology.map_refl hφ (-1)]; congr 1
  have hπ : TauCeti.TateCohomology.HNegOneπ Q
      (TauCeti.TateCohomology.mapKerNorm hφ ⟨x, hxker⟩) = 0 := by
    have := (TauCeti.TateCohomology.HNegOneπ_comp_map_apply hφ ⟨x, hxker⟩).symm
    rw [← hmap_eq] at this; exact this.trans hmap
  have hmem : (TauCeti.TateCohomology.mapKerNorm hφ ⟨x, hxker⟩ : Q.V) ∈
      Representation.Coinvariants.ker Q.ρ :=
    (TauCeti.TateCohomology.HNegOneπ_eq_zero_iff _).mp hπ
  have htriv : Representation.Coinvariants.ker Q.ρ = ⊥ := by
    rw [eq_bot_iff]; intro z hz
    exact Submodule.span_induction (p := fun y _ ↦ y ∈ (⊥ : Submodule ℤ Q.V))
      (fun _ hy ↦ by obtain ⟨⟨_, _⟩, rfl⟩ := hy; simp [Q]) (Submodule.zero_mem ⊥)
      (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun r _ _ ha ↦ Submodule.smul_mem ⊥ r ha) hz
  rwa [htriv, Submodule.mem_bot, TauCeti.TateCohomology.mapKerNorm_apply_coe] at hmem

/-- A group extension `1 → M_L → E → L.Gal → 1` is a **Weil extension** for `L` if it induces
the `L.Gal`-action and its normalized factor sets represent `cf.fundamentalClass L`. -/
def IsWeilExtension (cf : ClassFormation F) (L : NormalLayer G) {E : Type} [Group E]
    (S : GroupExtension (Multiplicative (F.level L.top)) E L.Gal) : Prop :=
  ∃ hact : GroupExtension.InducesAction S, ∀ (σ : S.Section) (hσ : σ 1 = 1),
    (L.multiplicativeLevelTopH2Iso F).hom
      (TauCeti.GroupExtension.factorSet σ hσ hact).cohomologyClass = cf.fundamentalClass L

/-- Unfolded formula for `IsWeilExtension`. -/
theorem isWeilExtension_def (cf : ClassFormation F) (L : NormalLayer G) {E : Type} [Group E]
    (S : GroupExtension (Multiplicative (F.level L.top)) E L.Gal) :
    cf.IsWeilExtension L S = ∃ hact : GroupExtension.InducesAction S,
      ∀ (σ : S.Section) (hσ : σ 1 = 1), (L.multiplicativeLevelTopH2Iso F).hom
        (TauCeti.GroupExtension.factorSet σ hσ hact).cohomologyClass = cf.fundamentalClass L :=
  (rfl)

/-- Conjugation in a Weil extension induces the canonical `L.Gal`-action. -/
theorem IsWeilExtension.inducesAction {cf : ClassFormation F} {L : NormalLayer G} {E : Type}
    [Group E] {S : GroupExtension (Multiplicative (F.level L.top)) E L.Gal}
    (hS : cf.IsWeilExtension L S) : GroupExtension.InducesAction S :=
  let ⟨hact, _⟩ := hS; hact

/-- Every normalized section of a Weil extension has class `cf.fundamentalClass L`. -/
theorem IsWeilExtension.cohomologyClass_eq {cf : ClassFormation F} {L : NormalLayer G} {E : Type}
    [Group E] {S : GroupExtension (Multiplicative (F.level L.top)) E L.Gal}
    (hS : cf.IsWeilExtension L S) (σ : S.Section) (hσ : σ 1 = 1) :
    (L.multiplicativeLevelTopH2Iso F).hom
      (TauCeti.GroupExtension.factorSet σ hσ hS.inducesAction).cohomologyClass =
      cf.fundamentalClass L := let ⟨_, hcls⟩ := hS; hcls σ hσ

/-- Constructor for `IsWeilExtension` from an induced-action witness and the section-class law. -/
theorem IsWeilExtension.mk {cf : ClassFormation F} {L : NormalLayer G} {E : Type} [Group E]
    {S : GroupExtension (Multiplicative (F.level L.top)) E L.Gal}
    (hact : GroupExtension.InducesAction S) (hcls : ∀ (σ : S.Section) (hσ : σ 1 = 1),
      (L.multiplicativeLevelTopH2Iso F).hom
        (TauCeti.GroupExtension.factorSet σ hσ hact).cohomologyClass = cf.fundamentalClass L) :
    cf.IsWeilExtension L S := ⟨hact, hcls⟩

/-- Characterization of `IsWeilExtension` via a single normalized section. -/
theorem isWeilExtension_iff (cf : ClassFormation F) (L : NormalLayer G) {E : Type} [Group E]
    (S : GroupExtension (Multiplicative (F.level L.top)) E L.Gal) :
    cf.IsWeilExtension L S ↔ ∃ hact : GroupExtension.InducesAction S,
      ∃ (σ : S.Section) (hσ : σ 1 = 1), (L.multiplicativeLevelTopH2Iso F).hom
        (TauCeti.GroupExtension.factorSet σ hσ hact).cohomologyClass = cf.fundamentalClass L :=
  ⟨fun h ↦ ⟨h.inducesAction, TauCeti.GroupExtension.normalizeSection S.surjInvRightHom,
    TauCeti.GroupExtension.normalizeSection_one _, h.cohomologyClass_eq _ _⟩,
   fun ⟨hact, σ₀, hσ₀, hcls⟩ ↦ .mk hact fun σ hσ ↦ by
    rw [TauCeti.GroupExtension.cohomologyClass_factorSet_eq σ σ₀ hσ hσ₀ hact, hcls]⟩

/-- Chosen factor set on `L.Gal` representing `cf.fundamentalClass L`. -/
def fundamentalWeilFactorSet (cf : ClassFormation F) (L : NormalLayer G) :
    TauCeti.FactorSet L.Gal (Multiplicative (F.level L.top)) :=
  (TauCeti.FactorSet.exists_cohomologyClass_eq
    ((L.multiplicativeLevelTopH2Iso F).inv (cf.fundamentalClass L))).choose

/-- Unfolded formula for `fundamentalWeilFactorSet`. -/
theorem fundamentalWeilFactorSet_def (cf : ClassFormation F) (L : NormalLayer G) :
    cf.fundamentalWeilFactorSet L = (TauCeti.FactorSet.exists_cohomologyClass_eq
      ((L.multiplicativeLevelTopH2Iso F).inv (cf.fundamentalClass L))).choose := (rfl)

/-- The cohomology class of `cf.fundamentalWeilFactorSet L` maps to `cf.fundamentalClass L`. -/
@[grind =]
theorem cohomologyClass_fundamentalWeilFactorSet (cf : ClassFormation F) (L : NormalLayer G) :
    (L.multiplicativeLevelTopH2Iso F).hom (cf.fundamentalWeilFactorSet L).cohomologyClass =
      cf.fundamentalClass L := by
  have h := (TauCeti.FactorSet.exists_cohomologyClass_eq
    ((L.multiplicativeLevelTopH2Iso F).inv (cf.fundamentalClass L))).choose_spec
  rw [fundamentalWeilFactorSet, h, Iso.inv_hom_id_apply]

/-- The additive `2`-cocycle of `cf.fundamentalWeilFactorSet L` represents
`cf.fundamentalClass L` in `H²(L.Gal, F.level L.top)`. -/
@[simp, grind =]
theorem H2π_factorSetToLayerCocycle_fundamentalWeilFactorSet (cf : ClassFormation F)
    (L : NormalLayer G) :
    groupCohomology.H2π (L.rep F) (L.factorSetToLayerCocycle F (cf.fundamentalWeilFactorSet L)) =
      cf.fundamentalClass L := by
  rw [← L.multiplicativeLevelTopH2Iso_hom_cohomologyClass F,
    cf.cohomologyClass_fundamentalWeilFactorSet L]

/-- Underlying group of the canonical **fundamental Weil group** of `L`. -/
abbrev FundamentalWeilGroup (cf : ClassFormation F) (L : NormalLayer G) : Type :=
  (cf.fundamentalWeilFactorSet L).Extension

/-- Canonical **fundamental Weil extension** `1 → M_L → W_L → L.Gal → 1` of a normal layer `L`. -/
abbrev fundamentalWeilExtension (cf : ClassFormation F) (L : NormalLayer G) :
    GroupExtension (Multiplicative (F.level L.top)) (cf.FundamentalWeilGroup L) L.Gal :=
  (cf.fundamentalWeilFactorSet L).groupExtension

/-- Unfolded formula for `fundamentalWeilExtension`. -/
theorem fundamentalWeilExtension_def (cf : ClassFormation F) (L : NormalLayer G) :
    cf.fundamentalWeilExtension L = (cf.fundamentalWeilFactorSet L).groupExtension := (rfl)

/-- The canonical factor-set extension `cf.fundamentalWeilExtension L` is a Weil extension. -/
theorem isWeilExtension_fundamentalWeilExtension (cf : ClassFormation F) (L : NormalLayer G) :
    cf.IsWeilExtension L (cf.fundamentalWeilExtension L) :=
  (cf.isWeilExtension_iff L _).mpr ⟨TauCeti.FactorSet.inducesAction_groupExtension _,
    (cf.fundamentalWeilFactorSet L).canonicalSection,
    (cf.fundamentalWeilFactorSet L).canonicalSection_one, by
      rw [TauCeti.GroupExtension.factorSet_canonicalSection,
        cf.cohomologyClass_fundamentalWeilFactorSet L]⟩

/-- Relabelling of the top-level kernel across `(L.subgroupLayer H).top = L.top`. -/
def subgroupRestrictionKernelEquiv (F : Formation G) (L : NormalLayer G) (H : Subgroup L.Gal) :
    Multiplicative (F.level (L.subgroupLayer H).top) ≃* Multiplicative (F.level L.top) :=
  (LinearEquiv.ofEq _ _ (congrArg F.level (L.top_subgroupLayer H))).toAddEquiv.toMultiplicative

/-- Unfolded formula for `subgroupRestrictionKernelEquiv`. -/
theorem subgroupRestrictionKernelEquiv_def (F : Formation G) (L : NormalLayer G)
    (H : Subgroup L.Gal) : subgroupRestrictionKernelEquiv F L H = (LinearEquiv.ofEq _ _
      (congrArg F.level (L.top_subgroupLayer H))).toAddEquiv.toMultiplicative := (rfl)

/-- Coercion to `F.toRep.V` is preserved by `subgroupRestrictionKernelEquiv`. -/
@[simp, grind =]
theorem coe_toAdd_subgroupRestrictionKernelEquiv (F : Formation G) (L : NormalLayer G)
    (H : Subgroup L.Gal) (m : Multiplicative (F.level (L.subgroupLayer H).top)) :
    ((subgroupRestrictionKernelEquiv F L H m).toAdd : F.toRep.V) = (m.toAdd : F.toRep.V) := (rfl)

/-- Restricting a Weil extension of `L` to `H ≤ L.Gal` gives one of `L.subgroupLayer H`. -/
theorem isWeilExtension_subgroupRestriction (cf : ClassFormation F) (L : NormalLayer G)
    {E : Type} [Group E] {S : GroupExtension (Multiplicative (F.level L.top)) E L.Gal}
    (hS : cf.IsWeilExtension L S) (H : Subgroup L.Gal) :
    cf.IsWeilExtension (L.subgroupLayer H) ((S.restrict H).relabel
      (subgroupRestrictionKernelEquiv F L H) (L.subgroupGalEquiv H).symm) := by
  let eM := subgroupRestrictionKernelEquiv F L H
  have hactR : GroupExtension.InducesAction (S.restrict H) := by
    rw [GroupExtension.inducesAction_iff]; intro w m
    rw [GroupExtension.restrict_conjAct,
      (GroupExtension.inducesAction_iff (S := S)).mp hS.inducesAction,
      ← GroupExtension.restrict_rightHom]; rfl
  have hactH : GroupExtension.InducesAction
      ((S.restrict H).relabel eM (L.subgroupGalEquiv H).symm) := by
    refine hactR.relabel eM (L.subgroupGalEquiv H).symm fun g m ↦
      Multiplicative.toAdd.injective <| Subtype.ext ?_
    rw [coe_toAdd_subgroupRestrictionKernelEquiv]
    change (((L.subgroupLayer H).rep F).ρ ((L.subgroupGalEquiv H).symm g) m.toAdd : F.toRep.V) =
      ((L.rep F).ρ (g : L.Gal) (eM m).toAdd : F.toRep.V)
    obtain ⟨γ, rfl⟩ := (L.subgroupGalEquiv H).surjective g
    rw [MulEquiv.symm_apply_apply, L.subgroupGalEquiv_apply_coe H γ]
    induction γ using QuotientGroup.induction_on with
    | H u => rw [LayerRestriction.galHom_mk, NormalLayer.rep_ρ_mk_apply_coe,
        NormalLayer.rep_ρ_mk_apply_coe, coe_toAdd_subgroupRestrictionKernelEquiv]; rfl
  let S_H := (S.restrict H).relabel eM (L.subgroupGalEquiv H).symm
  refine .mk hactH fun σ' hσ' ↦ ?_
  let σ := TauCeti.GroupExtension.normalizeSection S.surjInvRightHom
  have hσ : σ 1 = 1 := TauCeti.GroupExtension.normalizeSection_one _
  let σH : S_H.Section :=
    { toFun γ := (σ.restrict H) (L.subgroupGalEquiv H γ)
      rightInverse_rightHom γ := by
        rw [GroupExtension.relabel_rightHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          (σ.restrict H).rightHom_section, MulEquiv.symm_apply_apply] }
  have hσH_apply (γ : (L.subgroupLayer H).Gal) : (σH γ : E) = σ (L.subgroupGalEquiv H γ : L.Gal) :=
    σ.coe_restrict_apply H (L.subgroupGalEquiv H γ)
  have hσH : σH 1 = 1 := Subtype.ext (by rw [hσH_apply, map_one, Subgroup.coe_one, hσ]; rfl)
  rw [TauCeti.GroupExtension.cohomologyClass_factorSet_eq σ' σH hσ' hσH hactH,
    NormalLayer.multiplicativeLevelTopH2Iso_hom_cohomologyClass,
    ← cf.fundamentalClass_restrict (L.subgroupRestriction H), ← hS.cohomologyClass_eq σ hσ,
    NormalLayer.multiplicativeLevelTopH2Iso_hom_cohomologyClass, LayerRestriction.cohomologyRes_def,
    ← ModuleCat.comp_apply, groupCohomology.H2π_comp_map, ModuleCat.comp_apply]
  congr 1; refine groupCohomology.cocycles₂_ext fun γ₁ γ₂ ↦ Subtype.ext ?_
  rw [TauCeti.groupCohomology.mapCocycles₂_apply, LayerRestriction.repIso_inv_apply_coe,
    NormalLayer.factorSetToLayerCocycle_apply, NormalLayer.factorSetToLayerCocycle_apply,
    ← coe_toAdd_subgroupRestrictionKernelEquiv F L H]
  congr 2; apply S.inl_injective
  have h1 := congrArg Subtype.val (TauCeti.GroupExtension.inl_factorSet σH hσH hactH γ₁ γ₂)
  simp only [S_H, GroupExtension.relabel_inl, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    GroupExtension.restrict_inl, Subgroup.coe_mul, Subgroup.coe_inv, hσH_apply] at h1
  have h2 := TauCeti.GroupExtension.inl_factorSet σ hσ hS.inducesAction
    ((L.subgroupRestriction H).galHom γ₁) ((L.subgroupRestriction H).galHom γ₂)
  rw [h1, h2, map_mul (L.subgroupGalEquiv H), ← L.subgroupGalEquiv_apply_coe H γ₁,
    ← L.subgroupGalEquiv_apply_coe H γ₂, ← Subgroup.coe_mul]

/-- Relabelling `S.restrict H` preserves the ambient formation values of `extensionTransfer`. -/
theorem extensionTransfer_subgroupRestriction_coe {L : NormalLayer G} {E : Type} [Group E]
    (S : GroupExtension (Multiplicative (F.level L.top)) E L.Gal) (H : Subgroup L.Gal) [Fintype H]
    (x : H.comap S.rightHom) :
    ((extensionTransfer ((S.restrict H).relabel (subgroupRestrictionKernelEquiv F L H)
        (L.subgroupGalEquiv H).symm) x).toAdd : F.toRep.V) =
      ((extensionTransfer (S.restrict H) x).toAdd : F.toRep.V) := by
  let eM := subgroupRestrictionKernelEquiv F L H
  let S_H := (S.restrict H).relabel eM (L.subgroupGalEquiv H).symm
  have heq : extensionTransfer (S.restrict H) x = eM (extensionTransfer S_H x) := by
    have hcomp := congrArg (fun f : H.comap S.rightHom →* _ ↦ f x)
      (MonoidHom.transfer_comp (extensionKerEquiv S_H).toMonoidHom eM.toMonoidHom).symm
    change eM (extensionTransfer S_H x) =
      MonoidHom.transfer (eM.toMonoidHom.comp (extensionKerEquiv S_H).toMonoidHom) x at hcomp
    rw [hcomp, extensionTransfer]
    have hrange : S_H.inl.range.map (MulEquiv.refl _).toMonoidHom = (S.restrict H).inl.range := by
      ext y; rw [Subgroup.mem_map]; refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨eM m, by simp [S_H]⟩
      · rintro ⟨m, rfl⟩; exact ⟨S_H.inl (eM.symm m), ⟨_, rfl⟩, by simp [S_H]⟩
    refine MonoidHom.transfer_apply_of_mulEquiv
      (eM.toMonoidHom.comp (extensionKerEquiv S_H).toMonoidHom) (MulEquiv.refl _) hrange
      (extensionKerEquiv (S.restrict H)).toMonoidHom (fun h ↦ S.inl_injective ?_) x
    let h' : (S.restrict H).inl.range :=
      ⟨(MulEquiv.refl _) h, hrange.le (Subgroup.mem_map_of_mem _ h.property)⟩
    have h1 := (S.restrict_inl H _).symm.trans
      (congrArg Subtype.val (inl_extensionKerEquiv (S.restrict H) h'))
    have h2 : S.inl (eM (extensionKerEquiv S_H h)) = (h : E) := by
      simpa only [S_H, GroupExtension.relabel_inl, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, GroupExtension.restrict_inl] using
        congrArg Subtype.val (inl_extensionKerEquiv S_H h)
    exact h1.trans h2.symm
  rw [heq, coe_toAdd_subgroupRestrictionKernelEquiv]

namespace IsWeilExtension

variable {cf : ClassFormation F} {L : NormalLayer G} {E E' : Type} [Group E] [Group E']
  {S : GroupExtension (Multiplicative (F.level L.top)) E L.Gal}
  {S' : GroupExtension (Multiplicative (F.level L.top)) E' L.Gal}

/-- Any two Weil extensions for `L` are equivalent as group extensions. -/
theorem nonempty_equiv (hS : cf.IsWeilExtension L S) (hS' : cf.IsWeilExtension L S') :
    Nonempty (S.Equiv S') := by
  rw [TauCeti.GroupExtension.nonempty_equiv_iff_cohomologyClass_factorSet_eq
    (TauCeti.GroupExtension.normalizeSection S.surjInvRightHom)
    (TauCeti.GroupExtension.normalizeSection S'.surjInvRightHom)
    (TauCeti.GroupExtension.normalizeSection_one _)
    (TauCeti.GroupExtension.normalizeSection_one _) hS.inducesAction hS'.inducesAction]
  exact ((ModuleCat.mono_iff_injective (L.multiplicativeLevelTopH2Iso F).hom).mp inferInstance)
    ((hS.cohomologyClass_eq _ _).trans (hS'.cohomologyClass_eq _ _).symm)

/-- An extension equivalent to a Weil extension is itself a Weil extension. -/
theorem of_equiv (hS : cf.IsWeilExtension L S) (e : S.Equiv S') : cf.IsWeilExtension L S' := by
  have hact' : GroupExtension.InducesAction S' := by
    rw [GroupExtension.inducesAction_iff]; intro x' m
    obtain ⟨x, rfl⟩ := e.surjective x'; apply S'.inl_injective
    have h1 := S.inl_conjAct_comm (e := x) (n := m)
    rw [(GroupExtension.inducesAction_iff (S := S)).mp hS.inducesAction] at h1
    have h2 := congrArg e h1; rw [map_mul, map_mul, map_inv, e.map_inl, e.map_inl] at h2
    rw [GroupExtension.inl_conjAct_comm]
    change e x * S'.inl m * (e x)⁻¹ = S'.inl (S'.rightHom (e x) • m); rw [e.rightHom_map x, h2]
  rw [cf.isWeilExtension_iff L]
  refine ⟨hact', TauCeti.GroupExtension.normalizeSection S'.surjInvRightHom,
    TauCeti.GroupExtension.normalizeSection_one _, ?_⟩
  rw [← (TauCeti.GroupExtension.nonempty_equiv_iff_cohomologyClass_factorSet_eq
    (TauCeti.GroupExtension.normalizeSection S.surjInvRightHom)
    (TauCeti.GroupExtension.normalizeSection S'.surjInvRightHom)
    (TauCeti.GroupExtension.normalizeSection_one _)
    (TauCeti.GroupExtension.normalizeSection_one _) hS.inducesAction hact').mp ⟨e⟩]
  exact hS.cohomologyClass_eq _ _

/-- Equivalence with a Weil extension `S` characterizes Weil extensions of `L`. -/
theorem nonempty_equiv_iff (hS : cf.IsWeilExtension L S) :
    Nonempty (S.Equiv S') ↔ cf.IsWeilExtension L S' :=
  ⟨fun ⟨e⟩ ↦ hS.of_equiv e, fun hS' ↦ hS.nonempty_equiv hS'⟩

/-- `extensionTransfer S` on `S.inl m` equals `L.norm F m.toAdd` inside `F.level L.top`. -/
theorem transfer_inl (hS : cf.IsWeilExtension L S) (m : Multiplicative (F.level L.top)) :
    (extensionTransfer S (S.inl m)).toAdd =
      Submodule.inclusion (L.level_ground_le_level_top F) (L.norm F m.toAdd) := by
  rw [extensionTransfer_inl S hS.inducesAction m, toAdd_prod]
  refine Subtype.ext ?_; rw [Submodule.coe_inclusion, L.norm_apply_coe F, Submodule.coe_sum]; rfl

/-- `extensionTransfer S` on `σ g` equals the column sum of the factor set of `σ`. -/
theorem transfer_section (hS : cf.IsWeilExtension L S) (σ : S.Section) (hσ : σ 1 = 1) (g : L.Gal) :
    (extensionTransfer S (σ g)).toAdd = groupCohomology.cocycleColumnSum
      (L.factorSetToLayerCocycle F (TauCeti.GroupExtension.factorSet σ hσ hS.inducesAction)) g := by
  rw [extensionTransfer_section S hS.inducesAction σ hσ g, toAdd_prod,
    groupCohomology.cocycleColumnSum_apply]; rfl

/-- Every value of `extensionTransfer S` on a Weil extension is `L.Gal`-invariant. -/
theorem transfer_mem_invariants (hS : cf.IsWeilExtension L S) (e : E) :
    (extensionTransfer S e).toAdd ∈ (L.rep F).ρ.invariants := by
  let σ := TauCeti.GroupExtension.normalizeSection S.surjInvRightHom
  have hσ : σ 1 = 1 := TauCeti.GroupExtension.normalizeSection_one _
  obtain ⟨m, hm⟩ := exists_eq_inl_mul_of_rightHom_eq S (σ.rightHom_section (S.rightHom e)).symm
  rw [hm, map_mul, toAdd_mul, hS.transfer_inl m, hS.transfer_section σ hσ]
  refine Submodule.add_mem _ ?_ (groupCohomology.cocycleColumnSum_mem_invariants (L.rep F) _ _)
  rw [L.invariants_rep F, Submodule.mem_comap]; exact (L.norm F m.toAdd).property

/-- Group-theoretic transfer on `S`, valued in `Multiplicative (F.level L.ground)`. -/
def weilTransferHom (hS : cf.IsWeilExtension L S) : E →* Multiplicative (F.level L.ground) where
  toFun e := Multiplicative.ofAdd
    (L.groundLevelEquiv F ⟨(extensionTransfer S e).toAdd, hS.transfer_mem_invariants e⟩)
  map_one' := Multiplicative.toAdd.injective <| Subtype.ext <| by
    rw [toAdd_ofAdd, L.groundLevelEquiv_apply_coe F]; simp
  map_mul' e₁ e₂ := Multiplicative.toAdd.injective <| Subtype.ext <| by
    simp [L.groundLevelEquiv_apply_coe F, map_mul]

/-- Unfolded evaluation formula for `weilTransferHom`. -/
theorem weilTransferHom_def (hS : cf.IsWeilExtension L S) (e : E) : hS.weilTransferHom e =
    Multiplicative.ofAdd
      (L.groundLevelEquiv F ⟨(extensionTransfer S e).toAdd, hS.transfer_mem_invariants e⟩) := (rfl)

/-- Coercion to `F.toRep.V` identifies `weilTransferHom` with `extensionTransfer S`. -/
theorem weilTransferHom_apply_coe (hS : cf.IsWeilExtension L S) (e : E) :
    ((hS.weilTransferHom e).toAdd : F.toRep.V) = ((extensionTransfer S e).toAdd : F.toRep.V) :=
  L.groundLevelEquiv_apply_coe F _

/-- Evaluating `weilTransferHom` on `S.inl m` computes the layer norm `L.norm F`. -/
@[simp, grind =]
theorem weilTransferHom_inl (hS : cf.IsWeilExtension L S) (m : Multiplicative (F.level L.top)) :
    hS.weilTransferHom (S.inl m) = Multiplicative.ofAdd (L.norm F m.toAdd) :=
  Multiplicative.toAdd.injective <| Subtype.ext <|
    (hS.weilTransferHom_apply_coe (S.inl m)).trans (congrArg Subtype.val (hS.transfer_inl m))

/-- Modulo norms, `weilTransferHom (σ g)` equals `cf.nakayamaNegTwo L` at `Abelianization.of g`. -/
theorem normQuotientMk_weilTransferHom_section (hS : cf.IsWeilExtension L S) (σ : S.Section)
    (hσ : σ 1 = 1) (g : L.Gal) : L.normQuotientMk F (hS.weilTransferHom (σ g)).toAdd =
      cf.nakayamaNegTwo L (Additive.ofMul (Group.Abelianization.of g)) := by
  have hc : groupCohomology.H2π (L.rep F)
      (L.factorSetToLayerCocycle F (TauCeti.GroupExtension.factorSet σ hσ hS.inducesAction)) =
      cf.fundamentalClass L := by
    rw [← L.multiplicativeLevelTopH2Iso_hom_cohomologyClass F]; exact hS.cohomologyClass_eq σ hσ
  rw [cf.nakayamaNegTwo_of_eq_cocycleColumnSum L _ hc g]; congr 1; apply Subtype.ext
  rw [L.groundLevelEquiv_apply_coe F, hS.weilTransferHom_apply_coe,
    groupCohomology.coe_cocycleColumnSumInvariant]
  exact congrArg Subtype.val (hS.transfer_section σ hσ g)

/-- Modulo norms, `weilTransferHom e` equals `cf.nakayamaNegTwo L` at `S.rightHom e`. -/
theorem normQuotientMk_weilTransferHom (hS : cf.IsWeilExtension L S) (e : E) :
    L.normQuotientMk F (hS.weilTransferHom e).toAdd =
      cf.nakayamaNegTwo L (Additive.ofMul (Group.Abelianization.of (S.rightHom e))) := by
  let σ := TauCeti.GroupExtension.normalizeSection S.surjInvRightHom
  have hσ : σ 1 = 1 := TauCeti.GroupExtension.normalizeSection_one _
  obtain ⟨m, hm⟩ := exists_eq_inl_mul_of_rightHom_eq S (σ.rightHom_section (S.rightHom e)).symm
  conv_lhs => rw [hm]
  rw [map_mul, toAdd_mul, map_add, hS.weilTransferHom_inl m, toAdd_ofAdd,
    hS.normQuotientMk_weilTransferHom_section σ hσ]
  have hzero : L.normQuotientMk F (L.norm F m.toAdd) = 0 := by
    rw [L.normQuotientMk_apply F, Submodule.Quotient.mk_eq_zero, L.mem_normSubgroup F]
    exact ⟨m.toAdd, rfl⟩
  rw [hzero, zero_add]

/-- Composing `weilTransferHom` with `cf.artinMap L` recovers the abelianized projection
`S.rightHom`. -/
@[simp, grind =] theorem artinMap_weilTransferHom (hS : cf.IsWeilExtension L S) (e : E) :
    cf.artinMap L (hS.weilTransferHom e).toAdd =
      Additive.ofMul (Group.Abelianization.of (S.rightHom e)) := by
  rw [cf.artinMap_apply L, hS.normQuotientMk_weilTransferHom e, cf.artinEquiv_nakayamaNegTwo]

/-- Descended transfer homomorphism `Abelianization E →* Multiplicative (F.level L.ground)`. -/
def weilTransferAbelianizationHom (hS : cf.IsWeilExtension L S) :
    Group.Abelianization E →* Multiplicative (F.level L.ground) :=
      Group.Abelianization.lift hS.weilTransferHom

/-- Unfolded formula for `weilTransferAbelianizationHom`. -/
theorem weilTransferAbelianizationHom_def (hS : cf.IsWeilExtension L S) :
    hS.weilTransferAbelianizationHom = Group.Abelianization.lift hS.weilTransferHom := (rfl)

/-- Evaluating `weilTransferAbelianizationHom` on `Abelianization.of e` yields
`weilTransferHom e`. -/
@[simp, grind =] theorem weilTransferAbelianizationHom_of (hS : cf.IsWeilExtension L S) (e : E) :
    hS.weilTransferAbelianizationHom (Group.Abelianization.of e) = hS.weilTransferHom e := (rfl)

/-- Surjectivity of `weilTransferAbelianizationHom`. -/
theorem surjective_weilTransferAbelianizationHom (hS : cf.IsWeilExtension L S) :
    Function.Surjective hS.weilTransferAbelianizationHom := fun a ↦ by
  let σ := TauCeti.GroupExtension.normalizeSection S.surjInvRightHom
  have hσ : σ 1 = 1 := TauCeti.GroupExtension.normalizeSection_one _
  obtain ⟨z, hz⟩ := (cf.nakayamaNegTwo L).surjective (L.normQuotientMk F a.toAdd)
  obtain ⟨q, rfl⟩ := Additive.ofMul.surjective z; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  change cf.nakayamaNegTwo L (Additive.ofMul (Group.Abelianization.of g)) = _ at hz
  rw [← hS.normQuotientMk_weilTransferHom_section σ hσ g, L.normQuotientMk_apply F,
    L.normQuotientMk_apply F, Submodule.Quotient.eq, L.mem_normSubgroup F] at hz
  obtain ⟨x, hx⟩ := hz
  refine ⟨Group.Abelianization.of (S.inl (Multiplicative.ofAdd (-x)) * σ g), ?_⟩
  rw [weilTransferAbelianizationHom_of, map_mul, hS.weilTransferHom_inl]
  exact Multiplicative.toAdd.injective
    (by rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, map_neg, hx]; abel)

/-- Injectivity of `weilTransferAbelianizationHom` via Pontryagin duality and `tateIso (-3)`. -/
theorem injective_weilTransferAbelianizationHom (hS : cf.IsWeilExtension L S) :
    Function.Injective hS.weilTransferAbelianizationHom := by
  rw [injective_iff_map_eq_one]; intro z hz; obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective z
  change Group.Abelianization.of e = 1
  change hS.weilTransferAbelianizationHom (Group.Abelianization.of e) = 1 at hz
  rw [weilTransferAbelianizationHom_of] at hz
  have hnak : cf.nakayamaNegTwo L (Additive.ofMul (Group.Abelianization.of (S.rightHom e))) =
    0 := by
    rw [← hS.normQuotientMk_weilTransferHom e, hz, toAdd_one, map_zero]
  have hcommG : S.rightHom e ∈ commutator L.Gal := Group.Abelianization.of_eq_one_iff.1
    (Additive.ofMul.injective ((cf.nakayamaNegTwo L).map_eq_zero_iff.mp hnak))
  rw [← map_commutator_of_surjective S.rightHom_surjective] at hcommG
  obtain ⟨c, hc, hce⟩ := hcommG
  obtain ⟨m, hm⟩ := exists_eq_inl_mul_of_rightHom_eq S hce.symm
  have hzeq : Group.Abelianization.of e = Group.Abelianization.of (S.inl m) := by
    rw [hm, map_mul, Group.Abelianization.of_eq_one_iff.2 hc, mul_one]
  have hnorm0 : L.norm F m.toAdd = 0 := by
    have hm1 : hS.weilTransferAbelianizationHom (Group.Abelianization.of (S.inl m)) = 1 := by
      rwa [← hzeq, weilTransferAbelianizationHom_of]
    rw [weilTransferAbelianizationHom_of, hS.weilTransferHom_inl] at hm1
    exact Multiplicative.ofAdd.injective hm1
  rw [hzeq]; apply Additive.ofMul.injective
  refine CharacterModule.eq_zero_of_character_apply fun χ ↦ ?_
  let χ₀hom : F.level L.top →+ AddCircle (1 : ℚ) :=
    { toFun x := χ (Additive.ofMul (Group.Abelianization.of (S.inl (Multiplicative.ofAdd x))))
      map_zero' := by rw [ofAdd_zero, map_one, map_one, ofMul_one, map_zero]
      map_add' x y := by rw [ofAdd_add, map_mul, map_mul, ofMul_mul, map_add] }
  let χ₀lin : F.level L.top →ₗ[ℤ] AddCircle (1 : ℚ) := χ₀hom.toIntLinearMap
  have hχ₀_apply (x : F.level L.top) :
      χ₀lin x = χ (Additive.ofMul (Group.Abelianization.of (S.inl (Multiplicative.ofAdd x)))) := rfl
  let Q := Rep.trivial ℤ L.Gal (AddCircle (1 : ℚ))
  let χ₀ : L.rep F ⟶ Q := Rep.ofHom
    { toLinearMap := χ₀lin
      isIntertwining' γ := LinearMap.ext fun x ↦ by
        change χ₀lin ((L.rep F).ρ γ x) = χ₀lin x; obtain ⟨u, rfl⟩ := S.rightHom_surjective γ
        have hconj := S.inl_conjAct_comm (e := u) (n := Multiplicative.ofAdd x)
        rw [(GroupExtension.inducesAction_iff (S := S)).mp hS.inducesAction u] at hconj
        change χ₀lin (S.rightHom u • Multiplicative.ofAdd x).toAdd = _
        rw [hχ₀_apply, hχ₀_apply, ofAdd_toAdd, hconj,
          ← Group.Abelianization.of_inv_mul_mul u⁻¹ (S.inl (Multiplicative.ofAdd x)), inv_inv] }
  let σ := TauCeti.GroupExtension.normalizeSection S.surjInvRightHom
  have hσ : σ 1 = 1 := TauCeti.GroupExtension.normalizeSection_one _
  let α := TauCeti.GroupExtension.factorSet σ hσ hS.inducesAction
  have hkill : groupCohomology.map (MonoidHom.id L.Gal) χ₀ 2 (cf.fundamentalClass L) = 0 := by
    have hcls : cf.fundamentalClass L =
        groupCohomology.H2π (L.rep F) (L.factorSetToLayerCocycle F α) := by
      rw [← L.multiplicativeLevelTopH2Iso_hom_cohomologyClass F]
      exact (hS.cohomologyClass_eq σ hσ).symm
    rw [hcls, ← ModuleCat.comp_apply, groupCohomology.H2π_comp_map, ModuleCat.comp_apply,
      groupCohomology.H2π_eq_zero_iff]
    refine ⟨fun g ↦ χ (Additive.ofMul (Group.Abelianization.of (σ g))), funext fun ⟨g₁, g₂⟩ ↦ ?_⟩
    have hsec : S.inl (α (g₁, g₂)) * σ (g₁ * g₂) = σ g₁ * σ g₂ := by
      rw [TauCeti.GroupExtension.inl_factorSet, inv_mul_cancel_right]
    have hχsec := congrArg (fun w ↦ χ (Additive.ofMul (Group.Abelianization.of w))) hsec
    simp only [map_mul, ofMul_mul, map_add] at hχsec
    rw [groupCohomology.d₁₂_hom_apply, TauCeti.groupCohomology.mapCocycles₂_apply]
    change χ (Additive.ofMul (Group.Abelianization.of (σ g₂))) -
        χ (Additive.ofMul (Group.Abelianization.of (σ (g₁ * g₂)))) +
        χ (Additive.ofMul (Group.Abelianization.of (σ g₁))) = χ₀lin (α (g₁, g₂)).toAdd
    rw [hχ₀_apply, ofAdd_toAdd, sub_add_eq_add_sub, add_comm, ← hχsec, add_sub_cancel_right]
  simpa [χ₀, hχ₀_apply] using cf.char_eq_zero_of_mem_ker_norm L χ₀ hkill hnorm0

/-- **Weil transfer isomorphism** `Abelianization E ≃* Multiplicative (F.level L.ground)`. -/
def weilTransferEquiv (hS : cf.IsWeilExtension L S) :
    Group.Abelianization E ≃* Multiplicative (F.level L.ground) :=
  MulEquiv.ofBijective hS.weilTransferAbelianizationHom
    ⟨hS.injective_weilTransferAbelianizationHom, hS.surjective_weilTransferAbelianizationHom⟩

/-- Underlying monoid homomorphism of `weilTransferEquiv`. -/
theorem weilTransferEquiv_toMonoidHom (hS : cf.IsWeilExtension L S) :
    hS.weilTransferEquiv.toMonoidHom = hS.weilTransferAbelianizationHom := (rfl)

/-- Evaluating `weilTransferEquiv` on `Abelianization.of e` returns `weilTransferHom e`. -/
@[simp, grind =] theorem weilTransferEquiv_of (hS : cf.IsWeilExtension L S) (e : E) :
    hS.weilTransferEquiv (Group.Abelianization.of e) = hS.weilTransferHom e := (rfl)

/-- **Weil reciprocity isomorphism** `Multiplicative (F.level L.ground) ≃* Abelianization E`. -/
def weilReciprocityEquiv (hS : cf.IsWeilExtension L S) :
    Multiplicative (F.level L.ground) ≃* Group.Abelianization E := hS.weilTransferEquiv.symm

/-- Unfolded formula for `weilReciprocityEquiv`. -/
theorem weilReciprocityEquiv_def (hS : cf.IsWeilExtension L S) :
    hS.weilReciprocityEquiv = hS.weilTransferEquiv.symm := (rfl)

/-- `weilTransferEquiv` is a left inverse to `weilReciprocityEquiv`. -/
@[simp, grind =] theorem weilTransferEquiv_weilReciprocityEquiv (hS : cf.IsWeilExtension L S)
    (a : Multiplicative (F.level L.ground)) :
    hS.weilTransferEquiv (hS.weilReciprocityEquiv a) = a := hS.weilTransferEquiv.apply_symm_apply a

/-- `weilReciprocityEquiv` is a left inverse to `weilTransferEquiv`. -/
@[simp, grind =] theorem weilReciprocityEquiv_weilTransferEquiv (hS : cf.IsWeilExtension L S)
    (z : Group.Abelianization E) : hS.weilReciprocityEquiv (hS.weilTransferEquiv z) = z :=
  hS.weilTransferEquiv.symm_apply_apply z

/-- `weilReciprocityEquiv` lifts `cf.artinMap L` along `Abelianization.map S.rightHom`. -/
@[simp, grind =] theorem map_rightHom_weilReciprocityEquiv (hS : cf.IsWeilExtension L S)
    (a : Multiplicative (F.level L.ground)) :
    Group.Abelianization.map S.rightHom (hS.weilReciprocityEquiv a) =
      Additive.toMul (cf.artinMap L a.toAdd) := by
  obtain ⟨e, he⟩ : ∃ e : E, Group.Abelianization.of e = hS.weilReciprocityEquiv a :=
    QuotientGroup.mk_surjective _
  have ha : a = hS.weilTransferHom e := by
    rw [← hS.weilTransferEquiv_weilReciprocityEquiv a, ← he, hS.weilTransferEquiv_of]
  rw [← he, Group.Abelianization.map_of, ha, hS.artinMap_weilTransferHom, toMul_ofMul]

/-- `weilReciprocityEquiv` sends norms `L.norm F x` to `[S.inl (Multiplicative.ofAdd x)]`. -/
@[simp, grind =]
theorem weilReciprocityEquiv_norm (hS : cf.IsWeilExtension L S) (x : F.level L.top) :
    hS.weilReciprocityEquiv (Multiplicative.ofAdd (L.norm F x)) =
      Group.Abelianization.of (S.inl (Multiplicative.ofAdd x)) := by
  apply hS.weilTransferEquiv.injective
  rw [hS.weilTransferEquiv_weilReciprocityEquiv, hS.weilTransferEquiv_of, hS.weilTransferHom_inl,
    toAdd_ofAdd]

/-- **Commutator–norm-kernel identity**: `S.inl m ∈ commutator E` iff `L.norm F m.toAdd = 0`. -/
theorem inl_mem_commutator_iff (hS : cf.IsWeilExtension L S)
    (m : Multiplicative (F.level L.top)) : S.inl m ∈ commutator E ↔ L.norm F m.toAdd = 0 := by
  rw [← Group.Abelianization.of_eq_one_iff, ← hS.weilTransferEquiv.map_eq_one_iff,
    hS.weilTransferEquiv_of, hS.weilTransferHom_inl, ofAdd_eq_one]

/-- Multiplicative norm homomorphism from `F.level L.top` to `F.level L.ground`. -/
def multiplicativeNormHom (F : Formation G) (L : NormalLayer G) :
    Multiplicative (F.level L.top) →* Multiplicative (F.level L.ground) :=
  AddMonoidHom.toMultiplicative (L.norm F).toAddMonoidHom

/-- Unfolded formula for `multiplicativeNormHom`. -/
theorem multiplicativeNormHom_def (F : Formation G) (L : NormalLayer G) :
    multiplicativeNormHom F L = AddMonoidHom.toMultiplicative (L.norm F).toAddMonoidHom := (rfl)

/-- Pointwise evaluation of `multiplicativeNormHom F L`. -/
@[simp, grind =] theorem multiplicativeNormHom_apply (F : Formation G) (L : NormalLayer G)
    (m : Multiplicative (F.level L.top)) :
    multiplicativeNormHom F L m = Multiplicative.ofAdd (L.norm F m.toAdd) := (rfl)

/-- Elements in the kernel of `multiplicativeNormHom F L` map to `1` in `Abelianization E`. -/
theorem abelianization_inl_eq_one_of_mem_ker_norm (hS : cf.IsWeilExtension L S)
    (m : Multiplicative (F.level L.top)) (hm : m ∈ (multiplicativeNormHom F L).ker) :
    (Group.Abelianization.of.comp S.inl) m = 1 :=
  Group.Abelianization.of_eq_one_iff.2 ((hS.inl_mem_commutator_iff m).2
    (ofAdd_eq_one.mp ((multiplicativeNormHom_apply F L m).symm.trans hm)))

/-- Induced injection `M_L ⧸ ker(N_L) →* Abelianization E`. -/
def quotientKerNormToAbelianization (hS : cf.IsWeilExtension L S) :
    (Multiplicative (F.level L.top) ⧸ (multiplicativeNormHom F L).ker) →* Group.Abelianization E :=
  QuotientGroup.lift (multiplicativeNormHom F L).ker (Group.Abelianization.of.comp S.inl)
    hS.abelianization_inl_eq_one_of_mem_ker_norm

/-- Unfolded formula for `quotientKerNormToAbelianization`. -/
theorem quotientKerNormToAbelianization_def (hS : cf.IsWeilExtension L S) :
    hS.quotientKerNormToAbelianization =
      QuotientGroup.lift (multiplicativeNormHom F L).ker (Group.Abelianization.of.comp S.inl)
        hS.abelianization_inl_eq_one_of_mem_ker_norm := (rfl)

/-- Evaluating `quotientKerNormToAbelianization` on a coset `QuotientGroup.mk m`. -/
@[simp, grind =] theorem quotientKerNormToAbelianization_mk (hS : cf.IsWeilExtension L S)
    (m : Multiplicative (F.level L.top)) :
    hS.quotientKerNormToAbelianization (QuotientGroup.mk m) = Group.Abelianization.of (S.inl m) :=
      (rfl)

/-- Injectivity of `quotientKerNormToAbelianization` into `Abelianization E`. -/
theorem injective_quotientKerNormToAbelianization (hS : cf.IsWeilExtension L S) :
    Function.Injective hS.quotientKerNormToAbelianization := by
  rw [injective_iff_map_eq_one]; intro q hq; obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective q
  rw [quotientKerNormToAbelianization_mk, Group.Abelianization.of_eq_one_iff,
    hS.inl_mem_commutator_iff] at hq
  rw [QuotientGroup.eq_one_iff, MonoidHom.mem_ker]; exact congrArg Multiplicative.ofAdd hq

/-- Multiplicative exactness at `Abelianization E` of the abelianized Weil extension sequence. -/
theorem exact_quotientKerNorm_abelianization (hS : cf.IsWeilExtension L S) :
    Function.MulExact hS.quotientKerNormToAbelianization (Group.Abelianization.map S.rightHom) := by
  intro z; rw [Set.mem_range]
  obtain ⟨a, rfl⟩ := hS.weilReciprocityEquiv.surjective z
  rw [hS.map_rightHom_weilReciprocityEquiv, toMul_eq_one, cf.artinMap_eq_zero_iff L,
    L.mem_normSubgroup F]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨QuotientGroup.mk (Multiplicative.ofAdd x), ?_⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  · rw [quotientKerNormToAbelianization_mk, ← hS.weilReciprocityEquiv_norm x, hx, ofAdd_toAdd]
  · obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective q
    have htr := congrArg hS.weilTransferEquiv hq
    rw [quotientKerNormToAbelianization_mk, hS.weilTransferEquiv_of, hS.weilTransferHom_inl,
      hS.weilTransferEquiv_weilReciprocityEquiv] at htr
    exact ⟨m.toAdd, congrArg Multiplicative.toAdd htr⟩

/-- Surjectivity of `Abelianization.map S.rightHom : Abelianization E →* Abelianization L.Gal`. -/
theorem surjective_map_rightHom (S : GroupExtension (Multiplicative (F.level L.top)) E L.Gal) :
    Function.Surjective (Group.Abelianization.map S.rightHom) := fun z ↦ by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z; obtain ⟨e, rfl⟩ := S.rightHom_surjective g
  exact ⟨Group.Abelianization.of e, Group.Abelianization.map_of S.rightHom e⟩

/-- **Splitting criterion**: a Weil extension `S` of `L` splits over `L.Gal` iff `L.degree = 1`. -/
theorem nonempty_splitting_iff_degree_eq_one (hS : cf.IsWeilExtension L S) :
    Nonempty S.Splitting ↔ L.degree = 1 := by
  let σ := TauCeti.GroupExtension.normalizeSection S.surjInvRightHom
  have hσ : σ 1 = 1 := TauCeti.GroupExtension.normalizeSection_one _
  rw [← (TauCeti.GroupExtension.factorSetToGroupExtensionEquiv σ hσ
      hS.inducesAction).nonempty_splitting_iff,
    TauCeti.FactorSet.nonempty_splitting_iff_cohomologyClass_eq_zero,
    ← (L.multiplicativeLevelTopH2Iso F).toLinearEquiv.map_eq_zero_iff]
  change (L.multiplicativeLevelTopH2Iso F).hom
      (TauCeti.GroupExtension.factorSet σ hσ hS.inducesAction).cohomologyClass = 0 ↔ _
  rw [hS.cohomologyClass_eq σ hσ, ← AddMonoid.addOrderOf_eq_one_iff,
    cf.addOrderOf_fundamentalClass L]

/-- A Weil extension `S` of `L` splits over `L.Gal` iff `L.top = L.ground`. -/
theorem nonempty_splitting_iff_top_eq_ground (hS : cf.IsWeilExtension L S) :
    Nonempty S.Splitting ↔ L.top = L.ground := by
  rw [hS.nonempty_splitting_iff_degree_eq_one, NormalLayer.degree_eq_relIndex,
    Subgroup.relIndex_eq_one]
  exact ⟨fun h ↦ OpenSubgroup.toSubgroup_injective (le_antisymm L.top_le_ground h),
    fun h ↦ by simp [h]⟩

end IsWeilExtension

end ClassFormation

section WeilWitnesses

attribute [local instance] NormalLayer.multiplicativeLevelTopAction

/-- The ground level of the archimedean units formation at the real place of `ℚ` is nontrivial. -/
theorem nontrivial_ratRealUnitsLevelTop :
    Nontrivial (Multiplicative ((unitsFormation Rat.infinitePlace.Completion).level ⊤)) := by
  let K := Rat.infinitePlace.Completion
  let ι : K →ₐ[K] SeparableClosure K := Algebra.ofId K (SeparableClosure K)
  have hmem (u : Kˣ) : unitsCoeffEquivUnitsFormation K
      (Additive.ofMul (Units.map (ι : K →* SeparableClosure K) u)) ∈
      (unitsFormation K).level ⊤ := by
    rw [mem_level_unitsFormation_iff]; exact IntermediateField.algebraMap_mem _ (u : K)
  refine ⟨Multiplicative.ofAdd ⟨_, hmem 1⟩, Multiplicative.ofAdd ⟨_, hmem (-1)⟩, fun h ↦ ?_⟩
  have heq := Additive.ofMul.injective ((unitsCoeffEquivUnitsFormation K).injective
    (congrArg Subtype.val (Multiplicative.ofAdd.injective h)))
  have h1eq : (1 : K) = -1 := (algebraMap K (SeparableClosure K)).injective (congrArg Units.val heq)
  have hq : (1 : ℚ) = -1 := (algebraMap ℚ K).injective (by simpa using h1eq)
  norm_num at hq

/-- **Positive `[Nontrivial]` splitting witness** on the trivial layer over `ℚ_∞ = ℝ`. -/
theorem nonempty_splitting_trivialRealWeilExtension :
    let cf := infiniteClassFormationOfIsReal Rat.infinitePlace Rat.isReal_infinitePlace
    let L := NormalLayer.ofOpenNormal (⊤ : OpenNormalSubgroup
      (AbsoluteGaloisGroup Rat.infinitePlace.Completion))
    Nontrivial (cf.FundamentalWeilGroup L) ∧
      Nonempty (cf.fundamentalWeilExtension L).Splitting := by
  let cf := infiniteClassFormationOfIsReal Rat.infinitePlace Rat.isReal_infinitePlace
  let L := NormalLayer.ofOpenNormal (⊤ : OpenNormalSubgroup
    (AbsoluteGaloisGroup Rat.infinitePlace.Completion))
  have htop : L.top = ⊤ := NormalLayer.top_ofOpenNormal ⊤
  let eTop : Multiplicative ((unitsFormation Rat.infinitePlace.Completion).level ⊤) ≃*
      Multiplicative ((unitsFormation Rat.infinitePlace.Completion).level L.top) :=
    (LinearEquiv.ofEq _ _ (congrArg _ htop.symm)).toAddEquiv.toMultiplicative
  obtain ⟨m₁, m₂, hm⟩ := @exists_pair_ne _ nontrivial_ratRealUnitsLevelTop
  exact ⟨⟨(cf.fundamentalWeilExtension L).inl (eTop m₁),
    (cf.fundamentalWeilExtension L).inl (eTop m₂),
    fun h ↦ hm (eTop.injective ((cf.fundamentalWeilExtension L).inl_injective h))⟩,
    (cf.isWeilExtension_fundamentalWeilExtension L).nonempty_splitting_iff_top_eq_ground.mpr
      (htop.trans (NormalLayer.ground_ofOpenNormal ⊤).symm)⟩

/-- **Negative `[Nontrivial]` non-splitting witness** on the quadratic layer `ℂ/ℝ` over `ℚ_∞`. -/
theorem not_nonempty_splitting_quadraticRealWeilExtension :
    let cf := infiniteClassFormationOfIsReal Rat.infinitePlace Rat.isReal_infinitePlace
    let L := NormalLayer.ofOpenNormal
      (realOpenNormalSubgroup Rat.infinitePlace Rat.isReal_infinitePlace)
    Nontrivial (cf.FundamentalWeilGroup L) ∧
      Nontrivial (Group.Abelianization (cf.FundamentalWeilGroup L)) ∧
      L.degree = 2 ∧ ¬ Nonempty (cf.fundamentalWeilExtension L).Splitting := by
  let cf := infiniteClassFormationOfIsReal Rat.infinitePlace Rat.isReal_infinitePlace
  let L := NormalLayer.ofOpenNormal
    (realOpenNormalSubgroup Rat.infinitePlace Rat.isReal_infinitePlace)
  have hW := cf.isWeilExtension_fundamentalWeilExtension L
  let eGr : Multiplicative ((unitsFormation Rat.infinitePlace.Completion).level ⊤) ≃*
      Multiplicative ((unitsFormation Rat.infinitePlace.Completion).level L.ground) :=
    (NormalLayer.groundEquivOfOpenNormal _ _).toAddEquiv.toMultiplicative
  have hnab : Nontrivial (Group.Abelianization (cf.FundamentalWeilGroup L)) :=
    @Equiv.nontrivial _ _ hW.weilReciprocityEquiv.symm.toEquiv
      (@Equiv.nontrivial _ _ eGr.symm.toEquiv nontrivial_ratRealUnitsLevelTop)
  obtain ⟨z₁, z₂, hz⟩ := @exists_pair_ne _ hnab
  obtain ⟨w₁, rfl⟩ := QuotientGroup.mk_surjective z₁
  obtain ⟨w₂, rfl⟩ := QuotientGroup.mk_surjective z₂
  have hdeg : L.degree = 2 := degree_realLayer Rat.infinitePlace Rat.isReal_infinitePlace
  exact ⟨⟨w₁, w₂, fun h ↦ hz (congrArg QuotientGroup.mk h)⟩, hnab, hdeg,
    by rw [hW.nonempty_splitting_iff_degree_eq_one, hdeg]; decide⟩

/-- **Negative `[Nontrivial]` witness for `ClassFormation.IsWeilExtension`**: on the nontrivial
quadratic layer `ℂ/ℝ` over `ℚ_∞ = ℝ`, the trivial factor-set extension induces the canonical
`L.Gal`-action on a nontrivial extension group yet is not a Weil extension. -/
theorem not_isWeilExtension_trivialQuadraticReal :
    let cf := infiniteClassFormationOfIsReal Rat.infinitePlace Rat.isReal_infinitePlace
    let L := NormalLayer.ofOpenNormal
      (realOpenNormalSubgroup Rat.infinitePlace Rat.isReal_infinitePlace)
    let α₀ := TauCeti.FactorSet.trivial L.Gal
      (Multiplicative ((unitsFormation Rat.infinitePlace.Completion).level L.top))
    Nontrivial α₀.Extension ∧ GroupExtension.InducesAction α₀.groupExtension ∧
      ¬ cf.IsWeilExtension L α₀.groupExtension := by
  let cf := infiniteClassFormationOfIsReal Rat.infinitePlace Rat.isReal_infinitePlace
  let L := NormalLayer.ofOpenNormal
    (realOpenNormalSubgroup Rat.infinitePlace Rat.isReal_infinitePlace)
  let α₀ := TauCeti.FactorSet.trivial L.Gal
    (Multiplicative ((unitsFormation Rat.infinitePlace.Completion).level L.top))
  obtain ⟨g₁, g₂, hg⟩ := @exists_pair_ne L.Gal nontrivial_gal_realLayer_rat.2
  refine ⟨⟨α₀.canonicalSection g₁, α₀.canonicalSection g₂, fun h ↦ hg <|
    (α₀.canonicalSection.rightHom_section g₁).symm.trans
      ((congrArg α₀.groupExtension.rightHom h).trans (α₀.canonicalSection.rightHom_section g₂))⟩,
    TauCeti.FactorSet.inducesAction_groupExtension α₀, fun hW ↦ ?_⟩
  have h1 := hW.nonempty_splitting_iff_degree_eq_one.mp
    (α₀.nonempty_splitting_iff_cohomologyClass_eq_zero.mpr
      TauCeti.FactorSet.cohomologyClass_trivial)
  have hdeg := degree_realLayer Rat.infinitePlace Rat.isReal_infinitePlace
  omega

end WeilWitnesses

end TauCeti.ClassFieldTheory
