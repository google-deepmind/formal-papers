module

public import PaperLib.NumberTheory.ClassFieldTheory.FundamentalExtension

import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.Abelianization.Conjugation
import TauCeti.GroupTheory.GroupExtension.Of.Surjective
import TauCeti.GroupTheory.GroupExtension.Splitting
import TauCeti.NumberTheory.ClassFieldTheory.Formation.InflationRestriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Abelianized Galois Towers and Shafarevich's Theorem in Class Formations

Given a refinement of finite normal layers `T : LayerRefinement old new` over the same ground
subgroup `U` of a profinite group `G`, with Galois surjection `q = T.galHom : new.Gal →* old.Gal`
and kernel `N = T.galHom.ker`, conjugation in `new.Gal` induces a canonical `old.Gal`-module
structure on `Abelianization N`, and quotienting `new.Gal` by the characteristic subgroup `⁅N, N⁆`
yields the abelian-kernel tower extension

`1 → Abelianization N → new.Gal ⧸ ⁅N, N⁆ → old.Gal → 1`

with cohomology class `T.abelianizedTowerClass ∈ H²(old.Gal, Abelianization N)`.

When `cf : ClassFormation F` is a class formation on `F` over `G`, the Artin map of the restricted
upper layer `new.subgroupLayer N` is `old.Gal`-equivariant, assembling into a surjective morphism of
`ℤ[old.Gal]`-modules `T.upperArtinRepHom cf : old.rep F ⟶ Rep.ofMulDistribMulAction old.Gal Nᵃᵇ`
whose kernel is the norm image `range (F.levelNorm T.top_le)`. **Shafarevich's theorem**
(`ClassFormation.map_upperArtinRepHom_fundamentalClass`) proves that pushing forward the base
fundamental class `cf.fundamentalClass old` along `T.upperArtinRepHom cf` recovers
`T.abelianizedTowerClass`. We conclude with domain-authentic `[Nontrivial]` splitting and
non-splitting tower witnesses at the real archimedean place of `ℚ` and on the cyclic group of order
four.

## Main declarations

* `TauCeti.ClassFieldTheory.LayerRefinement.kerAbelianizationAction`, `galHom_smul_of`: canonical
  `old.Gal`-action on `Abelianization T.galHom.ker` by conjugation in `new.Gal`.
* `TauCeti.ClassFieldTheory.LayerRefinement.abelianizedTowerInl`, `abelianizedTowerRightHom`,
  `abelianizedTowerExtension`, `inducesAction_abelianizedTowerExtension`,
  `abelianizedTowerClass`, `nonempty_splitting_abelianizedTowerExtension_iff`: the abelianized
  tower group extension `1 → Nᵃᵇ → new.Gal ⧸ ⁅N, N⁆ → old.Gal → 1`, its cohomology class in `H²`,
  and its splitting criterion.
* `TauCeti.ClassFieldTheory.LayerRefinement.subgroupLayer_ker_ground_eq_old_top`,
  `upperGroundEquiv`, `upperArtinRepHom`, `surjective_upperArtinRepHom`, `ker_upperArtinRepHom`:
  the `old.Gal`-equivariant upper-layer Artin morphism onto `Nᵃᵇ`, its surjectivity, and its norm
  kernel.
* `TauCeti.ClassFieldTheory.ClassFormation.map_upperArtinRepHom_fundamentalClass`: Shafarevich's
  theorem identifying the pushforward of `cf.fundamentalClass old` along `T.upperArtinRepHom cf`
  with `T.abelianizedTowerClass`.
* `TauCeti.ClassFieldTheory.abelianizedTower_realPlace_splitting`,
  `TauCeti.ClassFieldTheory.cyclicFourEvenSubgroup`,
  `TauCeti.ClassFieldTheory.not_nonempty_splitting_cyclicFourTower`: domain-authentic `[Nontrivial]`
  splitting and non-splitting witnesses for `abelianizedTowerExtension`, `abelianizedTowerClass`,
  and `upperArtinRepHom`.
-/

public section
noncomputable section

open CategoryTheory MonoidalCategory Rep NumberField

namespace TauCeti.ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G}

namespace LayerRefinement

section AbelianizedTower

variable {old new : NormalLayer G} (T : LayerRefinement old new)

/-- Canonical `old.Gal`-action on `Abelianization T.galHom.ker` induced by conjugation in
`new.Gal` across the surjection `T.galHom : new.Gal →* old.Gal`. -/
@[instance_reducible]
def kerAbelianizationAction : MulDistribMulAction old.Gal (Group.Abelianization T.galHom.ker) :=
  MulDistribMulAction.compHom _ <| (Group.Abelianization.conjAut T.galHom.ker).comp
    (QuotientGroup.quotientKerEquivOfSurjective T.galHom T.galHom_surjective).symm.toMonoidHom

attribute [local instance] kerAbelianizationAction

/-- Under `kerAbelianizationAction`, `T.galHom g` acts on `Abelianization.of n` by conjugation by
`g` in `new.Gal`. -/
@[simp, grind =]
theorem galHom_smul_of (g : new.Gal) (n : T.galHom.ker) :
    T.galHom g • Group.Abelianization.of n = Group.Abelianization.of (MulAut.conjNormal g n) := by
  have heq : (QuotientGroup.quotientKerEquivOfSurjective T.galHom T.galHom_surjective).symm
      (T.galHom g) = (g : new.Gal ⧸ T.galHom.ker) :=
    (QuotientGroup.quotientKerEquivOfSurjective T.galHom T.galHom_surjective).injective
      (by rw [MulEquiv.apply_symm_apply]; rfl)
  change Group.Abelianization.conjAut T.galHom.ker
    ((QuotientGroup.quotientKerEquivOfSurjective T.galHom T.galHom_surjective).symm (T.galHom g))
      (Group.Abelianization.of n) = _
  rw [heq, Group.Abelianization.conjAut_mk_of]

/-- Surjection `new.Gal ⧸ ⁅N, N⁆ →* old.Gal` descended from `T.galHom`. -/
def abelianizedTowerRightHom :
    (new.Gal ⧸ (⁅T.galHom.ker, T.galHom.ker⁆ : Subgroup new.Gal)) →* old.Gal :=
  QuotientGroup.lift _ T.galHom fun _ hx ↦ Subgroup.commutator_le_self T.galHom.ker hx

/-- Unfolded formula for `abelianizedTowerRightHom`. -/
theorem abelianizedTowerRightHom_def :
    T.abelianizedTowerRightHom =
      QuotientGroup.lift _ T.galHom fun _ hx ↦ Subgroup.commutator_le_self T.galHom.ker hx :=
  (rfl)

/-- Evaluating `abelianizedTowerRightHom` on a coset `QuotientGroup.mk g` gives `T.galHom g`. -/
@[simp, grind =]
theorem abelianizedTowerRightHom_mk (g : new.Gal) :
    T.abelianizedTowerRightHom (QuotientGroup.mk g) = T.galHom g := (rfl)

private theorem commutator_le_ker_mk'_comp_subtype (x : T.galHom.ker)
    (hx : x ∈ commutator T.galHom.ker) :
    x ∈ ((QuotientGroup.mk' (⁅T.galHom.ker, T.galHom.ker⁆ : Subgroup new.Gal)).comp
      T.galHom.ker.subtype).ker := by
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, ← T.galHom.ker.map_subtype_commutator]
  exact Subgroup.mem_map_of_mem _ hx

/-- Canonical kernel inclusion `Abelianization T.galHom.ker →* new.Gal ⧸ ⁅N, N⁆`. -/
def abelianizedTowerInl :
    Group.Abelianization T.galHom.ker →*
      (new.Gal ⧸ (⁅T.galHom.ker, T.galHom.ker⁆ : Subgroup new.Gal)) :=
  QuotientGroup.lift (commutator T.galHom.ker)
    ((QuotientGroup.mk' (⁅T.galHom.ker, T.galHom.ker⁆ : Subgroup new.Gal)).comp
      T.galHom.ker.subtype)
    (commutator_le_ker_mk'_comp_subtype T)

/-- Unfolded formula for `abelianizedTowerInl`. -/
theorem abelianizedTowerInl_def :
    T.abelianizedTowerInl = QuotientGroup.lift (commutator T.galHom.ker)
      ((QuotientGroup.mk' (⁅T.galHom.ker, T.galHom.ker⁆ : Subgroup new.Gal)).comp
        T.galHom.ker.subtype)
      (by exact commutator_le_ker_mk'_comp_subtype T) := (rfl)

/-- Evaluating `abelianizedTowerInl` on `Abelianization.of n` yields the coset of `n` in
`new.Gal ⧸ ⁅N, N⁆`. -/
@[simp, grind =]
theorem abelianizedTowerInl_of (n : T.galHom.ker) :
    T.abelianizedTowerInl (Group.Abelianization.of n) = QuotientGroup.mk (n : new.Gal) := (rfl)

/-- The kernel inclusion `abelianizedTowerInl` is injective. -/
theorem injective_abelianizedTowerInl : Function.Injective T.abelianizedTowerInl :=
  (injective_iff_map_eq_one _).mpr fun x hx ↦ by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective x
    change T.abelianizedTowerInl (Group.Abelianization.of n) = 1 at hx
    rw [abelianizedTowerInl_of, QuotientGroup.eq_one_iff,
      ← T.galHom.ker.map_subtype_commutator] at hx
    obtain ⟨c, hc, hval⟩ := hx; exact Group.Abelianization.of_eq_one_iff.2 (Subtype.ext hval ▸ hc)

/-- Exactness at `new.Gal ⧸ ⁅N, N⁆`: `range abelianizedTowerInl = ker abelianizedTowerRightHom`. -/
theorem range_abelianizedTowerInl_eq_ker :
    T.abelianizedTowerInl.range = T.abelianizedTowerRightHom.ker := by
  ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MonoidHom.mem_range, MonoidHom.mem_ker, abelianizedTowerRightHom_mk, ← MonoidHom.mem_ker]
  refine ⟨?_, fun hg ↦ ⟨Group.Abelianization.of ⟨g, hg⟩, T.abelianizedTowerInl_of ⟨g, hg⟩⟩⟩
  rintro ⟨x, hx⟩; obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective x
  change T.abelianizedTowerInl (Group.Abelianization.of n) = QuotientGroup.mk g at hx
  rw [abelianizedTowerInl_of, QuotientGroup.eq] at hx
  have hmul := T.galHom.ker.mul_mem n.property (Subgroup.commutator_le_self T.galHom.ker hx)
  rwa [mul_inv_cancel_left] at hmul

/-- The quotient homomorphism `abelianizedTowerRightHom` is surjective. -/
theorem surjective_abelianizedTowerRightHom :
    Function.Surjective T.abelianizedTowerRightHom := fun γ ↦ by
  obtain ⟨g, rfl⟩ := T.galHom_surjective γ; exact ⟨QuotientGroup.mk g, rfl⟩

/-- Canonical abelian-kernel group extension `1 → Abelianization N → new.Gal ⧸ ⁅N, N⁆ → old.Gal → 1`
associated to the layer refinement `T`. -/
def abelianizedTowerExtension :
    GroupExtension (Group.Abelianization T.galHom.ker)
      (new.Gal ⧸ (⁅T.galHom.ker, T.galHom.ker⁆ : Subgroup new.Gal)) old.Gal where
  inl := T.abelianizedTowerInl
  rightHom := T.abelianizedTowerRightHom
  inl_injective := injective_abelianizedTowerInl T
  range_inl_eq_ker_rightHom := range_abelianizedTowerInl_eq_ker T
  rightHom_surjective := surjective_abelianizedTowerRightHom T

/-- Unfolded constructor formula for `abelianizedTowerExtension`. -/
theorem abelianizedTowerExtension_def :
    T.abelianizedTowerExtension =
      { inl := T.abelianizedTowerInl
        rightHom := T.abelianizedTowerRightHom
        inl_injective := injective_abelianizedTowerInl T
        range_inl_eq_ker_rightHom := range_abelianizedTowerInl_eq_ker T
        rightHom_surjective := surjective_abelianizedTowerRightHom T } := (rfl)

/-- The kernel inclusion of `abelianizedTowerExtension` is `abelianizedTowerInl`. -/
@[simp]
theorem abelianizedTowerExtension_inl :
    T.abelianizedTowerExtension.inl = T.abelianizedTowerInl := (rfl)

/-- The quotient projection of `abelianizedTowerExtension` is `abelianizedTowerRightHom`. -/
@[simp]
theorem abelianizedTowerExtension_rightHom :
    T.abelianizedTowerExtension.rightHom = T.abelianizedTowerRightHom := (rfl)

/-- Conjugation in `abelianizedTowerExtension` induces `kerAbelianizationAction`. -/
theorem inducesAction_abelianizedTowerExtension :
    GroupExtension.InducesAction T.abelianizedTowerExtension := by
  rw [GroupExtension.inducesAction_iff]; intro q x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective x
  change T.abelianizedTowerExtension.conjAct (QuotientGroup.mk g) (Group.Abelianization.of n) =
    T.abelianizedTowerExtension.rightHom (QuotientGroup.mk g) • Group.Abelianization.of n
  apply T.abelianizedTowerExtension.inl_injective; rw [GroupExtension.inl_conjAct_comm]
  rw [abelianizedTowerExtension_inl, abelianizedTowerExtension_rightHom,
    abelianizedTowerRightHom_mk, T.galHom_smul_of, abelianizedTowerInl_of, abelianizedTowerInl_of]
  rfl

/-- Extension cohomology class `e(L/K/F) ∈ H²(old.Gal, Nᵃᵇ)` of `abelianizedTowerExtension`. -/
def abelianizedTowerClass :
    groupCohomology.H2 (Rep.ofMulDistribMulAction old.Gal (Group.Abelianization T.galHom.ker)) :=
  (TauCeti.GroupExtension.factorSet
    (TauCeti.GroupExtension.normalizeSection T.abelianizedTowerExtension.surjInvRightHom)
    (TauCeti.GroupExtension.normalizeSection_one _)
    T.inducesAction_abelianizedTowerExtension).cohomologyClass

/-- Unfolded formula for `abelianizedTowerClass`. -/
theorem abelianizedTowerClass_def :
    T.abelianizedTowerClass = (TauCeti.GroupExtension.factorSet
      (TauCeti.GroupExtension.normalizeSection T.abelianizedTowerExtension.surjInvRightHom)
      (TauCeti.GroupExtension.normalizeSection_one _)
      T.inducesAction_abelianizedTowerExtension).cohomologyClass := (rfl)

/-- `abelianizedTowerClass` equals the factor-set cohomology class of any normalized section. -/
theorem abelianizedTowerClass_eq_factorSet_cohomologyClass
    (σ : T.abelianizedTowerExtension.Section) (hσ : σ 1 = 1) :
    T.abelianizedTowerClass =
      (TauCeti.GroupExtension.factorSet σ hσ
        T.inducesAction_abelianizedTowerExtension).cohomologyClass :=
  TauCeti.GroupExtension.cohomologyClass_factorSet_eq _ _ _ _
    T.inducesAction_abelianizedTowerExtension

/-- The abelianized tower extension splits if and only if `abelianizedTowerClass = 0`. -/
theorem nonempty_splitting_abelianizedTowerExtension_iff :
    Nonempty T.abelianizedTowerExtension.Splitting ↔ T.abelianizedTowerClass = 0 := by
  rw [abelianizedTowerClass,
    ← TauCeti.FactorSet.nonempty_splitting_iff_cohomologyClass_eq_zero]
  exact (TauCeti.GroupExtension.factorSetToGroupExtensionEquiv _ _
    T.inducesAction_abelianizedTowerExtension).nonempty_splitting_iff.symm

/-- The ground subgroup of the restricted upper layer `new.subgroupLayer T.galHom.ker` is `old.top`.
-/
theorem subgroupLayer_ker_ground_eq_old_top :
    (new.subgroupLayer T.galHom.ker).ground = old.top := by
  apply OpenSubgroup.toSubgroup_injective
  rw [new.ground_subgroupLayer]; ext g; rw [new.mem_subgroupGround]
  exact ⟨fun ⟨hg, hmem⟩ ↦ (T.galHom_mk_eq_one_iff ⟨g, hg⟩).1 hmem, fun hg ↦
    ⟨T.same_ground ▸ old.top_le_ground hg,
      (T.galHom_mk_eq_one_iff ⟨g, T.same_ground ▸ old.top_le_ground hg⟩).2 hg⟩⟩

/-- Level equivalence `F.level old.top ≃ₗ[ℤ] F.level (new.subgroupLayer T.galHom.ker).ground`. -/
def upperGroundEquiv (F : Formation G) :
    F.level old.top ≃ₗ[ℤ] F.level (new.subgroupLayer T.galHom.ker).ground :=
  LinearEquiv.ofEq _ _ (congrArg F.level T.subgroupLayer_ker_ground_eq_old_top.symm)

/-- Unfolded formula for `upperGroundEquiv`. -/
theorem upperGroundEquiv_def (F : Formation G) :
    T.upperGroundEquiv F =
      LinearEquiv.ofEq _ _ (congrArg F.level T.subgroupLayer_ker_ground_eq_old_top.symm) := (rfl)

/-- Coercion to `F.toRep.V` is preserved by `upperGroundEquiv`. -/
@[simp, grind =]
theorem upperGroundEquiv_apply_coe (F : Formation G) (x : F.level old.top) :
    (dsimp% only (T.upperGroundEquiv F x : F.toRep.V)) = x := (rfl)

/-- Coercion to `F.toRep.V` is preserved by `(upperGroundEquiv F).symm`. -/
@[simp, grind =]
theorem upperGroundEquiv_symm_apply_coe (F : Formation G)
    (y : F.level (new.subgroupLayer T.galHom.ker).ground) :
    (dsimp% only ((T.upperGroundEquiv F).symm y : F.toRep.V)) = y := (rfl)

private theorem artinMap_eq_of_layer_eq (cf : ClassFormation F)
    {L₁ L₂ : NormalLayer G} (hL : L₁ = L₂) (a₁ : F.level L₁.ground) (a₂ : F.level L₂.ground)
    (ha : (a₁ : F.toRep.V) = a₂) :
    (Equiv.cast (congrArg (fun X : NormalLayer G ↦ Additive (Group.Abelianization X.Gal)) hL))
        (cf.artinMap L₁ a₁) = cf.artinMap L₂ a₂ := by
  subst hL; obtain rfl : a₁ = a₂ := Subtype.ext ha; rfl

private theorem cast_gal_abelianization_of {L₁ L₂ : NormalLayer G} (hL : L₁ = L₂)
    (u₁ : L₁.ground) (u₂ : L₂.ground) (hu : (u₁ : G) = u₂) :
    (Equiv.cast (congrArg (fun X : NormalLayer G ↦ Additive (Group.Abelianization X.Gal)) hL))
        (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk u₁))) =
      Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk u₂)) := by
  subst hL; obtain rfl : u₁ = u₂ := Subtype.ext hu; rfl

private theorem subgroupLayer_ker_conjugate_eq (u : old.ground) :
    (new.subgroupLayer T.galHom.ker).conjugate (u : G) = new.subgroupLayer T.galHom.ker := by
  let u_new : new.ground := ⟨(u : G), T.same_ground ▸ u.property⟩
  apply NormalLayer.ext <;> apply OpenSubgroup.toSubgroup_injective <;> ext g
  · rw [OpenSubgroup.mem_toSubgroup, OpenSubgroup.mem_toSubgroup,
      NormalLayer.mem_ground_conjugate, T.subgroupLayer_ker_ground_eq_old_top]
    exact ⟨fun h ↦ by simpa [mul_assoc] using old.conj_mem_top u.property h,
      fun h ↦ by simpa using old.conj_mem_top (old.ground.toSubgroup.inv_mem u.property) h⟩
  · rw [OpenSubgroup.mem_toSubgroup, OpenSubgroup.mem_toSubgroup,
      NormalLayer.mem_top_conjugate, new.top_subgroupLayer]
    exact ⟨fun h ↦ by simpa [u_new, mul_assoc] using new.conj_mem_top u_new.property h,
      fun h ↦ by
        simpa [u_new] using new.conj_mem_top (new.ground.toSubgroup.inv_mem u_new.property) h⟩

private def upperArtinLinearMap (cf : ClassFormation F) :
    F.level old.top →ₗ[ℤ] Additive (Group.Abelianization T.galHom.ker) :=
  ((new.subgroupGalEquiv T.galHom.ker).abelianizationCongr.toAdditive.toAddMonoidHom.comp <|
    (cf.artinMap (new.subgroupLayer T.galHom.ker)).comp
      (T.upperGroundEquiv F).toAddMonoidHom).toIntLinearMap

private theorem upperArtinLinearMap_isIntertwining (cf : ClassFormation F) (γ : old.Gal) :
    (upperArtinLinearMap T cf).comp ((old.rep F).ρ γ) =
      ((Rep.ofMulDistribMulAction old.Gal (Group.Abelianization T.galHom.ker)).ρ γ).comp
        (upperArtinLinearMap T cf) := by
  induction γ using QuotientGroup.induction_on with
  | H u =>
    ext x
    set L_up := new.subgroupLayer T.galHom.ker
    let u_new : new.ground := ⟨(u : G), T.same_ground ▸ u.property⟩
    have hγ : (QuotientGroup.mk u : old.Gal) = T.galHom (QuotientGroup.mk u_new) := by
      rw [T.galHom_mk]; exact congrArg QuotientGroup.mk (Subtype.ext rfl)
    have hconjL : L_up.conjugate (u : G) = L_up := subgroupLayer_ker_conjugate_eq T u
    have hart := artinMap_eq_of_layer_eq cf hconjL
      (L_up.conjugateGroundLevelEquiv F (u : G) (T.upperGroundEquiv F x))
      (T.upperGroundEquiv F ((old.rep F).ρ (QuotientGroup.mk u) x)) (by
        rw [NormalLayer.conjugateGroundLevelEquiv_apply_coe, T.upperGroundEquiv_apply_coe,
          T.upperGroundEquiv_apply_coe, NormalLayer.rep_ρ_mk_apply_coe])
    rw [cf.artinMap_conj] at hart
    change (new.subgroupGalEquiv T.galHom.ker).abelianizationCongr.toAdditive
        (cf.artinMap L_up (T.upperGroundEquiv F ((old.rep F).ρ (QuotientGroup.mk u) x))) =
      Additive.ofMul ((QuotientGroup.mk u : old.Gal) •
        (new.subgroupGalEquiv T.galHom.ker).abelianizationCongr
          (Additive.toMul (cf.artinMap L_up (T.upperGroundEquiv F x))))
    rw [← hart, hγ]
    generalize cf.artinMap L_up (T.upperGroundEquiv F x) = σ
    obtain ⟨s, rfl⟩ := Additive.ofMul.surjective σ
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective s
    change (new.subgroupGalEquiv T.galHom.ker).abelianizationCongr.toAdditive
        (Equiv.cast _ ((L_up.conjugateGalEquiv (u : G)).abelianizationCongr.toAdditive
          (Additive.ofMul (Group.Abelianization.of δ)))) =
      Additive.ofMul (T.galHom (QuotientGroup.mk u_new) •
        (new.subgroupGalEquiv T.galHom.ker).abelianizationCongr (Group.Abelianization.of δ))
    induction δ using QuotientGroup.induction_on with
    | H v =>
      have h1 : (L_up.conjugateGalEquiv (u : G)).abelianizationCongr.toAdditive
          (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk v))) =
          Additive.ofMul (Group.Abelianization.of
            (QuotientGroup.mk (L_up.conjugateGroundEquiv (u : G) v))) := by
        change Additive.ofMul (Group.Abelianization.map
          (L_up.conjugateGalEquiv (u : G)).toMonoidHom
            (Group.Abelianization.of (QuotientGroup.mk v))) = _
        rw [Group.Abelianization.map_of, MulEquiv.coe_toMonoidHom, NormalLayer.conjugateGalEquiv_mk]
      rw [h1]
      have hv_mem : (u : G) * (v : G) * (u : G)⁻¹ ∈ L_up.ground := by
        have := (L_up.conjugateGroundEquiv (u : G) v).property
        rwa [NormalLayer.conjugateGroundEquiv_apply_coe, hconjL] at this
      rw [cast_gal_abelianization_of hconjL (L_up.conjugateGroundEquiv (u : G) v)
        ⟨(u : G) * (v : G) * (u : G)⁻¹, hv_mem⟩
        (NormalLayer.conjugateGroundEquiv_apply_coe L_up (u : G) v)]
      change Additive.ofMul
          (Group.Abelianization.map (new.subgroupGalEquiv T.galHom.ker).toMonoidHom
            (Group.Abelianization.of (QuotientGroup.mk ⟨(u : G) * (v : G) * (u : G)⁻¹, hv_mem⟩))) =
        Additive.ofMul (T.galHom (QuotientGroup.mk u_new) •
          Group.Abelianization.map (new.subgroupGalEquiv T.galHom.ker).toMonoidHom
            (Group.Abelianization.of (QuotientGroup.mk v)))
      rw [Group.Abelianization.map_of, Group.Abelianization.map_of, T.galHom_smul_of]
      congr 2; apply Subtype.ext
      rw [MulEquiv.coe_toMonoidHom, new.subgroupGalEquiv_apply_coe,
        LayerRestriction.galHom_mk, MulAut.conjNormal_apply,
        new.subgroupGalEquiv_apply_coe, LayerRestriction.galHom_mk]
      change (QuotientGroup.mk ⟨(u : G) * (v : G) * (u : G)⁻¹, _⟩ : new.Gal) =
        QuotientGroup.mk u_new * QuotientGroup.mk ⟨(v : G), _⟩ * (QuotientGroup.mk u_new)⁻¹
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      exact congrArg QuotientGroup.mk (Subtype.ext rfl)

/-- The upper-layer Artin map `F.level old.top → Additive (Abelianization T.galHom.ker)` bundled as
a morphism of `ℤ[old.Gal]`-modules. -/
def upperArtinRepHom (cf : ClassFormation F) :
    old.rep F ⟶ Rep.ofMulDistribMulAction old.Gal (Group.Abelianization T.galHom.ker) :=
  Rep.ofHom
    { toLinearMap := upperArtinLinearMap T cf
      isIntertwining' := upperArtinLinearMap_isIntertwining T cf }

/-- Unfolded formula for `upperArtinRepHom`. -/
theorem upperArtinRepHom_def (cf : ClassFormation F) :
    T.upperArtinRepHom cf = Rep.ofHom
      { toLinearMap :=
          ((new.subgroupGalEquiv T.galHom.ker).abelianizationCongr.toAdditive.toAddMonoidHom.comp <|
            (cf.artinMap (new.subgroupLayer T.galHom.ker)).comp
              (T.upperGroundEquiv F).toAddMonoidHom).toIntLinearMap
        isIntertwining' := by exact upperArtinLinearMap_isIntertwining T cf } := (rfl)

/-- Pointwise evaluation of `upperArtinRepHom cf` on `x : F.level old.top`. -/
@[simp, grind =]
theorem upperArtinRepHom_apply (cf : ClassFormation F) (x : F.level old.top) :
    (dsimp% only ((T.upperArtinRepHom cf).hom x)) =
      (new.subgroupGalEquiv T.galHom.ker).abelianizationCongr.toAdditive
        (cf.artinMap (new.subgroupLayer T.galHom.ker) (T.upperGroundEquiv F x)) := (rfl)

/-- The upper-layer Artin morphism `upperArtinRepHom` is surjective onto `Nᵃᵇ`. -/
theorem surjective_upperArtinRepHom (cf : ClassFormation F) :
    Function.Surjective (T.upperArtinRepHom cf).hom := fun y ↦ by
  obtain ⟨z, rfl⟩ := (new.subgroupGalEquiv T.galHom.ker).abelianizationCongr.toAdditive.surjective y
  obtain ⟨a, rfl⟩ := cf.surjective_artinMap (new.subgroupLayer T.galHom.ker) z
  refine ⟨(T.upperGroundEquiv F).symm a, ?_⟩
  rw [T.upperArtinRepHom_apply cf, LinearEquiv.apply_symm_apply]

private theorem levelNorm_congr {U₁ U₂ V₁ V₂ : OpenSubgroup G}
    (h₁ : U₁ ≤ V₁) (h₂ : U₂ ≤ V₂) (hU : U₁ = U₂) (hV : V₁ = V₂)
    (y₁ : F.level U₁) (y₂ : F.level U₂) (hy : (y₁ : F.toRep.V) = y₂) :
    (F.levelNorm h₁ y₁ : F.toRep.V) = (F.levelNorm h₂ y₂ : F.toRep.V) := by
  subst hU; subst hV; obtain rfl : y₁ = y₂ := Subtype.ext hy; rfl

/-- The kernel of `upperArtinRepHom` is the norm image `range (F.levelNorm T.top_le)` from
`F.level new.top` to `F.level old.top`. -/
theorem ker_upperArtinRepHom (cf : ClassFormation F) :
    LinearMap.ker (T.upperArtinRepHom cf).hom.toLinearMap =
      (F.levelNorm T.top_le).range.toIntSubmodule := by
  ext x
  rw [LinearMap.mem_ker, Representation.IntertwiningMap.coe_toLinearMap]
  change (new.subgroupGalEquiv T.galHom.ker).abelianizationCongr.toAdditive
      (cf.artinMap (new.subgroupLayer T.galHom.ker) (T.upperGroundEquiv F x)) = 0 ↔
    ∃ y : F.level new.top, F.levelNorm T.top_le y = x
  rw [AddEquiv.map_eq_zero_iff, cf.artinMap_eq_zero_iff, NormalLayer.mem_normSubgroup]
  have htop : (new.subgroupLayer T.galHom.ker).top = new.top := new.top_subgroupLayer _
  have hgr : (new.subgroupLayer T.galHom.ker).ground = old.top :=
    T.subgroupLayer_ker_ground_eq_old_top
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨LinearEquiv.ofEq _ _ (congrArg F.level htop) y, Subtype.ext ?_⟩,
    fun ⟨y, hy⟩ ↦ ⟨LinearEquiv.ofEq _ _ (congrArg F.level htop.symm) y, Subtype.ext ?_⟩⟩
  · have h1 : (((new.subgroupLayer T.galHom.ker).norm F y :
        F.level (new.subgroupLayer T.galHom.ker).ground) : F.toRep.V) = (x : F.toRep.V) :=
      (congrArg Subtype.val hy).trans (T.upperGroundEquiv_apply_coe F x)
    have h2 : ((new.subgroupLayer T.galHom.ker).norm F y : F.toRep.V) =
        (F.levelNorm (new.subgroupLayer T.galHom.ker).top_le_ground y : F.toRep.V) := by
      rw [← NormalLayer.toAddMonoidHom_norm]; rfl
    rw [← h1, h2]
    exact (levelNorm_congr _ T.top_le htop hgr y _ (LinearEquiv.coe_ofEq_apply _ y).symm).symm
  · have h1 : (F.levelNorm T.top_le y : F.toRep.V) = (x : F.toRep.V) := congrArg Subtype.val hy
    have h2 : ((new.subgroupLayer T.galHom.ker).norm F
        (LinearEquiv.ofEq _ _ (congrArg F.level htop.symm) y) : F.toRep.V) =
        (F.levelNorm (new.subgroupLayer T.galHom.ker).top_le_ground
          (LinearEquiv.ofEq _ _ (congrArg F.level htop.symm) y) : F.toRep.V) := by
      rw [← NormalLayer.toAddMonoidHom_norm]; rfl
    rw [h2, T.upperGroundEquiv_apply_coe, ← h1]
    exact levelNorm_congr _ _ htop hgr _ y (LinearEquiv.coe_ofEq_apply _ y)

private theorem subgroupNorm_cocycle_eq_nsmul_add_d₁₂ [Fintype T.galHom.ker]
    (c : groupCohomology.cocycles₂ (new.rep F)) (g₁ g₂ : new.Gal) :
    ∑ n : T.galHom.ker, (new.rep F).ρ (n : new.Gal) (c (g₁, g₂)) =
      T.relativeDegree • c (g₁, g₂) +
        groupCohomology.d₁₂ (new.rep F) (fun k ↦ ∑ n : T.galHom.ker, (c (n, k) - c (k, n)))
          (g₁, g₂) := by
  have hdeg : Nat.card T.galHom.ker = T.relativeDegree := by
    have h1 := T.degree_mul_relativeDegree
    have h2 := (new.subgroupRestriction T.galHom.ker).degree_mul_relativeDegree
    rw [new.degree_subgroupLayer, T.relativeDegree_subgroupRestriction_ker, mul_comm] at h2
    exact Nat.eq_of_mul_eq_mul_left old.degree_pos (h2.trans h1.symm)
  let _ : DistribMulAction new.Gal (F.level new.top) :=
    DistribMulAction.compHom (F.level new.top) (new.rep F).ρ
  have hc : groupCohomology.IsCocycle₂ (c : new.Gal × new.Gal → F.level new.top) := fun x y z ↦ by
    have h0 := (groupCohomology.mem_cocycles₂_def c).mp c.property x y z
    change c (x * y, z) + c (x, y) = (new.rep F).ρ x (c (y, z)) + c (x, y * z)
    linear_combination (norm := abel) h0.symm
  have hsum := TauCeti.groupCohomology.sum_smul_apply_of_isCocycle₂ T.galHom.ker hc g₁ g₂
  rwa [hdeg] at hsum

end AbelianizedTower

end LayerRefinement

section Shafarevich

open LayerRefinement
attribute [local instance] NormalLayer.multiplicativeLevelTopAction
attribute [local instance] LayerRefinement.kerAbelianizationAction

/-- **Shafarevich's theorem on abelianized Galois towers**: pushing `cf.fundamentalClass old`
forward along `T.upperArtinRepHom cf` yields the extension cohomology class
`T.abelianizedTowerClass` of `1 → Nᵃᵇ → new.Gal ⧸ ⁅N, N⁆ → old.Gal → 1`. -/
theorem ClassFormation.map_upperArtinRepHom_fundamentalClass (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    groupCohomology.map (MonoidHom.id old.Gal) (T.upperArtinRepHom cf) 2
        (cf.fundamentalClass old) = T.abelianizedTowerClass := by
  let _ : Fintype T.galHom.ker := Fintype.ofFinite _
  let W := cf.fundamentalWeilExtension new
  have hW : cf.IsWeilExtension new W := cf.isWeilExtension_fundamentalWeilExtension new
  let β := cf.fundamentalWeilFactorSet new
  let s : W.Section := β.canonicalSection
  have hs1 : s 1 = 1 := β.canonicalSection_one
  let eM := ClassFormation.subgroupRestrictionKernelEquiv F new T.galHom.ker
  let W_H := (W.restrict T.galHom.ker).relabel eM (new.subgroupGalEquiv T.galHom.ker).symm
  have hWH : cf.IsWeilExtension (new.subgroupLayer T.galHom.ker) W_H :=
    cf.isWeilExtension_subgroupRestriction new hW T.galHom.ker
  have htrans_coe (x : T.galHom.ker.comap W.rightHom) :
      ((extensionTransfer W_H x).toAdd : F.toRep.V) =
        ((extensionTransfer (W.restrict T.galHom.ker) x).toAdd : F.toRep.V) :=
    ClassFormation.extensionTransfer_subgroupRestriction_coe W T.galHom.ker x
  let S_gal := GroupExtension.ofSurjective T.galHom_surjective
  let σ : S_gal.Section := TauCeti.GroupExtension.normalizeSection S_gal.surjInvRightHom
  have hσ1 : σ 1 = 1 := TauCeti.GroupExtension.normalizeSection_one _
  have hright_σ (γ : old.Gal) : T.galHom (σ γ) = γ := by
    simpa only [S_gal, GroupExtension.ofSurjective_rightHom] using σ.rightHom_section γ
  let tilde_σ (γ : old.Gal) : cf.FundamentalWeilGroup new := s (σ γ)
  have hmem_w (γ₁ γ₂ : old.Gal) :
      tilde_σ γ₁ * tilde_σ γ₂ * (tilde_σ (γ₁ * γ₂))⁻¹ ∈ T.galHom.ker.comap W.rightHom := by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker]
    simp only [tilde_σ, map_mul, map_inv, s.rightHom_section, hright_σ, mul_inv_cancel]
  let w (γ₁ γ₂ : old.Gal) : T.galHom.ker.comap W.rightHom := ⟨_, hmem_w γ₁ γ₂⟩
  let c_fun (p : old.Gal × old.Gal) : F.level old.top :=
    (T.upperGroundEquiv F).symm (hWH.weilTransferHom (w p.1 p.2)).toAdd
  have hc_coe (γ₁ γ₂ : old.Gal) :
      (c_fun (γ₁, γ₂) : F.toRep.V) =
        ((extensionTransfer (W.restrict T.galHom.ker) (w γ₁ γ₂)).toAdd : F.toRep.V) := by
    rw [T.upperGroundEquiv_symm_apply_coe F, hWH.weilTransferHom_apply_coe, htrans_coe]
  have hc_mem : c_fun ∈ groupCohomology.cocycles₂ (old.rep F) := by
    rw [groupCohomology.mem_cocycles₂_def]; intro γ₁ γ₂ γ₃
    have hw_id : MulAut.conjNormal (tilde_σ γ₁) (w γ₂ γ₃) * w γ₁ (γ₂ * γ₃) =
        w γ₁ γ₂ * w (γ₁ * γ₂) γ₃ := by
      apply Subtype.ext; simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, w]; group
    have htr := congrArg
      (fun z ↦ ((extensionTransfer (W.restrict T.galHom.ker) z).toAdd : F.toRep.V)) hw_id
    simp only [map_mul, toAdd_mul, Submodule.coe_add,
      extensionTransfer_restrict_conj W hW.inducesAction T.galHom.ker (tilde_σ γ₁) (w γ₂ γ₃)] at htr
    have hact_coe : (((W.rightHom (tilde_σ γ₁) •
        extensionTransfer (W.restrict T.galHom.ker) (w γ₂ γ₃)).toAdd : F.level new.top) :
          F.toRep.V) = (((old.rep F).ρ γ₁ (c_fun (γ₂, γ₃)) : F.level old.top) : F.toRep.V) := by
      rw [show W.rightHom (tilde_σ γ₁) = σ γ₁ from s.rightHom_section (σ γ₁)]
      have hint_coe := congrArg Subtype.val
        (Rep.hom_comm_apply (T.repHom F) (σ γ₁) (c_fun (γ₂, γ₃)))
      have hres : ((Rep.res T.galHom (old.rep F)).ρ (σ γ₁) (c_fun (γ₂, γ₃))) =
          (old.rep F).ρ γ₁ (c_fun (γ₂, γ₃)) := by
        change (old.rep F).ρ (T.galHom (σ γ₁)) (c_fun (γ₂, γ₃)) = _; rw [hright_σ]
      rw [hres, T.repHom_hom_apply_coe F] at hint_coe
      rw [hint_coe, NormalLayer.toAdd_gal_smul]
      congr 2; apply Subtype.ext; rw [T.repHom_hom_apply_coe F, hc_coe]
    apply Subtype.ext
    rw [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_sub, ZeroMemClass.coe_zero,
      ← hact_coe, hc_coe, hc_coe, hc_coe]
    linear_combination (norm := abel) htr
  let c_old : groupCohomology.cocycles₂ (old.rep F) := ⟨c_fun, hc_mem⟩
  have hclass_old : groupCohomology.H2π (old.rep F) c_old = cf.fundamentalClass old := by
    apply T.cohomologyInfl_injective F 1 (fun i hi ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.1 hi; exact cf.subsingleton_h1 _)
    rw [cf.fundamentalClass_infl T]
    change (T.cohomologyInfl F 2).hom (groupCohomology.H2π (old.rep F) c_old) = _
    rw [LayerRefinement.cohomologyInfl_def, ← ModuleCat.comp_apply,
      groupCohomology.H2π_comp_map, ModuleCat.comp_apply,
      ← cf.cohomologyClass_fundamentalWeilFactorSet new,
      NormalLayer.multiplicativeLevelTopH2Iso_hom_cohomologyClass,
      ← map_nsmul, groupCohomology.H2π_eq_iff]
    have hmem_ψ (g : new.Gal) : tilde_σ (T.galHom g) * (s g)⁻¹ ∈ T.galHom.ker.comap W.rightHom := by
      rw [Subgroup.mem_comap, MonoidHom.mem_ker]
      simp only [tilde_σ, map_mul, map_inv, s.rightHom_section, hright_σ, mul_inv_cancel]
    let ψ (g : new.Gal) : T.galHom.ker.comap W.rightHom := ⟨_, hmem_ψ g⟩
    let φ₁ (g : new.Gal) : F.level new.top :=
      (extensionTransfer (W.restrict T.galHom.ker) (ψ g)).toAdd
    let c_β := new.factorSetToLayerCocycle F β
    let φ₂ (g : new.Gal) : F.level new.top := ∑ n : T.galHom.ker, (c_β (n, g) - c_β (g, n))
    refine ⟨φ₁ + φ₂, funext fun ⟨g₁, g₂⟩ ↦ ?_⟩
    have hw_ψ : w (T.galHom g₁) (T.galHom g₂) =
        ψ g₁ * MulAut.conjNormal (s g₁) (ψ g₂) *
          (W.restrict T.galHom.ker).inl (β (g₁, g₂)) * (ψ (g₁ * g₂))⁻¹ := by
      apply Subtype.ext
      have hsec : W.inl (β (g₁, g₂)) =
          (s g₁ : cf.FundamentalWeilGroup new) * s g₂ * (s (g₁ * g₂))⁻¹ := by
        have := TauCeti.GroupExtension.inl_factorSet s hs1
          (TauCeti.FactorSet.inducesAction_groupExtension β) g₁ g₂
        rwa [TauCeti.GroupExtension.factorSet_canonicalSection] at this
      simp only [w, ψ, tilde_σ, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply,
        GroupExtension.restrict_inl, hsec, map_mul T.galHom]; group
    have htr_ψ := congrArg (fun z ↦ (extensionTransfer (W.restrict T.galHom.ker) z).toAdd) hw_ψ
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv,
      extensionTransfer_restrict_conj W hW.inducesAction T.galHom.ker (s g₁) (ψ g₂),
      s.rightHom_section] at htr_ψ
    have hinl_β : (extensionTransfer (W.restrict T.galHom.ker)
        ((W.restrict T.galHom.ker).inl (β (g₁, g₂)))).toAdd =
        ∑ n : T.galHom.ker, (new.rep F).ρ (n : new.Gal) (c_β (g₁, g₂)) := by
      have hinl_eq : (W.restrict T.galHom.ker).inl (β (g₁, g₂)) = W_H.inl (eM.symm (β (g₁, g₂))) :=
        Subtype.ext (by simp [W_H])
      have hcoe1 : (((extensionTransfer (W.restrict T.galHom.ker)
          ((W.restrict T.galHom.ker).inl (β (g₁, g₂)))).toAdd : F.level new.top) : F.toRep.V) =
          ((hWH.weilTransferHom (W_H.inl (eM.symm (β (g₁, g₂))))).toAdd : F.toRep.V) := by
        rw [hWH.weilTransferHom_apply_coe, htrans_coe, hinl_eq]
      rw [hWH.weilTransferHom_inl, toAdd_ofAdd, NormalLayer.norm_apply_coe] at hcoe1
      apply Subtype.ext; rw [hcoe1, Submodule.coe_sum]
      refine Fintype.sum_equiv (new.subgroupGalEquiv T.galHom.ker) _ _ fun γ ↦ ?_
      induction γ using QuotientGroup.induction_on with
      | H u =>
        rw [MulEquiv.coe_toEquiv, new.subgroupGalEquiv_apply_coe, LayerRestriction.galHom_mk,
          NormalLayer.rep_ρ_mk_apply_coe, NormalLayer.rep_ρ_mk_apply_coe, Subgroup.coe_inclusion,
          ← ClassFormation.coe_toAdd_subgroupRestrictionKernelEquiv F new T.galHom.ker,
          MulEquiv.apply_symm_apply, NormalLayer.factorSetToLayerCocycle_apply]
    have hmap_c : (groupCohomology.mapCocycles₂ T.galHom (T.repHom F) c_old :
        new.Gal × new.Gal → F.level new.top) (g₁, g₂) =
        (extensionTransfer (W.restrict T.galHom.ker) (w (T.galHom g₁) (T.galHom g₂))).toAdd := by
      rw [TauCeti.groupCohomology.mapCocycles₂_apply]
      change (T.repHom F).hom (c_fun (T.galHom g₁, T.galHom g₂)) = _
      exact Subtype.ext (by rw [T.repHom_hom_apply_coe F, hc_coe])
    have hsum_β := subgroupNorm_cocycle_eq_nsmul_add_d₁₂ T c_β g₁ g₂
    have hnsmul_β : ((T.relativeDegree • c_β : groupCohomology.cocycles₂ (new.rep F)) :
        new.Gal × new.Gal → F.level new.top) (g₁, g₂) = T.relativeDegree • c_β (g₁, g₂) := rfl
    rw [groupCohomology.d₁₂_hom_apply, Pi.sub_apply, hmap_c, htr_ψ, hinl_β, hsum_β,
      NormalLayer.toAdd_gal_smul]
    change (new.rep F).ρ g₁ (φ₁ g₂ + φ₂ g₂) - (φ₁ (g₁ * g₂) + φ₂ (g₁ * g₂)) + (φ₁ g₁ + φ₂ g₁) =
      φ₁ g₁ + (new.rep F).ρ g₁ (φ₁ g₂) +
        (T.relativeDegree • c_β (g₁, g₂) + groupCohomology.d₁₂ (new.rep F) φ₂ (g₁, g₂)) +
        -φ₁ (g₁ * g₂) -
        ((T.relativeDegree • c_β : groupCohomology.cocycles₂ (new.rep F)) :
          new.Gal × new.Gal → F.level new.top) (g₁, g₂)
    rw [hnsmul_β, map_add, groupCohomology.d₁₂_hom_apply]; abel
  rw [← hclass_old, ← ModuleCat.comp_apply, groupCohomology.H2π_comp_map, ModuleCat.comp_apply]
  let σ_bar : T.abelianizedTowerExtension.Section :=
    { toFun γ := QuotientGroup.mk (σ γ)
      rightInverse_rightHom γ := by
        rw [T.abelianizedTowerExtension_rightHom, T.abelianizedTowerRightHom_mk, hright_σ] }
  have hσ_bar1 : σ_bar 1 = 1 := by simp [σ_bar, hσ1]
  rw [T.abelianizedTowerClass_eq_factorSet_cohomologyClass σ_bar hσ_bar1,
    TauCeti.FactorSet.cohomologyClass_def]
  congr 1; refine groupCohomology.cocycles₂_ext fun γ₁ γ₂ ↦ ?_
  rw [TauCeti.groupCohomology.mapCocycles₂_apply, TauCeti.FactorSet.coe_toCocycles₂]
  change (T.upperArtinRepHom cf).hom (c_fun (γ₁, γ₂)) = _
  rw [T.upperArtinRepHom_apply cf, LinearEquiv.apply_symm_apply,
    hWH.artinMap_weilTransferHom]
  have hw_right : W_H.rightHom (w γ₁ γ₂) =
      (new.subgroupGalEquiv T.galHom.ker).symm
        ⟨σ γ₁ * σ γ₂ * (σ (γ₁ * γ₂))⁻¹, by
          rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hright_σ, hright_σ, hright_σ,
            mul_inv_cancel]⟩ := by
    simp only [W_H, GroupExtension.relabel_rightHom, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom]
    congr 1; apply Subtype.ext
    rw [GroupExtension.restrict_rightHom]
    change W.rightHom (s (σ γ₁) * s (σ γ₂) * (s (σ (γ₁ * γ₂)))⁻¹) = _
    rw [map_mul, map_mul, map_inv, s.rightHom_section, s.rightHom_section, s.rightHom_section]
  rw [hw_right]
  change Additive.ofMul (Group.Abelianization.map (new.subgroupGalEquiv T.galHom.ker).toMonoidHom
      (Group.Abelianization.of ((new.subgroupGalEquiv T.galHom.ker).symm _))) = _
  rw [Group.Abelianization.map_of, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  congr 1; apply T.abelianizedTowerExtension.inl_injective
  rw [TauCeti.GroupExtension.inl_factorSet σ_bar hσ_bar1 T.inducesAction_abelianizedTowerExtension,
    T.abelianizedTowerExtension_inl, T.abelianizedTowerInl_of]
  change QuotientGroup.mk (σ γ₁ * σ γ₂ * (σ (γ₁ * γ₂))⁻¹) =
    QuotientGroup.mk (σ γ₁) * QuotientGroup.mk (σ γ₂) * (QuotientGroup.mk (σ (γ₁ * γ₂)))⁻¹
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]

end Shafarevich

section TowerWitnesses

attribute [local instance] LayerRefinement.kerAbelianizationAction

private theorem abelianizedTower_of_top_eq_ground_of_degree_eq_two (cf : ClassFormation F)
    (old new : NormalLayer G) (T : LayerRefinement old new) (hold_eq : old.top = old.ground)
    (hdeg_new : new.degree = 2) :
    Nontrivial (Group.Abelianization T.galHom.ker) ∧
      Nontrivial (new.Gal ⧸ (⁅T.galHom.ker, T.galHom.ker⁆ : Subgroup new.Gal)) ∧
      (T.upperArtinRepHom cf).hom ≠ 0 ∧
      T.abelianizedTowerClass = 0 ∧
      Nonempty T.abelianizedTowerExtension.Splitting := by
  have hdeg_old : old.degree = 1 := old.degree_eq_one_of_top_eq_ground hold_eq
  have _ : Subsingleton old.Gal :=
    Finite.card_le_one_iff_subsingleton.mp (by rw [← old.degree_eq_natCard_gal, hdeg_old])
  have hker_top : T.galHom.ker = ⊤ := eq_top_iff.mpr fun g _ ↦ Subsingleton.elim (T.galHom g) 1
  have hcard_ker : Nat.card T.galHom.ker = 2 := by
    rw [hker_top, Subgroup.card_top, ← new.degree_eq_natCard_gal, hdeg_new]
  have hnab : Nontrivial (Group.Abelianization T.galHom.ker) :=
    nontrivial_abelianization_of_natCard_prime (hcard_ker ▸ Nat.prime_two)
  obtain ⟨a, ha⟩ := @exists_ne _ hnab 1
  have hquot : Nontrivial (new.Gal ⧸ (⁅T.galHom.ker, T.galHom.ker⁆ : Subgroup new.Gal)) :=
    T.injective_abelianizedTowerInl.nontrivial
  have hart_ne : (T.upperArtinRepHom cf).hom ≠ 0 := fun h0 ↦ by
    obtain ⟨x, hx⟩ := T.surjective_upperArtinRepHom cf (Additive.ofMul a)
    have hzero : (T.upperArtinRepHom cf).hom x = 0 := by rw [h0]; rfl
    exact ha (Additive.ofMul.injective (hx.symm.trans hzero))
  have hcls0 : T.abelianizedTowerClass = 0 := by
    rw [← cf.map_upperArtinRepHom_fundamentalClass T]
    have _ := old.subsingleton_H_succ_of_top_eq_ground F hold_eq 1
    have hf0 : cf.fundamentalClass old = 0 := Subsingleton.elim _ _
    rw [hf0, map_zero]
  exact ⟨hnab, hquot, hart_ne, hcls0,
    T.nonempty_splitting_abelianizedTowerExtension_iff.mpr hcls0⟩

/-- **Positive `[Nontrivial]` splitting witness** at the real archimedean place of `ℚ`: refining
the trivial layer over `ℚ_∞ = ℝ` by the quadratic layer `ℂ/ℝ` yields nontrivial `Abelianization N`,
nontrivial `new.Gal ⧸ ⁅N, N⁆`, nonzero `upperArtinRepHom`, and vanishing `abelianizedTowerClass`. -/
theorem abelianizedTower_realPlace_splitting :
    let cf := infiniteClassFormationOfIsReal Rat.infinitePlace Rat.isReal_infinitePlace
    let old := NormalLayer.ofOpenNormal
      (⊤ : OpenNormalSubgroup (AbsoluteGaloisGroup Rat.infinitePlace.Completion))
    let new := NormalLayer.ofOpenNormal
      (realOpenNormalSubgroup Rat.infinitePlace Rat.isReal_infinitePlace)
    let T : LayerRefinement old new := LayerRefinement.ofOpenNormal le_top
    Nontrivial (Group.Abelianization T.galHom.ker) ∧
      Nontrivial (new.Gal ⧸ (⁅T.galHom.ker, T.galHom.ker⁆ : Subgroup new.Gal)) ∧
      (T.upperArtinRepHom cf).hom ≠ 0 ∧
      T.abelianizedTowerClass = 0 ∧
      Nonempty T.abelianizedTowerExtension.Splitting :=
  abelianizedTower_of_top_eq_ground_of_degree_eq_two _ _ _ (LayerRefinement.ofOpenNormal le_top)
    ((NormalLayer.top_ofOpenNormal ⊤).trans (NormalLayer.ground_ofOpenNormal ⊤).symm)
    (degree_realLayer Rat.infinitePlace Rat.isReal_infinitePlace)

/-- Index-two open normal subgroup `⟨2⟩ ≤ Multiplicative (ZMod 4)` of the discrete cyclic group of
order four. -/
def cyclicFourEvenSubgroup : OpenNormalSubgroup (Multiplicative (ZMod 4)) where
  toSubgroup := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
  isOpen' := isOpen_discrete _
  isNormal' := inferInstance

/-- Unfolded formula for `cyclicFourEvenSubgroup`. -/
theorem cyclicFourEvenSubgroup_def :
    cyclicFourEvenSubgroup =
      { toSubgroup := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
        isOpen' := isOpen_discrete _
        isNormal' := inferInstance } := (rfl)

/-- Membership characterization of `cyclicFourEvenSubgroup`. -/
@[simp, grind =]
theorem mem_cyclicFourEvenSubgroup_iff (x : Multiplicative (ZMod 4)) :
    x ∈ cyclicFourEvenSubgroup ↔ x ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) :=
  Iff.rfl

/-- **Negative `[Nontrivial]` non-splitting witness** on the cyclic group of order four: refining
the quadratic quotient `ℤ/4ℤ ⧸ 2ℤ/4ℤ` by the full cyclic layer `ℤ/4ℤ` produces a nontrivial
abelianized tower extension `1 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 1` that does not split (`e ≠ 0`). -/
theorem not_nonempty_splitting_cyclicFourTower :
    let old := NormalLayer.ofOpenNormal cyclicFourEvenSubgroup
    let new := NormalLayer.ofOpenNormal (⊥ : OpenNormalSubgroup (Multiplicative (ZMod 4)))
    let T : LayerRefinement old new := LayerRefinement.ofOpenNormal bot_le
    Nontrivial (Group.Abelianization T.galHom.ker) ∧
      Nontrivial (new.Gal ⧸ (⁅T.galHom.ker, T.galHom.ker⁆ : Subgroup new.Gal)) ∧
      ¬ Nonempty T.abelianizedTowerExtension.Splitting ∧
      T.abelianizedTowerClass ≠ 0 := by
  let old := NormalLayer.ofOpenNormal cyclicFourEvenSubgroup
  let new := NormalLayer.ofOpenNormal (⊥ : OpenNormalSubgroup (Multiplicative (ZMod 4)))
  let T : LayerRefinement old new := LayerRefinement.ofOpenNormal bot_le
  let mk (k : ZMod 4) : new.Gal :=
    QuotientGroup.mk (⟨Multiplicative.ofAdd k,
      (NormalLayer.ground_ofOpenNormal
        (⊥ : OpenNormalSubgroup (Multiplicative (ZMod 4)))).symm ▸ trivial⟩ : new.ground)
  let g1 : new.Gal := mk 1
  let g2 : new.Gal := mk 2
  have hg2_eq_sq : g1 * g1 = g2 := by
    rw [← QuotientGroup.mk_mul]; exact congrArg QuotientGroup.mk (Subtype.ext (by decide))
  have hg2_ne_one : g2 ≠ 1 := fun h ↦ by
    have h1 := congrArg
      (NormalLayer.galOfOpenNormalEquiv (⊥ : OpenNormalSubgroup (Multiplicative (ZMod 4)))) h
    rw [NormalLayer.galOfOpenNormalEquiv_mk, map_one, QuotientGroup.eq_one_iff] at h1
    exact absurd (Subgroup.mem_bot.mp h1) (by decide)
  have hg2_ker : g2 ∈ T.galHom.ker := by
    rw [MonoidHom.mem_ker, LayerRefinement.galHom_ofOpenNormal_mk_eq_one_iff bot_le,
      mem_cyclicFourEvenSubgroup_iff]
    exact Subgroup.mem_zpowers (Multiplicative.ofAdd (2 : ZMod 4))
  have _ : IsMulCommutative new.Gal := ⟨⟨fun a b ↦ by
    obtain ⟨ua, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨ub, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    exact congrArg QuotientGroup.mk (Subtype.ext (mul_comm _ _))⟩⟩
  have hcomm_bot : (⁅T.galHom.ker, T.galHom.ker⁆ : Subgroup new.Gal) = ⊥ :=
    eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun a _ b _ ↦
      Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm a b)))
  have _ : IsMulCommutative T.galHom.ker :=
    ⟨⟨fun a b ↦ Subtype.ext (mul_comm (a : new.Gal) b)⟩⟩
  have hnab : Nontrivial (Group.Abelianization T.galHom.ker) :=
    ⟨Group.Abelianization.of ⟨g2, hg2_ker⟩, 1, fun h ↦ hg2_ne_one <|
      congrArg Subtype.val (Group.Abelianization.of_injective (h.trans (map_one _).symm))⟩
  have hquot : Nontrivial (new.Gal ⧸ (⁅T.galHom.ker, T.galHom.ker⁆ : Subgroup new.Gal)) :=
    T.injective_abelianizedTowerInl.nontrivial
  have hnosplit : ¬ Nonempty T.abelianizedTowerExtension.Splitting := by
    rintro ⟨s⟩
    set γ : old.Gal := T.galHom g1
    obtain ⟨q, hmk_g1⟩ := exists_eq_inl_mul_of_rightHom_eq T.abelianizedTowerExtension
      (show T.abelianizedTowerExtension.rightHom (QuotientGroup.mk g1) =
          T.abelianizedTowerExtension.rightHom (s γ) by
        rw [s.rightHom_splitting, T.abelianizedTowerExtension_rightHom,
          T.abelianizedTowerRightHom_mk])
    have hγ2 : γ * γ = 1 := by
      change T.galHom g1 * T.galHom g1 = 1
      rw [← map_mul, hg2_eq_sq, ← MonoidHom.mem_ker]; exact hg2_ker
    have hs2 : s γ * s γ = 1 := by
      rw [← s.toMonoidHom_apply, ← map_mul, hγ2, map_one]
    have hq2 : T.abelianizedTowerInl q * T.abelianizedTowerInl q = 1 := by
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
      change T.abelianizedTowerInl (Group.Abelianization.of n) *
        T.abelianizedTowerInl (Group.Abelianization.of n) = 1
      rw [T.abelianizedTowerInl_of, ← QuotientGroup.mk_mul]
      obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (n : new.Gal)
      have hn_ker : T.galHom (QuotientGroup.mk u) = 1 := by rw [hu]; exact n.property
      rw [LayerRefinement.galHom_ofOpenNormal_mk_eq_one_iff bot_le,
        mem_cyclicFourEvenSubgroup_iff, Subgroup.mem_zpowers_iff] at hn_ker
      obtain ⟨k, hk⟩ := hn_ker
      have hu2 : u * u = 1 := Subtype.ext <| by
        change (u : Multiplicative (ZMod 4)) * u = 1
        rw [← hk, ← mul_zpow]
        have h22 : Multiplicative.ofAdd (2 : ZMod 4) * Multiplicative.ofAdd (2 : ZMod 4) = 1 := by
          decide
        rw [h22, one_zpow]
      rw [← hu, ← QuotientGroup.mk_mul, hu2, QuotientGroup.mk_one, QuotientGroup.mk_one]
    have hcomm_quot (a b : new.Gal ⧸ (⁅T.galHom.ker, T.galHom.ker⁆ : Subgroup new.Gal)) :
        a * b = b * a := by
      obtain ⟨ga, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨gb, rfl⟩ := QuotientGroup.mk_surjective b
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm]
    have hmk_g2 : (QuotientGroup.mk g2 :
        new.Gal ⧸ (⁅T.galHom.ker, T.galHom.ker⁆ : Subgroup new.Gal)) = 1 := by
      rw [← hg2_eq_sq, QuotientGroup.mk_mul, hmk_g1, T.abelianizedTowerExtension_inl,
        ← mul_assoc, mul_assoc (T.abelianizedTowerInl q), hcomm_quot (s γ), ← mul_assoc,
        hq2, one_mul, hs2]
    exact hg2_ne_one (Subgroup.mem_bot.mp (hcomm_bot ▸ (QuotientGroup.eq_one_iff g2).mp hmk_g2))
  exact ⟨hnab, hquot, hnosplit, mt T.nonempty_splitting_abelianizedTowerExtension_iff.mpr hnosplit⟩

end TowerWitnesses

end TauCeti.ClassFieldTheory
