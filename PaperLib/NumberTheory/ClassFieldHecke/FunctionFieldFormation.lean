module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldConst
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.ClassFormation

import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldHerbrand
import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldSplit
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.NumberTheory.ClassFieldTheory.Formation.InflationRestriction

/-!
# Global Function-Field Class Formation

Constructs the global class formation `ffGlobalClassFormation hK : ClassFormation
(ffGlobalFormation hK)` for any global function field `K / Fq` by splitting every degree-2
idele-class cohomology class in a finite constant-field extension and descending `constInv`.

## Main declarations

* `TauCeti.FunctionField.ffGlobalClassFormation`: the global function-field class formation.
* `TauCeti.FunctionField.ffGlobalClassFormation_inv_constLayer`: compatibility of the global
  invariant map with `constInv` on every constant-field layer.
* `TauCeti.FunctionField.ffGlobalClassFormation_inv_constClass`: evaluation on `constClass`.
-/

public noncomputable section

open CategoryTheory TauCeti TauCeti.ClassFieldTheory IntermediateField
open scoped RestrictedProduct ValuativeRel

namespace TauCeti.FunctionField

/-! ### 1. Functorial cohomology maps between normal layers -/

section LayerMap

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

private def layerGalHom {A B : NormalLayer G} (hg : B.ground ≤ A.ground) (ht : B.top ≤ A.top) :
    B.Gal →* A.Gal :=
  QuotientGroup.map B.relativeTop A.relativeTop
    (Subgroup.inclusion (OpenSubgroup.toSubgroup_le.2 hg)) fun ⟨_, _⟩ h ↦
      Subgroup.mem_subgroupOf.2 (ht (Subgroup.mem_subgroupOf.1 h))

@[simp]
private theorem layerGalHom_mk {A B : NormalLayer G} (hg : B.ground ≤ A.ground) (ht : B.top ≤ A.top)
    (u : B.ground) :
    layerGalHom hg ht (QuotientGroup.mk u) = QuotientGroup.mk ⟨(u : G), hg u.property⟩ := rfl

private def layerRepHom (F : Formation G) {A B : NormalLayer G} (hg : B.ground ≤ A.ground)
    (ht : B.top ≤ A.top) : Rep.res (layerGalHom hg ht) (A.rep F) ⟶ B.rep F :=
  Rep.ofHom
    { toLinearMap := Submodule.inclusion (F.level_antitone ht)
      isIntertwining' := fun γ ↦ LinearMap.ext fun a ↦ by
        induction γ using QuotientGroup.induction_on with | H u =>
        refine Subtype.ext ?_
        change (((B.rep F).ρ (QuotientGroup.mk u)
            (Submodule.inclusion (F.level_antitone ht) a) : F.level B.top) : F.toRep.V) =
          (((A.rep F).ρ (layerGalHom hg ht (QuotientGroup.mk u)) a : F.level A.top) : F.toRep.V)
        rw [layerGalHom_mk, B.rep_ρ_mk_apply_coe, A.rep_ρ_mk_apply_coe, Submodule.coe_inclusion] }

private def layerMap (F : Formation G) {A B : NormalLayer G} (hg : B.ground ≤ A.ground)
    (ht : B.top ≤ A.top) : A.H F 2 →+ B.H F 2 :=
  (groupCohomology.map (layerGalHom hg ht) (layerRepHom F hg ht) 2).hom.toAddMonoidHom

private theorem layerMap_refl (F : Formation G) (A : NormalLayer G) (x : A.H F 2) :
    layerMap F le_rfl le_rfl x = x := by
  have hfg : layerGalHom (A := A) (B := A) le_rfl le_rfl = MonoidHom.id A.Gal :=
    MonoidHom.ext fun γ ↦ QuotientGroup.induction_on γ fun _ ↦ rfl
  have hφψ : (layerRepHom F (A := A) (B := A) le_rfl le_rfl).hom.toLinearMap =
      (𝟙 (A.rep F) : A.rep F ⟶ A.rep F).hom.toLinearMap :=
    LinearMap.ext fun _ ↦ Subtype.ext rfl
  have h := groupCohomology.map_congr hfg hφψ 2
  change (groupCohomology.map _ _ 2).hom x = x
  rw [h, groupCohomology.map_id]; rfl

private theorem layerMap_comp (F : Formation G) {A B C : NormalLayer G}
    (hg₁ : B.ground ≤ A.ground) (ht₁ : B.top ≤ A.top)
    (hg₂ : C.ground ≤ B.ground) (ht₂ : C.top ≤ B.top) (x : A.H F 2) :
    layerMap F hg₂ ht₂ (layerMap F hg₁ ht₁ x) =
      layerMap F (hg₂.trans hg₁) (ht₂.trans ht₁) x := by
  have hfg : layerGalHom (hg₂.trans hg₁) (ht₂.trans ht₁) =
      (layerGalHom hg₁ ht₁).comp (layerGalHom hg₂ ht₂) :=
    MonoidHom.ext fun γ ↦ QuotientGroup.induction_on γ fun _ ↦ rfl
  have hφψ : (layerRepHom F (hg₂.trans hg₁) (ht₂.trans ht₁)).hom.toLinearMap =
      ((Rep.resFunctor (layerGalHom hg₂ ht₂)).map (layerRepHom F hg₁ ht₁) ≫
        layerRepHom F hg₂ ht₂).hom.toLinearMap :=
    LinearMap.ext fun _ ↦ Subtype.ext rfl
  have h1 := groupCohomology.map_congr hfg hφψ 2
  change (groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2).hom x = _
  rw [← groupCohomology.map_comp, ← h1]; rfl

private theorem layerMap_injective_of_eq (F : Formation G) {A B : NormalLayer G}
    (hg : A.ground = B.ground) (ht : A.top = B.top) :
    Function.Injective (layerMap F hg.ge ht.ge) := fun x y hxy ↦ by
  have h := congrArg (layerMap F hg.le ht.le) hxy
  rwa [layerMap_comp, layerMap_comp, layerMap_refl, layerMap_refl] at h

private theorem cohomologyInfl_eq_layerMap (F : Formation G) {old new : NormalLayer G}
    (T : LayerRefinement old new) (x : old.H F 2) :
    T.cohomologyInfl F 2 x = layerMap F T.same_ground.ge T.top_le x := by
  rw [LayerRefinement.cohomologyInfl_def]
  have hfg : T.galHom = layerGalHom T.same_ground.ge T.top_le :=
    MonoidHom.ext fun γ ↦ QuotientGroup.induction_on γ fun u ↦ by
      rw [LayerRefinement.galHom_mk, layerGalHom_mk]; rfl
  have hφψ : (T.repHom F).hom.toLinearMap =
      (layerRepHom F T.same_ground.ge T.top_le).hom.toLinearMap :=
    LinearMap.ext fun a ↦ Subtype.ext (T.repHom_hom_apply_coe F a)
  exact congrArg (fun f ↦ f.hom x) (groupCohomology.map_congr hfg hφψ 2)

private theorem cohomologyRes_eq_layerMap (F : Formation G) {small big : NormalLayer G}
    (R : LayerRestriction small big) (x : big.H F 2) :
    R.cohomologyRes F 2 x = layerMap F R.ground_le R.same_top.le x := by
  rw [LayerRestriction.cohomologyRes_def]
  have hfg : R.galHom = layerGalHom R.ground_le R.same_top.le :=
    MonoidHom.ext fun γ ↦ QuotientGroup.induction_on γ fun u ↦ by
      rw [LayerRestriction.galHom_mk, layerGalHom_mk]; rfl
  have hφψ : (R.repIso F).inv.hom.toLinearMap =
      (layerRepHom F R.ground_le R.same_top.le).hom.toLinearMap :=
    LinearMap.ext fun a ↦ Subtype.ext (R.repIso_inv_apply_coe F a)
  exact congrArg (fun f ↦ f.hom x) (groupCohomology.map_congr hfg hφψ 2)

private theorem layerMap_eq_zero_of_eq (F : Formation G) {A B : NormalLayer G}
    (hg : A.ground = B.ground) (ht : A.top = B.top) {x : A.H F 2} :
    layerMap F hg.ge ht.ge x = 0 ↔ x = 0 :=
  ⟨fun h ↦ layerMap_injective_of_eq F hg ht (h.trans (map_zero _).symm), fun h ↦ h ▸ map_zero _⟩

private theorem layerMap_eq_of_eq (F : Formation G) {A B : NormalLayer G}
    (hg : B.ground ≤ A.ground) (ht : B.top ≤ A.top) {x y : A.H F 2} (h : x = y) :
    layerMap F hg ht x = layerMap F hg ht y := congrArg _ h

private theorem layerMap_cast_dom (F : Formation G) {A A' B : NormalLayer G} (hA : A = A')
    (hg : B.ground ≤ A.ground) (ht : B.top ≤ A.top)
    (hg' : B.ground ≤ A'.ground) (ht' : B.top ≤ A'.top) (x : A.H F 2) :
    layerMap F hg' ht' (hA ▸ x) = layerMap F hg ht x := by
  subst hA; rfl

end LayerMap

/-! ### 2. Constant-field compositum and base change of layers -/

section ConstBaseChange

variable {Fq K : Type} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

private theorem constRestrict_eq_layerMap (hK : IsFunctionField Fq K)
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)} (hW : W' ≤ W)
    {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hdeg : constDeg hK W' * m = constDeg hK W * n)
    (y : (constLayer hK W n hn).H (ffGlobalFormation hK) 2) :
    groupCohomology.map (constRestrictGalHom hK hW hn hm hdeg)
        (constRestrictRepHom hK hW hn hm hdeg) 2 y =
      layerMap (ffGlobalFormation hK) (constLayer_ground_le hK hW hn hm)
        (constLayer_top_le_of_le hK hW hn hm hdeg) y := by
  have hfg : constRestrictGalHom hK hW hn hm hdeg =
      layerGalHom (constLayer_ground_le hK hW hn hm)
        (constLayer_top_le_of_le hK hW hn hm hdeg) :=
    MonoidHom.ext fun γ ↦ QuotientGroup.induction_on γ fun u ↦ by
      rw [constRestrictGalHom_mk, layerGalHom_mk]
  have hφψ : (constRestrictRepHom hK hW hn hm hdeg).hom.toLinearMap =
      (layerRepHom (ffGlobalFormation hK) (constLayer_ground_le hK hW hn hm)
        (constLayer_top_le_of_le hK hW hn hm hdeg)).hom.toLinearMap :=
    LinearMap.ext fun a ↦ Subtype.ext (constRestrictRepHom_apply_coe hK hW hn hm hdeg a)
  exact congrArg (fun f ↦ f.hom y) (groupCohomology.map_congr hfg hφψ 2)

private def constJoin (hK : IsFunctionField Fq K) (Lay : NormalLayer (AbsoluteGaloisGroup K))
    (n : ℕ) (hn : n ≠ 0) : NormalLayer (AbsoluteGaloisGroup K) where
  ground := Lay.ground
  top := Lay.top ⊓ (constLayer hK Lay.ground n hn).top
  top_le_ground := inf_le_left.trans Lay.top_le_ground
  normal := ⟨fun _ hv w ↦ Subgroup.mem_subgroupOf.2
    ⟨Lay.conj_mem_top w.property (Subgroup.mem_subgroupOf.1 hv).1,
      (constLayer hK Lay.ground n hn).conj_mem_top w.property (Subgroup.mem_subgroupOf.1 hv).2⟩⟩

private theorem ground_constJoin (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    (constJoin hK Lay n hn).ground = Lay.ground := rfl

private theorem constJoin_refinement_left (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    LayerRefinement Lay (constJoin hK Lay n hn) := ⟨rfl, inf_le_left⟩

private theorem constJoin_refinement_right (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    LayerRefinement (constLayer hK Lay.ground n hn) (constJoin hK Lay n hn) := ⟨rfl, inf_le_right⟩

private def constBaseChange (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    NormalLayer (AbsoluteGaloisGroup K) :=
  (constJoin hK Lay n hn).subgroupLayer (constJoin_refinement_right hK Lay n hn).galHom.ker

private theorem ground_constBaseChange (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    (constBaseChange hK Lay n hn).ground = (constLayer hK Lay.ground n hn).top := by
  ext g
  rw [constBaseChange, ← OpenSubgroup.mem_toSubgroup, NormalLayer.ground_subgroupLayer,
    NormalLayer.mem_subgroupGround]
  constructor
  · rintro ⟨hg, hker⟩
    exact ((constJoin_refinement_right hK Lay n hn).galHom_mk_eq_one_iff ⟨g, hg⟩).1 hker
  · intro hg
    have hg' : g ∈ (constJoin hK Lay n hn).ground :=
      (constLayer hK Lay.ground n hn).top_le_ground hg
    exact ⟨hg', ((constJoin_refinement_right hK Lay n hn).galHom_mk_eq_one_iff ⟨g, hg'⟩).2 hg⟩

private theorem top_constBaseChange (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    (constBaseChange hK Lay n hn).top = Lay.top ⊓ (constLayer hK Lay.ground n hn).top :=
  NormalLayer.top_subgroupLayer _ _

private theorem constBaseChange_ground_le (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    (constBaseChange hK Lay n hn).ground ≤ Lay.ground := by
  rw [ground_constBaseChange]; exact (constLayer hK Lay.ground n hn).top_le_ground

private theorem constBaseChange_top_le (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    (constBaseChange hK Lay n hn).top ≤ Lay.top := by
  rw [top_constBaseChange]; exact inf_le_left

private def baseChangeMap (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    Lay.H (ffGlobalFormation hK) 2 →+ (constBaseChange hK Lay n hn).H (ffGlobalFormation hK) 2 :=
  layerMap (ffGlobalFormation hK) (constBaseChange_ground_le hK Lay n hn)
    (constBaseChange_top_le hK Lay n hn)

private theorem baseChangeMap_eq_res_infl (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0)
    (x : Lay.H (ffGlobalFormation hK) 2) :
    baseChangeMap hK Lay n hn x =
      ((constJoin hK Lay n hn).subgroupRestriction
        (constJoin_refinement_right hK Lay n hn).galHom.ker).cohomologyRes
          (ffGlobalFormation hK) 2
          ((constJoin_refinement_left hK Lay n hn).cohomologyInfl (ffGlobalFormation hK) 2 x) := by
  rw [cohomologyInfl_eq_layerMap, cohomologyRes_eq_layerMap, layerMap_comp]; rfl

private theorem baseChangeMap_eq_zero_iff (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0)
    (x : Lay.H (ffGlobalFormation hK) 2) :
    baseChangeMap hK Lay n hn x = 0 ↔
      ∃ y : (constLayer hK Lay.ground n hn).H (ffGlobalFormation hK) 2,
        (constJoin_refinement_right hK Lay n hn).cohomologyInfl (ffGlobalFormation hK) 2 y =
          (constJoin_refinement_left hK Lay n hn).cohomologyInfl (ffGlobalFormation hK) 2 x := by
  rw [baseChangeMap_eq_res_infl]
  have hex := (constJoin_refinement_right hK Lay n hn).range_cohomologyInfl_eq_ker_cohomologyRes
    (ffGlobalFormation hK) 1 fun i hi ↦ Nat.lt_one_iff.1 hi ▸ subsingleton_h1_ffGlobalFormation hK _
  exact (SetLike.ext_iff.1 hex _).symm

private theorem layerGalHom_constBaseChange_injective (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    Function.Injective (layerGalHom (constBaseChange_ground_le hK Lay n hn)
      (constBaseChange_top_le hK Lay n hn)) := by
  refine (injective_iff_map_eq_one _).2 fun γ hγ ↦ ?_
  induction γ using QuotientGroup.induction_on with | H u =>
  rw [layerGalHom_mk, QuotientGroup.eq_one_iff] at hγ
  rw [QuotientGroup.eq_one_iff, NormalLayer.relativeTop, Subgroup.mem_subgroupOf,
    OpenSubgroup.mem_toSubgroup, top_constBaseChange]
  refine ⟨Subgroup.mem_subgroupOf.1 hγ,
    (SetLike.ext_iff.1 (ground_constBaseChange hK Lay n hn) _).1 u.property⟩

private theorem baseChangeMap_dvd_eq_zero (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hdvd : n ∣ m)
    {x : Lay.H (ffGlobalFormation hK) 2} (hx : baseChangeMap hK Lay n hn x = 0) :
    baseChangeMap hK Lay m hm x = 0 := by
  have htop : (constLayer hK Lay.ground m hm).top ≤ (constLayer hK Lay.ground n hn).top :=
    (constLayer_refinement hK Lay.ground hn hm hdvd).top_le
  have hg : (constBaseChange hK Lay m hm).ground ≤ (constBaseChange hK Lay n hn).ground := by
    rw [ground_constBaseChange, ground_constBaseChange]; exact htop
  have ht : (constBaseChange hK Lay m hm).top ≤ (constBaseChange hK Lay n hn).top := by
    rw [top_constBaseChange, top_constBaseChange]; exact inf_le_inf_left Lay.top htop
  have hcomp : baseChangeMap hK Lay m hm x =
      layerMap (ffGlobalFormation hK) hg ht (baseChangeMap hK Lay n hn x) :=
    (layerMap_comp (ffGlobalFormation hK) _ _ hg ht x).symm
  rw [hcomp, hx, map_zero]

private theorem baseChangeMap_mul_of_comp_eq_zero (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) {n₁ n₂ : ℕ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    {x : Lay.H (ffGlobalFormation hK) 2}
    (hx : baseChangeMap hK (constBaseChange hK Lay n₁ hn₁) n₂ hn₂
      (baseChangeMap hK Lay n₁ hn₁ x) = 0) :
    baseChangeMap hK Lay (n₁ * n₂) (mul_ne_zero hn₁ hn₂) x = 0 := by
  have hg : (constBaseChange hK (constBaseChange hK Lay n₁ hn₁) n₂ hn₂).ground =
      (constBaseChange hK Lay (n₁ * n₂) (mul_ne_zero hn₁ hn₂)).ground := by
    rw [ground_constBaseChange, ground_constBaseChange, ground_constBaseChange,
      constLayer_top_constLayer]
  have ht : (constBaseChange hK (constBaseChange hK Lay n₁ hn₁) n₂ hn₂).top =
      (constBaseChange hK Lay (n₁ * n₂) (mul_ne_zero hn₁ hn₂)).top := by
    rw [top_constBaseChange, top_constBaseChange, top_constBaseChange,
      ground_constBaseChange, constLayer_top_constLayer, inf_assoc]
    congr 1; exact inf_eq_right.2 (constLayer_refinement hK Lay.ground hn₁ (mul_ne_zero hn₁ hn₂)
      (dvd_mul_right n₁ n₂)).top_le
  refine (layerMap_eq_zero_of_eq (ffGlobalFormation hK) hg.symm ht.symm).1 ?_
  rw [← hx, baseChangeMap, baseChangeMap, baseChangeMap, layerMap_comp, layerMap_comp]

private theorem res_comap_baseChangeMap_eq_zero (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (H : Subgroup Lay.Gal)
    {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hdeg : constDeg hK (Lay.subgroupLayer H).ground * m = constDeg hK Lay.ground * n)
    {x : Lay.H (ffGlobalFormation hK) 2}
    (hx : baseChangeMap hK (Lay.subgroupLayer H) m hm
      ((Lay.subgroupRestriction H).cohomologyRes (ffGlobalFormation hK) 2 x) = 0) :
    ((constBaseChange hK Lay n hn).subgroupRestriction
        (H.comap (layerGalHom (constBaseChange_ground_le hK Lay n hn)
          (constBaseChange_top_le hK Lay n hn)))).cohomologyRes
        (ffGlobalFormation hK) 2 (baseChangeMap hK Lay n hn x) = 0 := by
  let φ := layerGalHom (constBaseChange_ground_le hK Lay n hn) (constBaseChange_top_le hK Lay n hn)
  have hcs_eq : ∀ {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0), a = b →
      constSubgroup Fq K a ha = constSubgroup Fq K b hb := fun _ _ h ↦ by subst h; rfl
  have hcs := hcs_eq (mul_ne_zero (constDeg_ne_zero hK _) hm)
    (mul_ne_zero (constDeg_ne_zero hK _) hn) hdeg
  have hground_eq : ((constBaseChange hK Lay n hn).subgroupLayer (H.comap φ)).ground =
      (constBaseChange hK (Lay.subgroupLayer H) m hm).ground := by
    ext g
    rw [← OpenSubgroup.mem_toSubgroup, NormalLayer.ground_subgroupLayer,
      NormalLayer.mem_subgroupGround, ground_constBaseChange hK (Lay.subgroupLayer H) m hm,
      top_constLayer, hcs]
    simp only [OpenSubgroup.mem_inf, Subgroup.mem_comap]
    constructor
    · rintro ⟨hg, hH⟩
      have hg' : g ∈ (constLayer hK Lay.ground n hn).top :=
        (SetLike.ext_iff.1 (ground_constBaseChange hK Lay n hn) g).1 hg
      rw [top_constLayer] at hg'
      refine ⟨?_, hg'.2⟩
      rw [← OpenSubgroup.mem_toSubgroup, NormalLayer.ground_subgroupLayer,
        NormalLayer.mem_subgroupGround]
      exact ⟨hg'.1, by simpa [φ, layerGalHom_mk] using hH⟩
    · rintro ⟨hgH, hgc⟩
      rw [← OpenSubgroup.mem_toSubgroup, NormalLayer.ground_subgroupLayer,
        NormalLayer.mem_subgroupGround] at hgH
      have hg' : g ∈ (constBaseChange hK Lay n hn).ground := by
        rw [ground_constBaseChange, top_constLayer]; exact ⟨hgH.1, hgc⟩
      exact ⟨hg', by simpa [φ, layerGalHom_mk] using hgH.2⟩
  have htop_eq : ((constBaseChange hK Lay n hn).subgroupLayer (H.comap φ)).top =
      (constBaseChange hK (Lay.subgroupLayer H) m hm).top := by
    ext g
    rw [NormalLayer.top_subgroupLayer, top_constBaseChange, top_constBaseChange,
      top_constLayer, top_constLayer, hcs]
    simp only [NormalLayer.top_subgroupLayer, OpenSubgroup.mem_inf]
    exact ⟨fun ⟨ht, _, hc⟩ ↦ ⟨ht, (Lay.subgroupLayer H).top_le_ground
        (by rwa [NormalLayer.top_subgroupLayer]), hc⟩,
      fun ⟨ht, _, hc⟩ ↦ ⟨ht, Lay.top_le_ground ht, hc⟩⟩
  refine (layerMap_eq_zero_of_eq (ffGlobalFormation hK) hground_eq htop_eq).1 ?_
  rw [cohomologyRes_eq_layerMap, baseChangeMap, layerMap_comp, layerMap_comp]
  rw [cohomologyRes_eq_layerMap, baseChangeMap, layerMap_comp] at hx
  exact hx

end ConstBaseChange

/-! ### 3. Prime-degree splitting theorem -/

section PrimeSplitting

variable {Fq K : Type} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

private def cyclicPiTwo (hK : IsFunctionField Fq K) (Lay : NormalLayer (AbsoluteGaloisGroup K))
    [IsCyclic Lay.Gal] (σ : Lay.Gal) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (z : (ffGlobalFormation hK).level Lay.top)
    (hz : (Lay.rep (ffGlobalFormation hK)).ρ σ z = z) : Lay.H (ffGlobalFormation hK) 2 :=
  let _ : CommGroup Lay.Gal := IsCyclic.commGroup
  Rep.FiniteCyclicGroup.groupCohomologyπEven (Lay.rep (ffGlobalFormation hK)) σ hσ 2 even_two
    ⟨z, by
      rw [LinearMap.mem_ker]
      simp only [Rep.sub_hom, Representation.IntertwiningMap.sub_toLinearMap, LinearMap.sub_apply,
        sub_eq_zero]
      exact hz⟩

private theorem groupCohomologyπEven_eq_zero_of_exists_ffIdeleNorm (hK : IsFunctionField Fq K)
    (Lay' : NormalLayer (AbsoluteGaloisGroup K)) [IsCyclic Lay'.Gal]
    (σ' : Lay'.Gal) (hσ' : ∀ g, g ∈ Subgroup.zpowers σ')
    {F' L' : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K F'] [FiniteDimensional K L']
    [Algebra F' L'] [IsScalarTower F' L' (SeparableClosure K)]
    [IsScalarTower Fq F' L'] [FiniteDimensional F' L']
    (hF' : fixedField Lay'.ground.toSubgroup = F') (hL' : fixedField Lay'.top.toSubgroup = L')
    (z' : (ffGlobalFormation hK).level Lay'.top)
    (hz'_fix : (Lay'.rep (ffGlobalFormation hK)).ρ σ' z' = z')
    (a' : FunctionFieldIdeleGroup Fq F')
    (hz' : ((z' : (ffGlobalFormation hK).level Lay'.top) : (ffGlobalFormation hK).toRep.V) =
      ffIdeleClassLevelEquiv hK hF' (.ofMul (a' : FunctionFieldIdeleClassGroup
        (hK.finite_extension (E := F')))))
    (b : FunctionFieldIdeleGroup Fq L')
    (hb : ffIdeleNorm Fq F' L' (hK.finite_extension (E := F')) b = a') :
    cyclicPiTwo hK Lay' σ' hσ' z' hz'_fix = 0 := by
  let _ : CommGroup Lay'.Gal := IsCyclic.commGroup
  unfold cyclicPiTwo
  rw [Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff]
  refine ⟨ffIdeleClassLevelEquiv hK hL' (.ofMul (b : FunctionFieldIdeleClassGroup
    (hK.finite_extension (E := L')))), Subtype.ext ?_⟩
  have hnorm_coe (u : (ffGlobalFormation hK).level Lay'.top) :
      (((Lay'.rep (ffGlobalFormation hK)).norm.asHom.hom.toLinearMap u :
        (ffGlobalFormation hK).level Lay'.top) : (ffGlobalFormation hK).toRep.V) =
        ((Lay'.norm (ffGlobalFormation hK) u : _) : (ffGlobalFormation hK).toRep.V) := by
    change (((Lay'.rep (ffGlobalFormation hK)).ρ.norm u :
      (ffGlobalFormation hK).level Lay'.top) : (ffGlobalFormation hK).toRep.V) = _
    rw [NormalLayer.norm_apply_coe, Representation.norm, LinearMap.sum_apply]
    exact map_sum (Submodule.subtype _) _ _
  rw [hnorm_coe, norm_ffIdeleClassLevelEquiv_layer hK Lay' hF' hL', ffIdeleClassNorm_mk, hb, hz']

omit [Finite Fq] in
private theorem span_eq_top_of_eq_sup {L F' L' : IntermediateField K (SeparableClosure K)}
    [Algebra F' L'] [Algebra L L'] [IsScalarTower K F' L']
    [IsScalarTower F' L' (SeparableClosure K)]
    [IsScalarTower L L' (SeparableClosure K)] [FiniteDimensional F' L']
    (hL'_eq : L' = L ⊔ F') :
    Submodule.span F' (Set.range (algebraMap L L')) = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  let S : Submodule F' L' := Submodule.span F' (Set.range (algebraMap L L'))
  let A : Subalgebra F' L' :=
    { carrier := S
      zero_mem' := S.zero_mem
      add_mem' := fun hx₁ hx₂ ↦ S.add_mem hx₁ hx₂
      one_mem' := Submodule.subset_span (R := F') ⟨1, map_one _⟩
      mul_mem' := fun {x₁ x₂} hx₁ hx₂ ↦ Submodule.span_induction
        (fun _ ⟨a₁, ha₁⟩ ↦ Submodule.span_induction
          (fun _ ⟨a₂, ha₂⟩ ↦ Submodule.subset_span (R := F') ⟨a₁ * a₂, by rw [map_mul, ha₁, ha₂]⟩)
          (by rw [mul_zero]; exact S.zero_mem)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact S.add_mem h₁ h₂)
          (fun r _ _ h ↦ by rw [mul_smul_comm]; exact S.smul_mem r h) hx₂)
        (by rw [zero_mul]; exact S.zero_mem)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact S.add_mem h₁ h₂)
        (fun r _ _ h ↦ by rw [smul_mul_assoc]; exact S.smul_mem r h) hx₁
      algebraMap_mem' := fun r ↦ by
        change algebraMap F' L' r ∈ S
        rw [← mul_one (algebraMap F' L' r), ← Algebra.smul_def]
        exact S.smul_mem r (Submodule.subset_span (R := F') ⟨1, map_one _⟩) }
  have _ : Algebra.IsAlgebraic F' L' := Algebra.IsAlgebraic.of_finite F' L'
  let M : IntermediateField K (SeparableClosure K) :=
    ((Subalgebra.IsAlgebraic.toIntermediateField (S := A)
      (fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x)).restrictScalars K).map L'.val
  have hLM : L ≤ M := fun u hu ↦ ⟨algebraMap L L' ⟨u, hu⟩,
    Submodule.subset_span (R := F') ⟨⟨u, hu⟩, rfl⟩,
    (IsScalarTower.algebraMap_apply L L' (SeparableClosure K) ⟨u, hu⟩).symm⟩
  have hF'M : F' ≤ M := fun u hu ↦ ⟨algebraMap F' L' ⟨u, hu⟩, A.algebraMap_mem ⟨u, hu⟩,
    (IsScalarTower.algebraMap_apply F' L' (SeparableClosure K) ⟨u, hu⟩).symm⟩
  obtain ⟨w, hw, hwy⟩ :=
      sup_le hLM hF'M (show (y : SeparableClosure K) ∈ L ⊔ F' from hL'_eq ▸ y.property)
  exact (Subtype.ext hwy : w = y) ▸ hw

omit [IsScalarTower Fq K (SeparableClosure K)] in
private theorem constField_eq_adjoin {d : ℕ} (hd : d ≠ 0) :
    constField Fq K d =
      IntermediateField.adjoin K (constSubfield Fq K d : Set (SeparableClosure K)) := by
  let A := IntermediateField.adjoin K (constSubfield Fq K d : Set (SeparableClosure K))
  have hle : A ≤ constField Fq K d :=
    IntermediateField.adjoin_le_iff.2 fun _ hx ↦ mem_constField_of_mem_constSubfield hx
  have _ : FiniteDimensional K (constField Fq K d) := finiteDimensional_constField hd
  have _ : FiniteDimensional K A :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  have hfix : A.fixingSubgroup = (constSubgroup Fq K d hd).toSubgroup := by
    ext g
    change g ∈ A.fixingSubgroup ↔ g ∈ constSubgroup Fq K d hd
    rw [IntermediateField.mem_fixingSubgroup_iff, mem_constSubgroup_iff hd]
    refine ⟨fun hg x hx ↦ hg x (IntermediateField.subset_adjoin K _ hx), fun hg x hx ↦ ?_⟩
    have h1 : A ≤ IntermediateField.fixedField (Subgroup.zpowers g) :=
      IntermediateField.adjoin_le_iff.2 fun y hy ↦
        (IntermediateField.mem_fixedField_zpowers_iff g y).2 (hg y hy)
    exact (IntermediateField.mem_fixedField_zpowers_iff g x).1 (h1 hx)
  rw [← fixedField_constSubgroup (Fq := Fq) (K := K) hd, ← hfix]
  exact InfiniteGalois.fixedField_fixingSubgroup A

private theorem ramificationIdx_eq_one_of_eq_sup_constField
    {L L' : IntermediateField K (SeparableClosure K)}
    [Algebra L L'] [IsScalarTower K L L'] [IsScalarTower L L' (SeparableClosure K)]
    [IsScalarTower Fq L L'] {d : ℕ} (hd : d ≠ 0)
    (hL'_sup : L' = L ⊔ constField Fq K d) (Q' : Place Fq L') :
    Q'.ramificationIdx L = 1 := by
  let kE := constSubfield Fq K d
  have hkEL' : kE ≤ L'.toSubfield := fun u hu ↦ by
    rw [IntermediateField.mem_toSubfield, hL'_sup]
    exact (le_sup_right : constField Fq K d ≤ L ⊔ constField Fq K d)
      (mem_constField_of_mem_constSubfield hu)
  let _ : Algebra Fq kE := ((algebraMap Fq (SeparableClosure K)).codRestrict kE
    (algebraMap_mem_constSubfield hd)).toAlgebra
  let _ : Algebra kE L' := (Subfield.inclusion hkEL').toAlgebra
  have _ : IsScalarTower Fq kE L' := .of_algebraMap_eq fun c ↦ Subtype.ext
    (IsScalarTower.algebraMap_apply Fq L' (SeparableClosure K) c).symm
  have _ : Finite kE := finite_constSubfield hd
  let _ : Fintype kE := Fintype.ofFinite kE
  let Q'k : Place kE L' :=
    { valuation := Q'.valuation, valuation_surjective := Q'.valuation_surjective
      isTrivialOn := ⟨fun c hc ↦ by
        have hpow : (algebraMap kE L' c) ^ (Fintype.card kE - 1) = 1 := by
          rw [← map_pow, ← map_one (algebraMap kE L')]
          exact congrArg (algebraMap kE L') (FiniteField.pow_card_sub_one_eq_one c hc)
        have hv := congrArg Q'.valuation hpow; rw [map_pow, map_one] at hv
        exact (pow_eq_one_iff_left (Nat.sub_ne_zero_of_lt Fintype.one_lt_card)).1 hv⟩ }
  simpa [Place.ramificationIdx_def, Q'k] using
    Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := Fq) (k' := kE)
      (F := L) (F' := L') (constantCompositum_eq_top_of_sup (fun _ ↦ rfl)
        (constField_eq_adjoin (Fq := Fq) (K := K) hd) hL'_sup) Q'k

private theorem exists_primitiveRoot_of_eq_sup_constField (hK : IsFunctionField Fq K)
    {F F' : IntermediateField K (SeparableClosure K)} [FiniteDimensional K F]
    {d p : ℕ} (hp : p.Prime) (hF'_eq : F' = F ⊔ constField Fq K d)
    (P : Place Fq F) (hdvd : P.degree * p ∣ d) :
    ∃ ζ : F', IsPrimitiveRoot ζ (Nat.card Fq ^ (P.degree * p) - 1) := by
  have hm0 : P.degree * p ≠ 0 := mul_ne_zero
    (Nat.one_le_iff_ne_zero.1 (P.one_le_degree_of_isFunctionField (hK.finite_extension (E := F))))
    hp.ne_zero
  let kP := constSubfield Fq K (P.degree * p)
  have _ : Finite kP := finite_constSubfield hm0
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kPˣ)
  have hord : orderOf (g : kP) = Nat.card Fq ^ (P.degree * p) - 1 := by
    change orderOf (Units.coeHom kP g) = _
    rw [orderOf_injective (Units.coeHom kP) Units.val_injective g,
      orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, natCard_constSubfield hm0]
  have hkPF' : kP ≤ F'.toSubfield := fun u hu ↦ by
    rw [IntermediateField.mem_toSubfield, hF'_eq]
    exact (le_sup_right : constField Fq K d ≤ F ⊔ constField Fq K d)
      (mem_constField_of_mem_constSubfield (constSubfield_mono_dvd hdvd hu))
  exact ⟨Subfield.inclusion hkPF' (g : kP),
    (hord ▸ IsPrimitiveRoot.orderOf (g : kP)).map_of_injective
      (Subfield.inclusion hkPF').injective⟩

private theorem fixedField_constBaseChange_eq_sup (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) {n : ℕ} (hn : n ≠ 0) :
    fixedField (constBaseChange hK Lay n hn).ground.toSubgroup =
        fixedField Lay.ground.toSubgroup ⊔ constField Fq K (constDeg hK Lay.ground * n) ∧
      fixedField (constBaseChange hK Lay n hn).top.toSubgroup =
        fixedField Lay.top.toSubgroup ⊔
          fixedField (constBaseChange hK Lay n hn).ground.toSubgroup := by
  refine ⟨?_, ?_⟩
  · rw [ground_constBaseChange, fixedField_top_constLayer]
  · have h1 : (fixedField Lay.top.toSubgroup ⊔
        fixedField (constLayer hK Lay.ground n hn).top.toSubgroup).fixingSubgroup =
        (Lay.top ⊓ (constLayer hK Lay.ground n hn).top).toSubgroup := by
      rw [IntermediateField.fixingSubgroup_sup,
        ← toSubgroup_eq_fixingSubgroup_of_fixedField_eq (U := Lay.top) rfl,
        ← toSubgroup_eq_fixingSubgroup_of_fixedField_eq
          (U := (constLayer hK Lay.ground n hn).top) rfl]; rfl
    have _ : FiniteDimensional K (fixedField Lay.top.toSubgroup ⊔
        fixedField (constLayer hK Lay.ground n hn).top.toSubgroup :
        IntermediateField K (SeparableClosure K)) := IntermediateField.finiteDimensional_sup _ _
    rw [top_constBaseChange, ← h1, InfiniteGalois.fixedField_fixingSubgroup,
      ground_constBaseChange]

omit [Finite Fq] in
private def restrictSubPlace {F L : IntermediateField K (SeparableClosure K)}
    [Algebra F L] [IsScalarTower Fq F L] [Algebra.IsIntegral F L] (Q : Place Fq L) : Place Fq F :=
  have _ : IsScalarTower Fq Fq L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  Q.restrict Fq F

private theorem exists_ffIdeleNorm_of_constBaseChange_aux (hK : IsFunctionField Fq K)
    {F L F' L' : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K F]
    [FiniteDimensional K F'] [FiniteDimensional K L']
    (hFL : F ≤ L) (hFF' : F ≤ F') (hF'L' : F' ≤ L') (hLL' : L ≤ L')
    [instFL : Algebra F L] [IsScalarTower F L (SeparableClosure K)]
    [instFqFL : IsScalarTower Fq F L] [instFinFL : FiniteDimensional F L]
    [Algebra.IsIntegral F L] [instGalFL : IsGalois F L]
    (instFF' : Algebra F F') (instF'L' : Algebra F' L')
    (instKF'L' : @IsScalarTower K F' L' _ instF'L'.toSMul _)
    (instFF'S : @IsScalarTower F F' (SeparableClosure K) instFF'.toSMul _ _)
    (instF'L'S : @IsScalarTower F' L' (SeparableClosure K) instF'L'.toSMul _ _)
    (instFqFF' : @IsScalarTower Fq F F' _ instFF'.toSMul _)
    (instFqF'L' : @IsScalarTower Fq F' L' _ instF'L'.toSMul _)
    (instFinFF' : @FiniteDimensional F F' _ _ instFF'.toModule)
    (instFinF'L' : @FiniteDimensional F' L' _ _ instF'L'.toModule)
    (instGalF'L' : @IsGalois F' _ L' _ instF'L')
    {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0)
    (hfinFL : Module.finrank F L = p)
    (hfinF'L' : @Module.finrank F' L' _ _ instF'L'.toModule = p)
    (hF'_eq : F' = F ⊔ constField Fq K d) (hL'_eq : L' = L ⊔ F')
    (S : Finset (Place Fq F))
    (hS_dvd : ∀ P ∈ S, P.degree * p ∣ d)
    (hS_ram : ∀ Q : Place Fq L, restrictSubPlace Q ∉ S → Q.ramificationIdx F = 1)
    (a : FunctionFieldIdeleGroup Fq F)
    (hS_int : ∀ P ∉ S, (a : FunctionFieldAdeleRing Fq F) P ∈ P.completionPlace.integers ∧
      ((a⁻¹ : FunctionFieldIdeleGroup Fq F) : FunctionFieldAdeleRing Fq F) P ∈
        P.completionPlace.integers) :
    ∃ b : FunctionFieldIdeleGroup Fq L',
      @ffIdeleNorm Fq F' L' _ _ _ _ _ _ instF'L' instFqF'L' instFinF'L'
        (hK.finite_extension (E := F')) b =
      @ffIdeleExtension Fq F F' _ _ _ _ _ instFF' instFqFF' instFinFF' a := by
  let instLL' : Algebra L L' := ffInclAlg hLL'
  let instFL' : Algebra F L' := ffInclAlg (hFF'.trans hF'L')
  have instKLL' : @IsScalarTower K L L' _ instLL'.toSMul _ :=
    @IsScalarTower.mk K L L' _ instLL'.toSMul _ fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)
  have instLL'S : @IsScalarTower L L' (SeparableClosure K) instLL'.toSMul _ _ :=
    @IsScalarTower.mk L L' (SeparableClosure K) instLL'.toSMul _ _ fun _ _ _ ↦ mul_assoc _ _ _
  have instFqLL' : @IsScalarTower Fq L L' _ instLL'.toSMul _ :=
    @IsScalarTower.mk Fq L L' _ instLL'.toSMul _ fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)
  have instFqFL' : @IsScalarTower Fq F L' _ instFL'.toSMul _ :=
    @IsScalarTower.mk Fq F L' _ instFL'.toSMul _ fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)
  have instFF'L' : @IsScalarTower F F' L' instFF'.toSMul instF'L'.toSMul instFL'.toSMul :=
    @IsScalarTower.of_algebraMap_eq F F' L' _ _ _ instFF' instF'L' instFL' fun x ↦ Subtype.ext <| by
      change algebraMap F (SeparableClosure K) x =
        algebraMap L' (SeparableClosure K)
          (@algebraMap F' L' _ _ instF'L' (@algebraMap F F' _ _ instFF' x))
      rw [← @IsScalarTower.algebraMap_apply F' L' (SeparableClosure K) _ _ _ instF'L' _ _ instF'L'S,
        ← @IsScalarTower.algebraMap_apply F F' (SeparableClosure K) _ _ _ instFF' _ _ instFF'S]
  have instFLL' : @IsScalarTower F L L' instFL.toSMul instLL'.toSMul instFL'.toSMul :=
    @IsScalarTower.of_algebraMap_eq F L L' _ _ _ instFL instLL' instFL' fun x ↦ Subtype.ext <| by
      change algebraMap F (SeparableClosure K) x =
        algebraMap L (SeparableClosure K) (algebraMap F L x)
      rw [← IsScalarTower.algebraMap_apply F L (SeparableClosure K)]
  have instFinLL' : @FiniteDimensional L L' _ _ instLL'.toModule :=
    @Module.Finite.of_restrictScalars_finite K L L' _ _ _ _ instLL'.toModule _ instKLL' _
  have hspan : @Submodule.span F' L' _ _ instF'L'.toModule
      (Set.range (@algebraMap L L' _ _ instLL')) = ⊤ :=
    @span_eq_top_of_eq_sup K _ L F' L' instF'L' instLL' instKF'L' instF'L'S instLL'S
      instFinF'L' hL'_eq
  have hL'_ram := @ramificationIdx_eq_one_of_eq_sup_constField Fq K _ _ _ _ _ _ L L' instLL'
    instKLL' instLL'S instFqLL' d hd
    (by rw [hL'_eq, hF'_eq, ← sup_assoc, sup_eq_left.2 hFL])
  have hS_root : ∀ P ∈ S, ∃ ζ : F', IsPrimitiveRoot ζ (Nat.card Fq ^ (P.degree * p) - 1) :=
    fun P hPS ↦ exists_primitiveRoot_of_eq_sup_constField hK hp hF'_eq P (hS_dvd P hPS)
  exact @exists_ffIdeleNorm_eq_ffIdeleExtension_prime Fq _ _ F L F' L' _ _ _ _ _ _ _ _
    instFL instFF' instF'L' instFL' instLL' instFqFL instFqFF' instFqF'L' instFqLL' instFqFL'
    instFF'L' instFLL' instFinFL instFinFF' instFinF'L' instFinLL' instGalFL instGalF'L'
    (hK.finite_extension (E := F)) p hp hfinFL hfinF'L' hspan hL'_ram S hS_ram hS_root a hS_int

omit [Finite Fq] in
private theorem layerMap_groupCohomologyπEven_eq (hK : IsFunctionField Fq K)
    {Lay Lay' : NormalLayer (AbsoluteGaloisGroup K)}
    (hg : Lay'.ground ≤ Lay.ground) (ht : Lay'.top ≤ Lay.top)
    (hcard'_eq : Nat.card Lay'.Gal = Lay.degree)
    (hφ_inj : Function.Injective (layerGalHom hg ht))
    [IsCyclic Lay.Gal] [IsCyclic Lay'.Gal] (σ : Lay.Gal) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (z : (ffGlobalFormation hK).level Lay.top)
    (hz : (Lay.rep (ffGlobalFormation hK)).ρ σ z = z) :
    ∃ (σ' : Lay'.Gal) (hσ' : ∀ g', g' ∈ Subgroup.zpowers σ')
      (z' : (ffGlobalFormation hK).level Lay'.top)
      (hz' : (Lay'.rep (ffGlobalFormation hK)).ρ σ' z' = z'),
      layerMap (ffGlobalFormation hK) hg ht (cyclicPiTwo hK Lay σ hσ z hz) =
        cyclicPiTwo hK Lay' σ' hσ' z' hz' ∧
      ((z' : (ffGlobalFormation hK).level Lay'.top) : (ffGlobalFormation hK).toRep.V) =
        ((z : (ffGlobalFormation hK).level Lay.top) : (ffGlobalFormation hK).toRep.V) := by
  have hcard : Nat.card Lay.Gal = Lay.degree := Lay.degree_eq_natCard_gal.symm
  let _ : Fintype Lay'.Gal := Fintype.ofFinite _; let _ : Fintype Lay.Gal := Fintype.ofFinite _
  let φ := layerGalHom hg ht
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ_inj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard'_eq, hcard]⟩
  let eφ : Lay'.Gal ≃* Lay.Gal := MulEquiv.ofBijective φ hφ_bij
  let σ' : Lay'.Gal := eφ.symm σ
  have hσ' : ∀ g', g' ∈ Subgroup.zpowers σ' := fun g' ↦ by
    obtain ⟨k, hk⟩ := hσ (eφ g')
    exact ⟨k, eφ.injective (by rw [map_zpow, MulEquiv.apply_symm_apply]; exact hk)⟩
  have hφσ' : φ σ' = σ ^ 1 := by rw [pow_one]; exact eφ.apply_symm_apply σ
  let z' : (ffGlobalFormation hK).level Lay'.top :=
    Submodule.inclusion ((ffGlobalFormation hK).level_antitone ht) z
  have hz' : (Lay'.rep (ffGlobalFormation hK)).ρ σ' z' = z' := by
    refine Subtype.ext ?_
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective σ'
    have h1 : (((Lay'.rep (ffGlobalFormation hK)).ρ (QuotientGroup.mk u) z' : _) :
        (ffGlobalFormation hK).toRep.V) =
        (((Lay.rep (ffGlobalFormation hK)).ρ (layerGalHom hg ht (QuotientGroup.mk u)) z : _) :
          (ffGlobalFormation hK).toRep.V) := by
      rw [layerGalHom_mk, Lay'.rep_ρ_mk_apply_coe, Lay.rep_ρ_mk_apply_coe, Submodule.coe_inclusion]
    rw [← hu, h1]
    have h2 : layerGalHom hg ht (QuotientGroup.mk u) = σ := by
      change φ (QuotientGroup.mk u) = σ; rw [hu, hφσ', pow_one]
    rw [h2, hz]; rfl
  refine ⟨σ', hσ', z', hz', ?_, rfl⟩
  let _ : CommGroup Lay.Gal := IsCyclic.commGroup
  let _ : CommGroup Lay'.Gal := IsCyclic.commGroup
  unfold layerMap cyclicPiTwo
  exact Rep.FiniteCyclicGroup.map_groupCohomologyπEven_two
    (A := Lay'.rep (ffGlobalFormation hK)) (B := Lay.rep (ffGlobalFormation hK))
    σ' hσ' φ hσ 1 hφσ' (layerRepHom (ffGlobalFormation hK) hg ht) 1
    (by rw [one_mul, one_mul, hcard'_eq, hcard]) _ _ (Subtype.ext (by rw [one_smul]; rfl))

private theorem map_eq_zero_of_exists_ffIdeleNorm (hK : IsFunctionField Fq K)
    {Lay Lay' : NormalLayer (AbsoluteGaloisGroup K)}
    (hg : Lay'.ground ≤ Lay.ground) (ht : Lay'.top ≤ Lay.top)
    (hp : Lay.degree.Prime) (hcard'_eq : Nat.card Lay'.Gal = Lay.degree)
    (hφ_inj : Function.Injective (layerGalHom hg ht))
    {F' L' : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K F'] [FiniteDimensional K L']
    (hF' : fixedField Lay'.ground.toSubgroup = F') (hL' : fixedField Lay'.top.toSubgroup = L')
    [Algebra F' L'] [IsScalarTower F' L' (SeparableClosure K)]
    [IsScalarTower Fq F' L'] [FiniteDimensional F' L']
    [IsCyclic Lay.Gal] (σ : Lay.Gal) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (x : Lay.H (ffGlobalFormation hK) 2) (a' : FunctionFieldIdeleGroup Fq F')
    (z : (ffGlobalFormation hK).level Lay.top)
    (hz : (Lay.rep (ffGlobalFormation hK)).ρ σ z = z)
    (hx : x = cyclicPiTwo hK Lay σ hσ z hz)
    (hz_eq' : ((z : (ffGlobalFormation hK).level Lay.top) : (ffGlobalFormation hK).toRep.V) =
      ffIdeleClassLevelEquiv hK hF' (.ofMul (a' : FunctionFieldIdeleClassGroup
        (hK.finite_extension (E := F')))))
    (b : FunctionFieldIdeleGroup Fq L')
    (hb : ffIdeleNorm Fq F' L' (hK.finite_extension (E := F')) b = a') :
    layerMap (ffGlobalFormation hK) hg ht x = 0 := by
  have _ : Fact Lay.degree.Prime := ⟨hp⟩
  have _ : IsCyclic Lay'.Gal := isCyclic_of_prime_card hcard'_eq
  obtain ⟨σ', hσ', z', hz', hmap, hz'z⟩ :=
    layerMap_groupCohomologyπEven_eq hK hg ht hcard'_eq hφ_inj σ hσ z hz
  rw [hx, hmap]
  exact groupCohomologyπEven_eq_zero_of_exists_ffIdeleNorm hK Lay' σ' hσ' hF' hL' z' hz' a'
    (hz'z.trans hz_eq') b hb

omit [Finite Fq] in
private theorem coe_ffIdeleClassLevelEquiv_ffIdeleExtension (hK : IsFunctionField Fq K)
    {F F' : IntermediateField K (SeparableClosure K)} [FiniteDimensional K F]
    [FiniteDimensional K F'] [Algebra F F'] [IsScalarTower F F' (SeparableClosure K)]
    [IsScalarTower Fq F F'] [FiniteDimensional F F']
    {U W : OpenSubgroup (AbsoluteGaloisGroup K)}
    (hF : fixedField U.toSubgroup = F) (hF' : fixedField W.toSubgroup = F')
    (a : FunctionFieldIdeleGroup Fq F) :
    (ffIdeleClassLevelEquiv hK hF' (.ofMul ((ffIdeleExtension Fq F F' a :
      FunctionFieldIdeleGroup Fq F') : FunctionFieldIdeleClassGroup
        (hK.finite_extension (E := F')))) : (ffGlobalFormation hK).toRep.V) =
    (ffIdeleClassLevelEquiv hK hF (.ofMul (a : FunctionFieldIdeleClassGroup
      (hK.finite_extension (E := F)))) : (ffGlobalFormation hK).toRep.V) := by
  rw [← ffIdeleClassExtension_mk (hK.finite_extension (E := F)) a]
  exact coe_ffIdeleClassLevelEquiv_ffIdeleClassExtension hK hF hF' _

private theorem constBaseChange_prime_step_aux (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (hp : Lay.degree.Prime)
    {n : ℕ} (hn : n ≠ 0) (hcard'_eq : Nat.card (constBaseChange hK Lay n hn).Gal = Lay.degree)
    {F L F' L' : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K F]
    [FiniteDimensional K F'] [FiniteDimensional K L']
    (hF : fixedField Lay.ground.toSubgroup = F) (hL : fixedField Lay.top.toSubgroup = L)
    (hF' : fixedField (constBaseChange hK Lay n hn).ground.toSubgroup = F')
    (hL' : fixedField (constBaseChange hK Lay n hn).top.toSubgroup = L')
    [instFL : Algebra F L] [IsScalarTower F L (SeparableClosure K)]
    [IsScalarTower Fq F L] [FiniteDimensional F L] [Algebra.IsIntegral F L]
    [IsCyclic Lay.Gal] (σ : Lay.Gal) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (x : Lay.H (ffGlobalFormation hK) 2) (a : FunctionFieldIdeleGroup Fq F)
    (z : (ffGlobalFormation hK).level Lay.top)
    (hz : (Lay.rep (ffGlobalFormation hK)).ρ σ z = z)
    (hx : x = cyclicPiTwo hK Lay σ hσ z hz)
    (hz_eq : ((z : (ffGlobalFormation hK).level Lay.top) : (ffGlobalFormation hK).toRep.V) =
      ffIdeleClassLevelEquiv hK hF (.ofMul (a : FunctionFieldIdeleClassGroup
        (hK.finite_extension (E := F)))))
    (S : Finset (Place Fq F))
    (hS_dvd : ∀ P ∈ S, P.degree * Lay.degree ∣ constDeg hK Lay.ground * n)
    (hS_ram : ∀ Q : Place Fq L, restrictSubPlace Q ∉ S → Q.ramificationIdx F = 1)
    (hS_int : ∀ P ∉ S, (a : FunctionFieldAdeleRing Fq F) P ∈ P.completionPlace.integers ∧
      ((a⁻¹ : FunctionFieldIdeleGroup Fq F) : FunctionFieldAdeleRing Fq F) P ∈
        P.completionPlace.integers) :
    baseChangeMap hK Lay n hn x = 0 := by
  let Lay' := constBaseChange hK Lay n hn
  have hFL : F ≤ L := hF ▸ hL ▸ fixedField_le (OpenSubgroup.toSubgroup_le.2 Lay.top_le_ground)
  have hFF' : F ≤ F' :=
    hF ▸ hF' ▸ fixedField_le (OpenSubgroup.toSubgroup_le.2 (constBaseChange_ground_le hK Lay n hn))
  have hF'L' : F' ≤ L' :=
    hF' ▸ hL' ▸ fixedField_le (OpenSubgroup.toSubgroup_le.2 Lay'.top_le_ground)
  have hLL' : L ≤ L' :=
    hL ▸ hL' ▸ fixedField_le (OpenSubgroup.toSubgroup_le.2 (constBaseChange_top_le hK Lay n hn))
  have _ : IsGalois F L := Lay.isGalois_of_fixedField hF hL
  have hfinFL : Module.finrank F L = Lay.degree := by
    rw [← IsGalois.card_aut_eq_finrank,
      ← Nat.card_congr (Lay.galEquivOfFixedField hF hL).toEquiv, Lay.degree_eq_natCard_gal]
  have hF'_sup := fixedField_constBaseChange_eq_sup hK Lay hn
  have hF'_eq : F' = F ⊔ constField Fq K (constDeg hK Lay.ground * n) := by
    rw [← hF', ← hF]; exact hF'_sup.1
  have hL'_eq : L' = L ⊔ F' := by rw [← hL', ← hL, ← hF']; exact hF'_sup.2
  let instFF' : Algebra F F' := ffInclAlg hFF'
  let instF'L' : Algebra F' L' := ffInclAlg hF'L'
  have instKFF' : @IsScalarTower K F F' _ instFF'.toSMul _ :=
    @IsScalarTower.mk K F F' _ instFF'.toSMul _ fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)
  have instKF'L' : @IsScalarTower K F' L' _ instF'L'.toSMul _ :=
    @IsScalarTower.mk K F' L' _ instF'L'.toSMul _ fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)
  have instFF'S : @IsScalarTower F F' (SeparableClosure K) instFF'.toSMul _ _ :=
    @IsScalarTower.mk F F' (SeparableClosure K) instFF'.toSMul _ _ fun _ _ _ ↦ mul_assoc _ _ _
  have instF'L'S : @IsScalarTower F' L' (SeparableClosure K) instF'L'.toSMul _ _ :=
    @IsScalarTower.mk F' L' (SeparableClosure K) instF'L'.toSMul _ _ fun _ _ _ ↦ mul_assoc _ _ _
  have instFqFF' : @IsScalarTower Fq F F' _ instFF'.toSMul _ :=
    @IsScalarTower.mk Fq F F' _ instFF'.toSMul _ fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)
  have instFqF'L' : @IsScalarTower Fq F' L' _ instF'L'.toSMul _ :=
    @IsScalarTower.mk Fq F' L' _ instF'L'.toSMul _ fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)
  have instFinFF' : @FiniteDimensional F F' _ _ instFF'.toModule :=
    @Module.Finite.of_restrictScalars_finite K F F' _ _ _ _ instFF'.toModule _ instKFF' _
  have instFinF'L' : @FiniteDimensional F' L' _ _ instF'L'.toModule :=
    @Module.Finite.of_restrictScalars_finite K F' L' _ _ _ _ instF'L'.toModule _ instKF'L' _
  have instGalF'L' : @IsGalois F' _ L' _ instF'L' :=
    @NormalLayer.isGalois_of_fixedField K _ Lay' F' L' instF'L' instF'L'S hF' hL'
  have hfinF'L' : @Module.finrank F' L' _ _ instF'L'.toModule = Lay.degree := by
    rw [← @IsGalois.card_aut_eq_finrank F' _ L' _ instF'L' instFinF'L' instGalF'L',
      ← Nat.card_congr (@NormalLayer.galEquivOfFixedField K _ Lay' F' L' instF'L'
        instF'L'S hF' hL').toEquiv, hcard'_eq]
  obtain ⟨b, hb⟩ := exists_ffIdeleNorm_of_constBaseChange_aux hK hFL hFF' hF'L' hLL'
    instFF' instF'L' instKF'L' instFF'S instF'L'S instFqFF' instFqF'L' instFinFF' instFinF'L'
    instGalF'L' hp (mul_ne_zero (constDeg_ne_zero hK Lay.ground) hn) hfinFL hfinF'L'
    hF'_eq hL'_eq S hS_dvd hS_ram a hS_int
  have hz_eq' := hz_eq.trans (@coe_ffIdeleClassLevelEquiv_ffIdeleExtension Fq K _ _ _ _ _ hK
    F F' _ _ instFF' instFF'S instFqFF' instFinFF' Lay.ground Lay'.ground hF hF' a).symm
  exact @map_eq_zero_of_exists_ffIdeleNorm Fq K _ _ _ _ _ _ hK Lay Lay'
    (constBaseChange_ground_le hK Lay n hn) (constBaseChange_top_le hK Lay n hn) hp hcard'_eq
    (layerGalHom_constBaseChange_injective hK Lay n hn) F' L' _ _ hF' hL'
    instF'L' instF'L'S instFqF'L' instFinF'L' _ σ hσ x
    (@ffIdeleExtension Fq F F' _ _ _ _ _ instFF' instFqFF' instFinFF' a) z hz hx hz_eq' b hb

private theorem exists_constBaseChange_eq_zero_of_prime_aux (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (hp : Lay.degree.Prime)
    {F L : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K F]
    (hF : fixedField Lay.ground.toSubgroup = F) (hL : fixedField Lay.top.toSubgroup = L)
    [Algebra F L] [IsScalarTower F L (SeparableClosure K)]
    [IsScalarTower Fq F L] [FiniteDimensional F L]
    (x : Lay.H (ffGlobalFormation hK) 2) :
    ∃ (n : ℕ) (hn : n ≠ 0), baseChangeMap hK Lay n hn x = 0 := by
  classical
  have _ : Fact Lay.degree.Prime := ⟨hp⟩
  have hcard : Nat.card Lay.Gal = Lay.degree := Lay.degree_eq_natCard_gal.symm
  have _ : IsCyclic Lay.Gal := isCyclic_of_prime_card hcard
  let _ : CommGroup Lay.Gal := IsCyclic.commGroup
  obtain ⟨σ₀, hσ₀⟩ := IsCyclic.exists_generator (α := Lay.Gal)
  obtain ⟨z₀, hz₀⟩ := Rep.FiniteCyclicGroup.groupCohomologyπEven_surjective
    (Lay.rep (ffGlobalFormation hK)) σ₀ hσ₀ 2 even_two x
  have hz₀_fix : (Lay.rep (ffGlobalFormation hK)).ρ σ₀ z₀.val = z₀.val :=
    Rep.ρ_apply_of_mem_ker _ _ z₀
  have hz₀_inv : z₀.val ∈ (Lay.rep (ffGlobalFormation hK)).ρ.invariants :=
    (Representation.mem_invariants_iff_of_forall_mem_zpowers _ σ₀ hσ₀ z₀.val).2 hz₀_fix
  let w : (ffGlobalFormation hK).level Lay.ground :=
    Lay.groundLevelEquiv (ffGlobalFormation hK) ⟨z₀.val, hz₀_inv⟩
  obtain ⟨c, hc⟩ := (ffIdeleClassLevelEquiv hK hF).surjective w
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective c.toMul
  have hF_ff : IsFunctionField Fq F := hK.finite_extension (E := F)
  have ha1_fin : {P : Place Fq F | (a : FunctionFieldAdeleRing Fq F) P ∉
      P.completionPlace.integers}.Finite := Filter.eventually_cofinite.1 a.val.property
  have ha2_fin : {P : Place Fq F | ((a⁻¹ : FunctionFieldIdeleGroup Fq F) :
      FunctionFieldAdeleRing Fq F) P ∉ P.completionPlace.integers}.Finite :=
    Filter.eventually_cofinite.1 a⁻¹.val.property
  have _ : IsGalois F L := Lay.isGalois_of_fixedField hF hL
  have _ : Algebra.IsSeparable F L := IsGalois.to_isSeparable
  have _ : Algebra.IsIntegral F L := Algebra.IsIntegral.of_finite F L
  have _ : IsScalarTower Fq Fq L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hram_fin : {Q : Place Fq L | Place.ramificationIdx F Q ≠ 1}.Finite :=
    Place.finite_setOf_ramificationIdx_ne_one (k' := Fq) (F' := L) Fq F hF_ff
  let S : Finset (Place Fq F) := ha1_fin.toFinset ∪ ha2_fin.toFinset ∪
    hram_fin.toFinset.image restrictSubPlace
  let n : ℕ := Lay.degree * ∏ P ∈ S, P.degree
  have hn : n ≠ 0 := mul_ne_zero hp.ne_zero (Finset.prod_ne_zero_iff.2 fun P _ ↦
    Nat.one_le_iff_ne_zero.1 (P.one_le_degree_of_isFunctionField hF_ff))
  refine ⟨n, hn, ?_⟩
  let Lay' := constBaseChange hK Lay n hn
  let φ : Lay'.Gal →* Lay.Gal :=
    layerGalHom (constBaseChange_ground_le hK Lay n hn) (constBaseChange_top_le hK Lay n hn)
  have hφ_inj : Function.Injective φ := layerGalHom_constBaseChange_injective hK Lay n hn
  have hcard'_dvd : Nat.card Lay'.Gal ∣ Lay.degree := by
    rw [← hcard]; have h := Subgroup.card_subgroup_dvd_card φ.range
    rwa [← Nat.card_congr (MonoidHom.ofInjective hφ_inj).toEquiv] at h
  rcases (Nat.dvd_prime hp).1 hcard'_dvd with h1 | hcard'_eq
  · have hzero := groupCohomology.natCard_nsmul_eq_zero
      (A := Lay'.rep (ffGlobalFormation hK)) (n := 1) (baseChangeMap hK Lay n hn x)
    rwa [h1, one_smul] at hzero
  · refine constBaseChange_prime_step_aux hK Lay hp hn hcard'_eq hF hL rfl rfl σ₀ hσ₀
      x a z₀.val hz₀_fix hz₀.symm (by
        rw [ha, ofMul_toMul, hc]
        exact (Lay.groundLevelEquiv_apply_coe (ffGlobalFormation hK) ⟨z₀.val, hz₀_inv⟩).symm) S
      (fun P hPS ↦ (mul_comm P.degree Lay.degree ▸ mul_dvd_mul_left Lay.degree
        (Finset.dvd_prod_of_mem _ hPS)).trans (dvd_mul_left n _))
      (fun Q hQ ↦ by
        by_contra hne
        exact hQ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (hram_fin.mem_toFinset.2 hne))))
      (fun P hP ↦ ⟨by by_contra h; exact hP (Finset.mem_union_left _ (Finset.mem_union_left _
          (ha1_fin.mem_toFinset.2 h))),
        by by_contra h; exact hP (Finset.mem_union_left _ (Finset.mem_union_right _
          (ha2_fin.mem_toFinset.2 h)))⟩)

private theorem exists_constBaseChange_eq_zero_of_prime (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (hp : Lay.degree.Prime)
    (x : Lay.H (ffGlobalFormation hK) 2) :
    ∃ (n : ℕ) (hn : n ≠ 0), baseChangeMap hK Lay n hn x = 0 := by
  let _ := ffInclAlg (fixedField_le (OpenSubgroup.toSubgroup_le.2 Lay.top_le_ground))
  have _ : IsScalarTower K (fixedField Lay.ground.toSubgroup) (fixedField Lay.top.toSubgroup) :=
    ⟨fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)⟩
  have _ : IsScalarTower (fixedField Lay.ground.toSubgroup) (fixedField Lay.top.toSubgroup)
      (SeparableClosure K) := ⟨fun _ _ _ ↦ mul_assoc _ _ _⟩
  have _ : IsScalarTower Fq (fixedField Lay.ground.toSubgroup) (fixedField Lay.top.toSubgroup) :=
    ⟨fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)⟩
  have _ : FiniteDimensional (fixedField Lay.ground.toSubgroup) (fixedField Lay.top.toSubgroup) :=
    Module.Finite.of_restrictScalars_finite K _ _
  exact exists_constBaseChange_eq_zero_of_prime_aux hK Lay hp rfl rfl x

end PrimeSplitting

/-! ### 4. General splitting theorem by strong induction on layer degree -/

section GeneralSplitting

variable {Fq K : Type} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

private theorem baseChangeMap_cohomologyInfl_eq_zero (hK : IsFunctionField Fq K)
    {A B : NormalLayer (AbsoluteGaloisGroup K)} (T : LayerRefinement A B)
    {n : ℕ} (hn : n ≠ 0) {y : A.H (ffGlobalFormation hK) 2}
    (hy : baseChangeMap hK A n hn y = 0) :
    baseChangeMap hK B n hn (T.cohomologyInfl (ffGlobalFormation hK) 2 y) = 0 := by
  have hg : (constBaseChange hK B n hn).ground ≤ (constBaseChange hK A n hn).ground := by
    rw [ground_constBaseChange, ground_constBaseChange, T.same_ground]
  have ht : (constBaseChange hK B n hn).top ≤ (constBaseChange hK A n hn).top := by
    rw [top_constBaseChange, top_constBaseChange, T.same_ground]
    exact inf_le_inf_right _ T.top_le
  have hcomm : baseChangeMap hK B n hn (T.cohomologyInfl (ffGlobalFormation hK) 2 y) =
      layerMap (ffGlobalFormation hK) hg ht (baseChangeMap hK A n hn y) := by
    rw [cohomologyInfl_eq_layerMap, baseChangeMap, baseChangeMap, layerMap_comp, layerMap_comp]
  rw [hcomm, hy, map_zero]

private theorem exists_constBaseChange_eq_zero_of_isPGroup_step (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) {p : ℕ} (hp : p.Prime)
    (hpG : IsPGroup p Lay.Gal) (hd1 : Lay.degree ≠ 1) (x : Lay.H (ffGlobalFormation hK) 2)
    (ih : ∀ Lay' : NormalLayer (AbsoluteGaloisGroup K), Lay'.degree < Lay.degree →
      ∀ y : Lay'.H (ffGlobalFormation hK) 2,
        ∃ (n : ℕ) (hn : n ≠ 0), baseChangeMap hK Lay' n hn y = 0) :
    ∃ (n : ℕ) (hn : n ≠ 0), baseChangeMap hK Lay n hn x = 0 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hdvd : p ∣ Nat.card Lay.Gal :=
    hpG.card_eq_or_dvd.resolve_left (by rwa [← Lay.degree_eq_natCard_gal])
  have _ := IsPGroup.isNilpotent hpG
  obtain ⟨N, hNi, _⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hdvd
  let Q := Lay.quotientLayer N
  let T := Lay.quotientRefinement N
  let K_Lay := Lay.subgroupLayer T.galHom.ker
  have hQ : Q.degree.Prime := (Lay.degree_quotientLayer N).trans hNi ▸ hp
  have hlt : K_Lay.degree < Lay.degree := by
    have h := (Lay.subgroupRestriction T.galHom.ker).degree_mul_relativeDegree
    rw [T.relativeDegree_subgroupRestriction_ker] at h
    nlinarith [Lay.degree_pos, hQ.two_le]
  obtain ⟨n₁, hn₁, hx₁⟩ := ih K_Lay hlt
    ((Lay.subgroupRestriction T.galHom.ker).cohomologyRes (ffGlobalFormation hK) 2 x)
  let r := constDeg hK K_Lay.ground / constDeg hK Lay.ground
  have hr_mul : constDeg hK Lay.ground * r = constDeg hK K_Lay.ground :=
    Nat.mul_div_cancel' (constDeg_dvd_of_le hK (Lay.subgroupRestriction T.galHom.ker).ground_le)
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr_mul.symm ▸ constDeg_ne_zero hK K_Lay.ground)
  let m₁ := r * n₁
  have hm₁ : m₁ ≠ 0 := mul_ne_zero hr0 hn₁
  have hdeg₁ : constDeg hK K_Lay.ground * n₁ = constDeg hK Lay.ground * m₁ := by
    rw [← hr_mul, mul_assoc]
  let Lay₁ := constBaseChange hK Lay m₁ hm₁
  let φ₁ := layerGalHom (constBaseChange_ground_le hK Lay m₁ hm₁)
    (constBaseChange_top_le hK Lay m₁ hm₁)
  have hres₁ := res_comap_baseChangeMap_eq_zero hK Lay T.galHom.ker hm₁ hn₁ hdeg₁ hx₁
  let Q₁ := constBaseChange hK Q m₁ hm₁
  have hT₁ : LayerRefinement Q₁ Lay₁ :=
    ⟨by rw [ground_constBaseChange, ground_constBaseChange, NormalLayer.ground_quotientLayer],
     by rw [top_constBaseChange, top_constBaseChange, NormalLayer.ground_quotientLayer]
        exact inf_le_inf_right _ T.top_le⟩
  have hker₁ : hT₁.galHom.ker = T.galHom.ker.comap φ₁ := by
    ext γ
    induction γ using QuotientGroup.induction_on with | H u =>
    rw [MonoidHom.mem_ker, LayerRefinement.galHom_mk_eq_one_iff, Subgroup.mem_comap,
      layerGalHom_mk, MonoidHom.mem_ker, LayerRefinement.galHom_mk_eq_one_iff,
      top_constBaseChange, NormalLayer.ground_quotientLayer]
    have hu : (u : AbsoluteGaloisGroup K) ∈ (constLayer hK Lay.ground m₁ hm₁).top :=
      (ground_constBaseChange hK Lay m₁ hm₁) ▸ u.property
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hu⟩⟩
  have hres₁' : (Lay₁.subgroupRestriction hT₁.galHom.ker).cohomologyRes
      (ffGlobalFormation hK) 2 (baseChangeMap hK Lay m₁ hm₁ x) = 0 := by
    have hg : (Lay₁.subgroupLayer hT₁.galHom.ker).ground =
        (Lay₁.subgroupLayer (T.galHom.ker.comap φ₁)).ground := by rw [hker₁]
    have ht : (Lay₁.subgroupLayer hT₁.galHom.ker).top =
        (Lay₁.subgroupLayer (T.galHom.ker.comap φ₁)).top := by
      rw [NormalLayer.top_subgroupLayer, NormalLayer.top_subgroupLayer]
    refine (layerMap_eq_zero_of_eq (ffGlobalFormation hK) hg ht).1 ?_
    rw [cohomologyRes_eq_layerMap, layerMap_comp]
    rw [cohomologyRes_eq_layerMap] at hres₁; exact hres₁
  obtain ⟨y₁, hy₁⟩ := hT₁.exists_cohomologyInfl_eq_of_cohomologyRes_eq_zero
    (ffGlobalFormation hK) (subsingleton_h1_ffGlobalFormation hK _) hres₁'
  have hQ₁_dvd : Q₁.degree ∣ Q.degree := by
    rw [NormalLayer.degree_eq_natCard_gal, NormalLayer.degree_eq_natCard_gal]
    have hinj := layerGalHom_constBaseChange_injective hK Q m₁ hm₁
    have h := Subgroup.card_subgroup_dvd_card
      (layerGalHom (constBaseChange_ground_le hK Q m₁ hm₁)
        (constBaseChange_top_le hK Q m₁ hm₁)).range
    rwa [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv] at h
  rcases (Nat.dvd_prime hQ).1 hQ₁_dvd with hQ₁_1 | hQ₁_p
  · refine ⟨m₁, hm₁, ?_⟩
    have hy0 : y₁ = 0 := by
      have h := groupCohomology.natCard_nsmul_eq_zero (A := Q₁.rep (ffGlobalFormation hK))
        (n := 1) y₁
      rwa [← Q₁.degree_eq_natCard_gal, hQ₁_1, one_smul] at h
    rw [← hy₁, hy0, map_zero]
  · obtain ⟨n₂, hn₂, hy₂⟩ := exists_constBaseChange_eq_zero_of_prime hK Q₁ (hQ₁_p.symm ▸ hQ) y₁
    refine ⟨m₁ * n₂, mul_ne_zero hm₁ hn₂, baseChangeMap_mul_of_comp_eq_zero hK Lay hm₁ hn₂ ?_⟩
    rw [← hy₁]
    exact baseChangeMap_cohomologyInfl_eq_zero hK hT₁ hn₂ hy₂

private theorem exists_constBaseChange_eq_zero (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (x : Lay.H (ffGlobalFormation hK) 2) :
    ∃ (n : ℕ) (hn : n ≠ 0), baseChangeMap hK Lay n hn x = 0 := by
  suffices H : ∀ d (Lay : NormalLayer (AbsoluteGaloisGroup K)), Lay.degree = d →
      ∀ x : Lay.H (ffGlobalFormation hK) 2,
        ∃ (n : ℕ) (hn : n ≠ 0), baseChangeMap hK Lay n hn x = 0 from H _ Lay rfl x
  intro d
  induction d using Nat.strong_induction_on with | _ d ih =>
  intro Lay hd x
  by_cases hd1 : d = 1
  · refine ⟨1, one_ne_zero, ?_⟩
    have hx0 : x = 0 := by
      have h := groupCohomology.natCard_nsmul_eq_zero (A := Lay.rep (ffGlobalFormation hK))
        (n := 1) x
      rwa [← Lay.degree_eq_natCard_gal, hd, hd1, one_smul] at h
    rw [hx0, map_zero]
  by_cases hpg : ∃ p, p.Prime ∧ IsPGroup p Lay.Gal
  · obtain ⟨p, hp, hpG⟩ := hpg
    exact exists_constBaseChange_eq_zero_of_isPGroup_step hK Lay hp hpG (hd.symm ▸ hd1) x
      (fun Lay' hlt y ↦ ih Lay'.degree (hd ▸ hlt) Lay' rfl y)
  · classical
    let subH := {H : Subgroup Lay.Gal // H ≠ ⊤}
    have _ : Finite subH := Subtype.finite
    let _ : Fintype subH := Fintype.ofFinite _
    have hsplit : ∀ H : subH, ∃ (nH : ℕ) (_ : nH ≠ 0),
        baseChangeMap hK (Lay.subgroupLayer H.val) nH ‹_›
          ((Lay.subgroupRestriction H.val).cohomologyRes (ffGlobalFormation hK) 2 x) = 0 :=
              fun H ↦ by
      have hlt : (Lay.subgroupLayer H.val).degree < d := by
        rw [NormalLayer.degree_subgroupLayer, ← hd, NormalLayer.degree_eq_natCard_gal,
          ← H.val.card_mul_index]
        have hind : H.val.index ≠ 1 := fun h ↦ H.property (Subgroup.index_eq_one.1 h)
        exact lt_mul_right Nat.card_pos
          (lt_of_le_of_ne (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) hind.symm)
      exact ih _ hlt (Lay.subgroupLayer H.val) rfl _
    choose nH hnH hxH using hsplit
    let rH (H : subH) : ℕ := constDeg hK (Lay.subgroupLayer H.val).ground / constDeg hK Lay.ground
    have hrH_mul (H : subH) : constDeg hK Lay.ground * rH H =
        constDeg hK (Lay.subgroupLayer H.val).ground :=
      Nat.mul_div_cancel' (constDeg_dvd_of_le hK (Lay.subgroupRestriction H.val).ground_le)
    have hrH0 (H : subH) : rH H ≠ 0 :=
      right_ne_zero_of_mul ((hrH_mul H).symm ▸ constDeg_ne_zero hK _)
    let M : ℕ := ∏ H : subH, (rH H * nH H)
    have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun H _ ↦ mul_ne_zero (hrH0 H) (hnH H)
    refine ⟨M, hM0, ?_⟩
    let Lay' := constBaseChange hK Lay M hM0
    let φ := layerGalHom (constBaseChange_ground_le hK Lay M hM0)
      (constBaseChange_top_le hK Lay M hM0)
    have hφ_inj : Function.Injective φ := layerGalHom_constBaseChange_injective hK Lay M hM0
    let x' := baseChangeMap hK Lay M hM0 x
    have hsyl (q : ℕ) [Fact q.Prime] (Q' : Sylow q Lay'.Gal) :
        (Q' : Subgroup Lay'.Gal).index • x' = 0 := by
      let H : Subgroup Lay.Gal := (Q' : Subgroup Lay'.Gal).map φ
      have hHne : H ≠ ⊤ := fun htop ↦ by
        have hpq : IsPGroup q H := Q'.isPGroup.map φ
        rw [htop] at hpq
        exact hpg ⟨q, Fact.out, hpq.of_equiv Subgroup.topEquiv⟩
      let Hs : subH := ⟨H, hHne⟩
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun H : subH ↦ rH H * nH H) (Finset.mem_univ Hs)
      have hk0 : k ≠ 0 := fun h0 ↦ hM0 (by dsimp only [M]; rw [hk, h0, mul_zero])
      have hdegH : constDeg hK (Lay.subgroupLayer H).ground * (nH Hs * k) =
          constDeg hK Lay.ground * M := by dsimp only [M]; rw [← hrH_mul Hs, hk]; ring
      have hresH := res_comap_baseChangeMap_eq_zero hK Lay H hM0 (mul_ne_zero (hnH Hs) hk0) hdegH
        (baseChangeMap_dvd_eq_zero hK (Lay.subgroupLayer H) (hnH Hs) (mul_ne_zero (hnH Hs) hk0)
          (dvd_mul_right _ _) (hxH Hs))
      have hQ'eq : H.comap φ = (Q' : Subgroup Lay'.Gal) :=
        Subgroup.comap_map_eq_self_of_injective hφ_inj _
      have hresQ' : (Lay'.subgroupRestriction (Q' : Subgroup Lay'.Gal)).cohomologyRes
          (ffGlobalFormation hK) 2 x' = 0 := by
        have hg : (Lay'.subgroupLayer (Q' : Subgroup Lay'.Gal)).ground =
            (Lay'.subgroupLayer (H.comap φ)).ground := by rw [hQ'eq]
        have ht : (Lay'.subgroupLayer (Q' : Subgroup Lay'.Gal)).top =
            (Lay'.subgroupLayer (H.comap φ)).top := by
          rw [NormalLayer.top_subgroupLayer, NormalLayer.top_subgroupLayer]
        refine (layerMap_eq_zero_of_eq (ffGlobalFormation hK) hg ht).1 ?_
        rw [cohomologyRes_eq_layerMap, layerMap_comp]
        rw [cohomologyRes_eq_layerMap] at hresH; exact hresH
      have hcor := (Lay'.subgroupRestriction
        (Q' : Subgroup Lay'.Gal)).cohomologyCor_cohomologyRes_apply (ffGlobalFormation hK) 2 x'
      rwa [hresQ', map_zero, ← (Lay'.subgroupRestriction _).relativeDegree_def,
        NormalLayer.relativeDegree_subgroupRestriction, eq_comm] at hcor
    rw [← AddMonoid.addOrderOf_eq_one_iff]
    by_contra hne
    have _ : Fact (addOrderOf x').minFac.Prime := ⟨Nat.minFac_prime hne⟩
    exact (Classical.arbitrary (Sylow (addOrderOf x').minFac Lay'.Gal)).not_dvd_index
      ((Nat.minFac_dvd _).trans (addOrderOf_dvd_of_nsmul_eq_zero (hsyl _ _)))

private theorem exists_constLayer_infl_eq (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (x : Lay.H (ffGlobalFormation hK) 2) :
    ∃ (n : ℕ) (hn : n ≠ 0) (y : (constLayer hK Lay.ground n hn).H (ffGlobalFormation hK) 2),
      (constJoin_refinement_right hK Lay n hn).cohomologyInfl (ffGlobalFormation hK) 2 y =
        (constJoin_refinement_left hK Lay n hn).cohomologyInfl (ffGlobalFormation hK) 2 x := by
  obtain ⟨n, hn, hx⟩ := exists_constBaseChange_eq_zero hK Lay x
  exact ⟨n, hn, (baseChangeMap_eq_zero_iff hK Lay n hn x).1 hx⟩

end GeneralSplitting

/-! ### 5. The global invariant map and class formation -/

section ClassFormation

variable {Fq K : Type} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

private theorem constInv_cast (hK : IsFunctionField Fq K)
    {W₁ W₂ : OpenSubgroup (AbsoluteGaloisGroup K)} (hW : W₁ = W₂) (n : ℕ) (hn : n ≠ 0)
    (y : (constLayer hK W₁ n hn).H (ffGlobalFormation hK) 2) :
    constInv hK W₂ n hn (congrArg (fun U ↦ constLayer hK U n hn) hW ▸ y) =
      constInv hK W₁ n hn y := by
  subst hW; rfl

private theorem top_constJoin (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0) :
    (constJoin hK Lay n hn).top = Lay.top ⊓ (constLayer hK Lay.ground n hn).top := rfl

private theorem constJoin_infl_dvd (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) {x : Lay.H (ffGlobalFormation hK) 2}
    {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hdvd : n ∣ m)
    {y : (constLayer hK Lay.ground n hn).H (ffGlobalFormation hK) 2}
    (h : (constJoin_refinement_right hK Lay n hn).cohomologyInfl (ffGlobalFormation hK) 2 y =
      (constJoin_refinement_left hK Lay n hn).cohomologyInfl (ffGlobalFormation hK) 2 x) :
    (constJoin_refinement_right hK Lay m hm).cohomologyInfl (ffGlobalFormation hK) 2
        ((constLayer_refinement hK Lay.ground hn hm hdvd).cohomologyInfl
          (ffGlobalFormation hK) 2 y) =
      (constJoin_refinement_left hK Lay m hm).cohomologyInfl (ffGlobalFormation hK) 2 x := by
  have hg : (constJoin hK Lay m hm).ground ≤ (constJoin hK Lay n hn).ground := by
    rw [ground_constJoin, ground_constJoin]
  have ht : (constJoin hK Lay m hm).top ≤ (constJoin hK Lay n hn).top := by
    rw [top_constJoin, top_constJoin]
    exact inf_le_inf_left Lay.top (constLayer_refinement hK Lay.ground hn hm hdvd).top_le
  have hs := layerMap_eq_of_eq (ffGlobalFormation hK) (A := constJoin hK Lay n hn)
    (B := constJoin hK Lay m hm) hg ht h
  rw [cohomologyInfl_eq_layerMap, cohomologyInfl_eq_layerMap, layerMap_comp, layerMap_comp] at hs
  rw [cohomologyInfl_eq_layerMap, cohomologyInfl_eq_layerMap, cohomologyInfl_eq_layerMap,
    layerMap_comp]
  exact hs

private theorem constInv_eq_of_constJoin_infl_eq (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) {x : Lay.H (ffGlobalFormation hK) 2}
    {n₁ n₂ : ℕ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    {y₁ : (constLayer hK Lay.ground n₁ hn₁).H (ffGlobalFormation hK) 2}
    {y₂ : (constLayer hK Lay.ground n₂ hn₂).H (ffGlobalFormation hK) 2}
    (h₁ : (constJoin_refinement_right hK Lay n₁ hn₁).cohomologyInfl (ffGlobalFormation hK) 2 y₁ =
      (constJoin_refinement_left hK Lay n₁ hn₁).cohomologyInfl (ffGlobalFormation hK) 2 x)
    (h₂ : (constJoin_refinement_right hK Lay n₂ hn₂).cohomologyInfl (ffGlobalFormation hK) 2 y₂ =
      (constJoin_refinement_left hK Lay n₂ hn₂).cohomologyInfl (ffGlobalFormation hK) 2 x) :
    constInv hK Lay.ground n₁ hn₁ y₁ = constInv hK Lay.ground n₂ hn₂ y₂ := by
  have hm : n₁ * n₂ ≠ 0 := mul_ne_zero hn₁ hn₂
  have h1' := constJoin_infl_dvd hK Lay hn₁ hm (dvd_mul_right n₁ n₂) h₁
  have h2' := constJoin_infl_dvd hK Lay hn₂ hm (dvd_mul_left n₂ n₁) h₂
  have heq := (constJoin_refinement_right hK Lay (n₁ * n₂) hm).cohomologyInfl_injective
    (ffGlobalFormation hK) 1
    (fun i hi ↦ Nat.lt_one_iff.1 hi ▸ subsingleton_h1_ffGlobalFormation hK _)
    (h1'.trans h2'.symm)
  rw [← constInv_infl hK Lay.ground hn₁ hm (dvd_mul_right n₁ n₂) y₁,
    ← constInv_infl hK Lay.ground hn₂ hm (dvd_mul_left n₂ n₁) y₂, heq]

private def ffGlobalInvFun (hK : IsFunctionField Fq K) (Lay : NormalLayer (AbsoluteGaloisGroup K))
    (x : Lay.H (ffGlobalFormation hK) 2) : AddCircle (1 : ℚ) :=
  let h := exists_constLayer_infl_eq hK Lay x
  constInv hK Lay.ground h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose

private theorem ffGlobalInvFun_eq (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) {x : Lay.H (ffGlobalFormation hK) 2}
    {n : ℕ} (hn : n ≠ 0) {y : (constLayer hK Lay.ground n hn).H (ffGlobalFormation hK) 2}
    (hy : (constJoin_refinement_right hK Lay n hn).cohomologyInfl (ffGlobalFormation hK) 2 y =
      (constJoin_refinement_left hK Lay n hn).cohomologyInfl (ffGlobalFormation hK) 2 x) :
    ffGlobalInvFun hK Lay x = constInv hK Lay.ground n hn y :=
  constInv_eq_of_constJoin_infl_eq hK Lay _ hn
    (exists_constLayer_infl_eq hK Lay x).choose_spec.choose_spec.choose_spec hy

private theorem ffGlobalInvFun_add (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (x₁ x₂ : Lay.H (ffGlobalFormation hK) 2) :
    ffGlobalInvFun hK Lay (x₁ + x₂) = ffGlobalInvFun hK Lay x₁ + ffGlobalInvFun hK Lay x₂ := by
  obtain ⟨n₁, hn₁, y₁, hy₁⟩ := exists_constLayer_infl_eq hK Lay x₁
  obtain ⟨n₂, hn₂, y₂, hy₂⟩ := exists_constLayer_infl_eq hK Lay x₂
  have hm : n₁ * n₂ ≠ 0 := mul_ne_zero hn₁ hn₂
  let R₁ := constLayer_refinement hK Lay.ground hn₁ hm (dvd_mul_right n₁ n₂)
  let R₂ := constLayer_refinement hK Lay.ground hn₂ hm (dvd_mul_left n₂ n₁)
  have hy : (constJoin_refinement_right hK Lay (n₁ * n₂) hm).cohomologyInfl (ffGlobalFormation hK) 2
      (R₁.cohomologyInfl (ffGlobalFormation hK) 2 y₁ +
        R₂.cohomologyInfl (ffGlobalFormation hK) 2 y₂) =
      (constJoin_refinement_left hK Lay (n₁ * n₂) hm).cohomologyInfl (ffGlobalFormation hK) 2
        (x₁ + x₂) := by
    rw [map_add, map_add, constJoin_infl_dvd hK Lay hn₁ hm (dvd_mul_right n₁ n₂) hy₁,
      constJoin_infl_dvd hK Lay hn₂ hm (dvd_mul_left n₂ n₁) hy₂]
  rw [ffGlobalInvFun_eq hK Lay hm hy, ffGlobalInvFun_eq hK Lay hn₁ hy₁,
    ffGlobalInvFun_eq hK Lay hn₂ hy₂, map_add,
    constInv_infl hK Lay.ground hn₁ hm (dvd_mul_right n₁ n₂),
    constInv_infl hK Lay.ground hn₂ hm (dvd_mul_left n₂ n₁)]

private def ffGlobalInv (hK : IsFunctionField Fq K) (Lay : NormalLayer (AbsoluteGaloisGroup K)) :
    Lay.H (ffGlobalFormation hK) 2 →+ AddCircle (1 : ℚ) :=
  AddMonoidHom.mk' (ffGlobalInvFun hK Lay) (ffGlobalInvFun_add hK Lay)

private theorem ffGlobalInv_eq (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) {x : Lay.H (ffGlobalFormation hK) 2}
    {n : ℕ} (hn : n ≠ 0) {y : (constLayer hK Lay.ground n hn).H (ffGlobalFormation hK) 2}
    (hy : (constJoin_refinement_right hK Lay n hn).cohomologyInfl (ffGlobalFormation hK) 2 y =
      (constJoin_refinement_left hK Lay n hn).cohomologyInfl (ffGlobalFormation hK) 2 x) :
    ffGlobalInv hK Lay x = constInv hK Lay.ground n hn y := by
  rw [ffGlobalInv, AddMonoidHom.mk'_apply]
  exact ffGlobalInvFun_eq hK Lay hn hy

private theorem ffGlobalInv_constLayer (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0)
    (y : (constLayer hK W n hn).H (ffGlobalFormation hK) 2) :
    ffGlobalInv hK (constLayer hK W n hn) y = constInv hK W n hn y := by
  have hg : W = (constLayer hK W n hn).ground := (ground_constLayer hK W n hn).symm
  have hL : constLayer hK W n hn = constLayer hK (constLayer hK W n hn).ground n hn :=
    congrArg (fun U ↦ constLayer hK U n hn) hg
  have hy' : (constJoin_refinement_right hK (constLayer hK W n hn) n hn).cohomologyInfl
        (ffGlobalFormation hK) 2 (hL ▸ y) =
      (constJoin_refinement_left hK (constLayer hK W n hn) n hn).cohomologyInfl
        (ffGlobalFormation hK) 2 y := by
    rw [cohomologyInfl_eq_layerMap, cohomologyInfl_eq_layerMap]
    exact layerMap_cast_dom _ hL _ _ _ _ y
  rw [ffGlobalInv_eq hK (constLayer hK W n hn) hn hy', constInv_cast hK hg n hn y]

private theorem ffGlobalInv_injective (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) :
    Function.Injective (ffGlobalInv hK Lay) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨n, hn, y, hy⟩ := exists_constLayer_infl_eq hK Lay x
  rw [ffGlobalInv_eq hK Lay hn hy] at hx
  have hy0 : y = 0 := constInv_injective hK Lay.ground n hn (hx.trans (map_zero _).symm)
  rw [hy0, map_zero] at hy
  exact (constJoin_refinement_left hK Lay n hn).cohomologyInfl_injective
    (ffGlobalFormation hK) 1
    (fun i hi ↦ Nat.lt_one_iff.1 hi ▸ subsingleton_h1_ffGlobalFormation hK _)
    (hy.symm.trans (map_zero _).symm)

private theorem ffGlobalInv_infl (hK : IsFunctionField Fq K)
    {old new : NormalLayer (AbsoluteGaloisGroup K)} (T : LayerRefinement old new)
    (x : old.H (ffGlobalFormation hK) 2) :
    ffGlobalInv hK new (T.cohomologyInfl (ffGlobalFormation hK) 2 x) = ffGlobalInv hK old x := by
  obtain ⟨n, hn, y, hy⟩ := exists_constLayer_infl_eq hK old x
  have h1 : old.ground = new.ground := T.same_ground
  have hL : constLayer hK old.ground n hn = constLayer hK new.ground n hn :=
    congrArg (fun U ↦ constLayer hK U n hn) h1
  have hy' : (constJoin_refinement_right hK new n hn).cohomologyInfl (ffGlobalFormation hK) 2
        (hL ▸ y) =
      (constJoin_refinement_left hK new n hn).cohomologyInfl (ffGlobalFormation hK) 2
        (T.cohomologyInfl (ffGlobalFormation hK) 2 x) := by
    have hg : (constJoin hK new n hn).ground ≤ (constJoin hK old n hn).ground := by
      rw [ground_constJoin, ground_constJoin]; exact h1.ge
    have htop : (constJoin hK new n hn).top ≤ (constJoin hK old n hn).top :=
      inf_le_inf T.top_le (le_of_eq (congrArg NormalLayer.top hL.symm))
    have hs := layerMap_eq_of_eq (ffGlobalFormation hK) (A := constJoin hK old n hn)
      (B := constJoin hK new n hn) hg htop hy
    rw [cohomologyInfl_eq_layerMap, cohomologyInfl_eq_layerMap, layerMap_comp, layerMap_comp] at hs
    rw [cohomologyInfl_eq_layerMap, cohomologyInfl_eq_layerMap, cohomologyInfl_eq_layerMap,
      layerMap_comp]
    exact (layerMap_cast_dom _ hL _ _ _ _ y).trans hs
  rw [ffGlobalInv_eq hK new hn hy', ffGlobalInv_eq hK old hn hy, constInv_cast hK h1 n hn y]

private theorem ffGlobalInv_restrict (hK : IsFunctionField Fq K)
    {small big : NormalLayer (AbsoluteGaloisGroup K)} (R : LayerRestriction small big)
    (x : big.H (ffGlobalFormation hK) 2) :
    ffGlobalInv hK small (R.cohomologyRes (ffGlobalFormation hK) 2 x) =
      R.relativeDegree • ffGlobalInv hK big x := by
  obtain ⟨n, hn, y, hy⟩ := exists_constLayer_infl_eq hK big x
  let r := constDeg hK small.ground / constDeg hK big.ground
  have hr_mul : constDeg hK big.ground * r = constDeg hK small.ground :=
    Nat.mul_div_cancel' (constDeg_dvd_of_le hK R.ground_le)
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr_mul.symm ▸ constDeg_ne_zero hK small.ground)
  have hmr : n * r ≠ 0 := mul_ne_zero hn hr0
  let Rconst := constLayer_refinement hK big.ground hn hmr (dvd_mul_right n r)
  let y₁ := Rconst.cohomologyInfl (ffGlobalFormation hK) 2 y
  have hdeg : constDeg hK small.ground * n = constDeg hK big.ground * (n * r) := by
    rw [← hr_mul]; ring
  let y' : (constLayer hK small.ground n hn).H (ffGlobalFormation hK) 2 :=
    groupCohomology.map (constRestrictGalHom hK R.ground_le hmr hn hdeg)
      (constRestrictRepHom hK R.ground_le hmr hn hdeg) 2 y₁
  have hy' : (constJoin_refinement_right hK small n hn).cohomologyInfl (ffGlobalFormation hK) 2 y' =
      (constJoin_refinement_left hK small n hn).cohomologyInfl (ffGlobalFormation hK) 2
        (R.cohomologyRes (ffGlobalFormation hK) 2 x) := by
    have hg : (constJoin hK small n hn).ground ≤ (constJoin hK big n hn).ground := by
      rw [ground_constJoin, ground_constJoin]; exact R.ground_le
    have htop : (constJoin hK small n hn).top ≤ (constJoin hK big n hn).top :=
      inf_le_inf R.same_top.le ((constLayer_top_le_of_le hK R.ground_le hmr hn hdeg).trans
        Rconst.top_le)
    have hs := layerMap_eq_of_eq (ffGlobalFormation hK) (A := constJoin hK big n hn)
      (B := constJoin hK small n hn) hg htop hy
    rw [cohomologyInfl_eq_layerMap, cohomologyInfl_eq_layerMap, layerMap_comp, layerMap_comp] at hs
    rw [cohomologyInfl_eq_layerMap, cohomologyInfl_eq_layerMap, cohomologyRes_eq_layerMap,
      layerMap_comp]
    dsimp only [y', y₁]
    rw [constRestrict_eq_layerMap, cohomologyInfl_eq_layerMap, layerMap_comp, layerMap_comp]
    exact hs
  rw [ffGlobalInv_eq hK small hn hy', ffGlobalInv_eq hK big hn hy,
    constInv_restrict hK R.ground_le hmr hn hdeg y₁,
    constInv_infl hK big.ground hn hmr (dvd_mul_right n r) y, LayerRestriction.relativeDegree_def]

private theorem range_ffGlobalInv (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) :
    Set.range (ffGlobalInv hK Lay) =
      (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) Lay.degree : Set (AddCircle (1 : ℚ))) := by
  refine Set.Subset.antisymm ?_ fun t ht ↦ ?_
  · rintro _ ⟨x, rfl⟩
    refine AddSubgroup.torsionBy.nsmul_iff.2 ?_
    rw [← map_nsmul, Lay.degree_eq_natCard_gal, groupCohomology.natCard_nsmul_eq_zero (n := 1),
      map_zero]
  have hd : Lay.degree ≠ 0 := Lay.degree_pos.ne'
  obtain ⟨y, hy⟩ := (Set.ext_iff.1 (range_constInv hK Lay.ground Lay.degree hd) t).2 ht
  let J := constJoin hK Lay Lay.degree hd
  let T_left := constJoin_refinement_left hK Lay Lay.degree hd
  let yJ := (constJoin_refinement_right hK Lay Lay.degree hd).cohomologyInfl
    (ffGlobalFormation hK) 2 y
  have hinvJ : ffGlobalInv hK J yJ = t := by rw [ffGlobalInv_infl, ffGlobalInv_constLayer, hy]
  have hres : (J.subgroupRestriction T_left.galHom.ker).cohomologyRes
      (ffGlobalFormation hK) 2 yJ = 0 := by
    refine ffGlobalInv_injective hK _ ?_
    rw [ffGlobalInv_restrict, map_zero, hinvJ, T_left.relativeDegree_subgroupRestriction_ker]
    exact AddSubgroup.torsionBy.nsmul_iff.1 ht
  obtain ⟨x, hx⟩ := T_left.exists_cohomologyInfl_eq_of_cohomologyRes_eq_zero
    (ffGlobalFormation hK) (subsingleton_h1_ffGlobalFormation hK _) hres
  exact ⟨x, (ffGlobalInv_infl hK T_left x).symm.trans
    ((congrArg (ffGlobalInv hK J) hx).trans hinvJ)⟩

private theorem ffGlobalInv_conj (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) (g : AbsoluteGaloisGroup K)
    (x : Lay.H (ffGlobalFormation hK) 2) :
    ffGlobalInv hK (Lay.conjugate g)
        ((Lay.conjugateCohomologyIso (ffGlobalFormation hK) g 2).hom x) =
      ffGlobalInv hK Lay x := by
  obtain ⟨n, hn, y, hy⟩ := exists_constLayer_infl_eq hK Lay x
  have hground_conj : conjOpenSubgroup Lay.ground g = (Lay.conjugate g).ground := by
    ext u; rw [mem_conjOpenSubgroup, NormalLayer.mem_ground_conjugate]
  have hcg0 : (constLayer hK Lay.ground n hn).conjugate g =
      constLayer hK (conjOpenSubgroup Lay.ground g) n hn :=
    constLayer_conjugate hK Lay.ground n hn g
  have hcg1 : constLayer hK (conjOpenSubgroup Lay.ground g) n hn =
      constLayer hK (Lay.conjugate g).ground n hn :=
    congrArg (fun U ↦ constLayer hK U n hn) hground_conj
  have hJg_g : ((constJoin hK Lay n hn).conjugate g).ground =
      (constJoin hK (Lay.conjugate g) n hn).ground := by
    ext u
    exact ((constJoin hK Lay n hn).mem_ground_conjugate g).trans (Lay.mem_ground_conjugate g).symm
  have hJg_t : ((constJoin hK Lay n hn).conjugate g).top =
      (constJoin hK (Lay.conjugate g) n hn).top := by
    have hct := congrArg NormalLayer.top (hcg0.trans hcg1)
    ext u; rw [NormalLayer.mem_top_conjugate]; simp only [constJoin, OpenSubgroup.mem_inf]
    rw [← Lay.mem_top_conjugate g, ← (constLayer hK Lay.ground n hn).mem_top_conjugate g, hct]
  let z := ((constLayer hK Lay.ground n hn).conjugateCohomologyIso (ffGlobalFormation hK) g 2).hom y
  have hy' : (constJoin_refinement_right hK (Lay.conjugate g) n hn).cohomologyInfl
        (ffGlobalFormation hK) 2 (hcg1 ▸ (hcg0 ▸ z)) =
      (constJoin_refinement_left hK (Lay.conjugate g) n hn).cohomologyInfl
        (ffGlobalFormation hK) 2
        ((Lay.conjugateCohomologyIso (ffGlobalFormation hK) g 2).hom x) := by
    have hconj_eq := congrArg ((constJoin hK Lay n hn).conjugateCohomologyIso
      (ffGlobalFormation hK) g 2).hom hy
    rw [LayerRefinement.cohomologyInfl_comp_conjugateCohomologyIso_hom_apply,
      LayerRefinement.cohomologyInfl_comp_conjugateCohomologyIso_hom_apply] at hconj_eq
    have h1 := layerMap_eq_of_eq (ffGlobalFormation hK)
      (A := (constJoin hK Lay n hn).conjugate g)
      (B := constJoin hK (Lay.conjugate g) n hn) hJg_g.ge hJg_t.ge hconj_eq
    rw [cohomologyInfl_eq_layerMap, cohomologyInfl_eq_layerMap, layerMap_comp, layerMap_comp] at h1
    rw [cohomologyInfl_eq_layerMap, cohomologyInfl_eq_layerMap]
    have hgm : (constJoin hK (Lay.conjugate g) n hn).ground ≤
        (constLayer hK (conjOpenSubgroup Lay.ground g) n hn).ground :=
      hground_conj ▸ (constJoin_refinement_right hK (Lay.conjugate g) n hn).same_ground.ge
    have htm : (constJoin hK (Lay.conjugate g) n hn).top ≤
        (constLayer hK (conjOpenSubgroup Lay.ground g) n hn).top :=
      hcg1 ▸ (constJoin_refinement_right hK (Lay.conjugate g) n hn).top_le
    exact (layerMap_cast_dom _ hcg1 hgm htm _ _ (hcg0 ▸ z)).trans
      ((layerMap_cast_dom _ hcg0 _ _ hgm htm z).trans h1)
  rw [ffGlobalInv_eq hK (Lay.conjugate g) hn hy', ffGlobalInv_eq hK Lay hn hy,
    constInv_cast hK hground_conj n hn (hcg0 ▸ z)]
  exact constInv_conj hK Lay.ground n hn g y

/-- **The global function-field class formation** on `ffGlobalFormation hK`. -/
def ffGlobalClassFormation (hK : IsFunctionField Fq K) :
    ClassFormation (ffGlobalFormation hK) where
  subsingleton_h1 := subsingleton_h1_ffGlobalFormation hK
  inv := ffGlobalInv hK
  inv_injective := ffGlobalInv_injective hK
  range_inv := range_ffGlobalInv hK
  inv_restrict := ffGlobalInv_restrict hK
  inv_infl := ffGlobalInv_infl hK
  inv_conj := ffGlobalInv_conj hK

/-- On every constant-field layer, the global invariant agrees with `constInv`. -/
@[simp]
theorem ffGlobalClassFormation_inv_constLayer (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0)
    (y : (constLayer hK W n hn).H (ffGlobalFormation hK) 2) :
    (ffGlobalClassFormation hK).inv (constLayer hK W n hn) y = constInv hK W n hn y :=
  ffGlobalInv_constLayer hK W n hn y

/-- Evaluation of the global invariant on `constClass` in terms of the idele-class degree. -/
theorem ffGlobalClassFormation_inv_constClass (hK : IsFunctionField Fq K)
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) (n : ℕ) (hn : n ≠ 0)
    (x : (ffGlobalFormation hK).level W) :
    (ffGlobalClassFormation hK).inv (constLayer hK W n hn) (constClass hK W n hn x) =
      (((levelIdeleClassDegree hK W x : ℚ) /
        ((constDeg hK W * n : ℕ) : ℚ) : ℚ) : AddCircle (1 : ℚ)) := by
  rw [ffGlobalClassFormation_inv_constLayer, constInv_constClass]

end ClassFormation

end TauCeti.FunctionField
