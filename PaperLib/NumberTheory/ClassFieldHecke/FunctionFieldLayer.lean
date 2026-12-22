module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldCoeff
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.AbsoluteArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality

import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Norm
import TauCeti.NumberTheory.ClassFieldTheory.ClassField
import TauCeti.NumberTheory.ClassFieldTheory.Formation.GroundNorm

/-!
# Levels, Galois Module Structure, and Norms of the Global Function-Field Formation

For a global function field `K` over a finite field `Fq` with separable closure `Kˢ` and absolute
Galois group `G_K = Gal(Kˢ/K)`, this file establishes the three structural identifications for the
idele-class formation `ffGlobalFormation hK`:

1. **Levels** (`ffIdeleClassLevelEquiv`, `ffGlobalGroundEquiv`): for every open subgroup `U ≤ G_K`
   with fixed field `E`, `(C_{Kˢ})^U ≃ C_E`, compatibly with extensions of idele classes and
   Galois actions.
2. **Galois modules and cohomology** (`ffIdeleClassCohomologyEquiv`,
   `ffIdeleClassTateCohomologyIso`, `herbrandQuotient_rep_ffGlobalFormation`,
   `ffGlobalLayerCohomologyEquiv`): every finite normal layer `V ◁ U` has representation `C_E`
   over `Gal(E/F)` and the same cohomology, Tate cohomology, and Herbrand quotient.
3. **Norms** (`levelNorm_ffIdeleClassLevelEquiv`, `norm_ffIdeleClassLevelEquiv`,
   `ffGlobalNormQuotientEquiv`, `ffGlobalLayerNormQuotientEquiv`,
   `ffIdeleClassNormQuotientEquiv`): `Formation.levelNorm` between any open subgroups `W' ≤ W`
   with fixed fields `F ⊆ L` is the concrete idele-class norm `N_{L/F} : C_L → C_F`.
-/

public section

noncomputable section

open _root_.IntermediateField TauCeti.ClassFieldTheory

namespace TauCeti.FunctionField

private def ffBotAlgEquiv (K : Type) [Field K] :
    K ≃ₐ[K] ((⊥ : FiniteGaloisIntermediateField K (SeparableClosure K)) :
      IntermediateField K (SeparableClosure K)) :=
  AlgEquiv.ofBijective (Algebra.ofId K _)
    ⟨(Algebra.ofId K _).injective,
      fun x ↦ (mem_bot.1 x.property).imp fun _ hc ↦ Subtype.ext hc⟩

section Level

variable {Fq K : Type} [Field Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

local notation "Ω" => FiniteGaloisIntermediateField K (SeparableClosure K)

section OpenLevel

variable (hK : IsFunctionField Fq K) {E : IntermediateField K (SeparableClosure K)}
  [FiniteDimensional K E] {U : OpenSubgroup (AbsoluteGaloisGroup K)}
  (hU : fixedField U.toSubgroup = E)

private def ffIdeleToClassLevel :
    Additive (FunctionFieldIdeleGroup Fq E) →+ (ffGlobalFormation hK).level U :=
  AddMonoidHom.codRestrict ((ffIdeleClassCoeffEquiv hK).toAddMonoidHom.comp
      ((ffIdeleClassMk hK).toAddMonoidHom.comp (ffIdeleCoeffOfIntermediateField Fq K E)))
    _ fun a ↦ by
      have h := Formation.map_mem_level (ffIdeleClassHom hK) (ffIdeleLevelEquiv hK hU a).property
      rwa [ffIdeleLevelEquiv_apply_coe, ffIdeleClassHom_hom_apply] at h

private theorem coe_ffIdeleToClassLevel (a : Additive (FunctionFieldIdeleGroup Fq E)) :
    (ffIdeleToClassLevel hK hU a : (ffGlobalFormation hK).toRep.V) =
      ffIdeleClassCoeffEquiv hK
        (ffIdeleClassMk hK (ffIdeleCoeffOfIntermediateField Fq K E a)) :=
  rfl

include hU in
private theorem mem_principalIdeleSubgroup_of_ffIdeleClassMk_eq_zero
    {a : FunctionFieldIdeleGroup Fq E}
    (ha : ffIdeleClassMk hK (ffIdeleCoeffOfIntermediateField Fq K E (.ofMul a)) = 0) :
    a ∈ principalIdeleSubgroup (hK.finite_extension (E := E)) := by
  obtain ⟨y, hy⟩ := (ffIdeleClassMk_eq_zero_iff hK).1 ha
  have hyU : unitsCoeffEquivUnitsFormation K y ∈ (unitsFormation K).level U := by
    refine (unitsFormation K).mem_level.2 fun u hu ↦ ?_
    rw [← unitsCoeffEquivUnitsFormation_smul]
    refine congrArg _ (ffPrincipalIdele_injective hK ?_)
    rw [map_smul, hy, smul_ffIdeleCoeffOfIntermediateField_of_mem_fixingSubgroup
      (toSubgroup_eq_fixingSubgroup_of_fixedField_eq hU ▸ hu)]
  rw [mem_level_unitsFormation_iff, hU] at hyU
  set e : E := ⟨_, hyU⟩
  have he : e ≠ 0 := fun h ↦ y.toMul.ne_zero (congrArg Subtype.val h)
  refine ⟨Units.mk0 e he,
    Additive.ofMul.injective (ffIdeleCoeffOfIntermediateField_injective hK ?_)⟩
  rw [← ffPrincipalIdele_ofMul_map_algebraMap, ← hy]
  exact congrArg _ (Additive.toMul.injective (Units.ext rfl))

include hU in
private theorem ffIdeleToClassLevel_eq_zero_iff {a : FunctionFieldIdeleGroup Fq E} :
    ffIdeleToClassLevel hK hU (.ofMul a) = 0 ↔
      a ∈ principalIdeleSubgroup (hK.finite_extension (E := E)) := by
  rw [← ZeroMemClass.coe_eq_zero, coe_ffIdeleToClassLevel, AddEquiv.map_eq_zero_iff]
  refine ⟨mem_principalIdeleSubgroup_of_ffIdeleClassMk_eq_zero hK hU, ?_⟩
  rintro ⟨u, rfl⟩
  rw [ffIdeleClassMk_eq_zero_iff hK, ← ffPrincipalIdele_ofMul_map_algebraMap hK]
  exact ⟨_, rfl⟩

private theorem ker_ffIdeleToClassLevel :
    (AddMonoidHom.toMultiplicativeRight (ffIdeleToClassLevel hK hU)).ker =
      principalIdeleSubgroup (hK.finite_extension (E := E)) := by
  ext a
  exact MonoidHom.mem_ker.trans (ofAdd_eq_one.trans (ffIdeleToClassLevel_eq_zero_iff hK hU))

private theorem surjective_ffIdeleToClassLevel :
    Function.Surjective (ffIdeleToClassLevel hK hU) := by
  rintro ⟨z, hz⟩
  obtain ⟨c, rfl⟩ := (ffIdeleClassCoeffEquiv hK).surjective z
  obtain ⟨x, hx, rfl⟩ := exists_ffIdeleClassMk_eq_of_isClosed hK U.toSubgroup U.isClosed (c := c)
    fun u hu ↦ (ffIdeleClassCoeffEquiv hK).injective <| by
      rw [ffIdeleClassCoeffEquiv_smul]
      exact (ffGlobalFormation hK).mem_level.1 hz u hu
  obtain ⟨a, rfl⟩ := (mem_level_ffIdeleFormation_iff hK hU).1 <|
    (ffIdeleFormation Fq K).mem_level.2 fun u hu ↦ by rw [← ffIdeleCoeffEquiv_smul, hx u hu]
  exact ⟨a, rfl⟩

/-- Identification `C_E ≃+ (C_{Kˢ})^U` between the idele class group of the fixed field `E` of `U`
and the level of `ffGlobalFormation hK` at `U`. -/
def ffIdeleClassLevelEquiv :
    Additive (FunctionFieldIdeleClassGroup (hK.finite_extension (E := E))) ≃+
      (ffGlobalFormation hK).level U :=
  MulEquiv.toAdditiveLeft <|
    (QuotientGroup.quotientMulEquivOfEq (ker_ffIdeleToClassLevel hK hU).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (surjective_ffIdeleToClassLevel hK hU))

@[simp]
theorem ffIdeleClassLevelEquiv_mk (a : FunctionFieldIdeleGroup Fq E) :
    (dsimp% only ((ffIdeleClassLevelEquiv hK hU
        (.ofMul (a : FunctionFieldIdeleClassGroup (hK.finite_extension (E := E)))) :
          (ffGlobalFormation hK).level U) : (ffGlobalFormation hK).toRep.V)) =
      ffIdeleClassCoeffEquiv hK
        (ffIdeleClassMk hK (ffIdeleCoeffOfIntermediateField Fq K E (.ofMul a))) := by
  rfl

theorem ffIdeleClassLevelEquiv_ffIdeleEquiv (g : AbsoluteGaloisGroup K) (e : E ≃ₐ[Fq] E)
    (he : ∀ x : E, ((e x : E) : SeparableClosure K) = g x)
    (a : FunctionFieldIdeleGroup Fq E) :
    (dsimp% only ((ffIdeleClassLevelEquiv hK hU (.ofMul
        ((ffIdeleEquiv Fq e a : FunctionFieldIdeleGroup Fq E) :
          FunctionFieldIdeleClassGroup (hK.finite_extension (E := E)))) :
          (ffGlobalFormation hK).level U) : (ffGlobalFormation hK).toRep.V)) =
      (ffGlobalFormation hK).toRep.ρ g
        (ffIdeleClassLevelEquiv hK hU
          (.ofMul (a : FunctionFieldIdeleClassGroup (hK.finite_extension (E := E))))) := by
  rw [ffIdeleClassLevelEquiv_mk, ffIdeleClassLevelEquiv_mk,
    ← smul_ffIdeleCoeffOfIntermediateField g e he, map_smul, ffIdeleClassCoeffEquiv_smul]

theorem ffIdeleClassLevelEquiv_smul [Normal K E] (g : AbsoluteGaloisGroup K)
    (a : FunctionFieldIdeleGroup Fq E) :
    (dsimp% only ((ffIdeleClassLevelEquiv hK hU (.ofMul
        ((ffIdeleGaloisAction Fq K E (g.restrictNormal E) a : FunctionFieldIdeleGroup Fq E) :
          FunctionFieldIdeleClassGroup (hK.finite_extension (E := E)))) :
          (ffGlobalFormation hK).level U) : (ffGlobalFormation hK).toRep.V)) =
      (ffGlobalFormation hK).toRep.ρ g
        (ffIdeleClassLevelEquiv hK hU
          (.ofMul (a : FunctionFieldIdeleClassGroup (hK.finite_extension (E := E))))) := by
  rw [ffIdeleClassLevelEquiv_mk, ffIdeleClassLevelEquiv_mk,
    ← smul_ffIdeleCoeffOfIntermediateField_of_normal, map_smul, ffIdeleClassCoeffEquiv_smul]

theorem ffIdeleClassHom_ffIdeleLevelEquiv (a : FunctionFieldIdeleGroup Fq E) :
    (ffIdeleClassHom hK).hom (ffIdeleLevelEquiv hK hU (.ofMul a)) =
      ffIdeleClassLevelEquiv hK hU
        (.ofMul (a : FunctionFieldIdeleClassGroup (hK.finite_extension (E := E)))) := by
  rw [ffIdeleLevelEquiv_apply_coe, ffIdeleClassHom_hom_apply, ffIdeleClassLevelEquiv_mk]

end OpenLevel

theorem coe_ffIdeleClassLevelEquiv_ffIdeleClassExtension (hK : IsFunctionField Fq K)
    {F E : IntermediateField K (SeparableClosure K)} [FiniteDimensional K F]
    [FiniteDimensional K E] [Algebra F E] [IsScalarTower F E (SeparableClosure K)]
    [IsScalarTower Fq F E] [FiniteDimensional F E]
    {U W : OpenSubgroup (AbsoluteGaloisGroup K)}
    (hF : fixedField U.toSubgroup = F) (hE : fixedField W.toSubgroup = E)
    (c : FunctionFieldIdeleClassGroup (hK.finite_extension (E := F))) :
    (ffIdeleClassLevelEquiv hK hE
        (.ofMul (ffIdeleClassExtension (L := E) (hK.finite_extension (E := F)) c)) :
          (ffGlobalFormation hK).toRep.V) =
      (ffIdeleClassLevelEquiv hK hF (.ofMul c) : (ffGlobalFormation hK).toRep.V) := by
  induction c using QuotientGroup.induction_on with | H a => ?_
  rw [ffIdeleClassExtension_mk, ffIdeleClassLevelEquiv_mk, ffIdeleClassLevelEquiv_mk,
    ffIdeleCoeffOfIntermediateField_ffIdeleExtension]

theorem groundInclusion_ffIdeleClassLevelEquiv (hK : IsFunctionField Fq K)
    {F E : IntermediateField K (SeparableClosure K)} [FiniteDimensional K F]
    [FiniteDimensional K E] [Algebra F E] [IsScalarTower F E (SeparableClosure K)]
    [IsScalarTower Fq F E] [FiniteDimensional F E]
    {small big : NormalLayer (AbsoluteGaloisGroup K)} (T : LayerRestriction small big)
    (hF : fixedField big.ground.toSubgroup = F)
    (hE : fixedField small.ground.toSubgroup = E)
    (c : FunctionFieldIdeleClassGroup (hK.finite_extension (E := F))) :
    T.groundInclusion (ffGlobalFormation hK) (ffIdeleClassLevelEquiv hK hF (.ofMul c)) =
      ffIdeleClassLevelEquiv hK hE
        (.ofMul (ffIdeleClassExtension (L := E) (hK.finite_extension (E := F)) c)) := by
  apply Subtype.ext
  rw [LayerRestriction.groundInclusion_apply_coe,
    coe_ffIdeleClassLevelEquiv_ffIdeleClassExtension hK hF hE]

/-! ### Ground level -/

private theorem ffIdeleExtension_bot_eq_ffIdeleEquiv (a : FunctionFieldIdeleGroup Fq K) :
    ffIdeleExtension Fq K ((⊥ : Ω) : IntermediateField K (SeparableClosure K)) a =
      ffIdeleEquiv Fq ((ffBotAlgEquiv K).restrictScalars Fq) a := by
  apply Units.ext
  rw [coe_ffIdeleExtension, coe_ffIdeleEquiv]
  have h := ffAdeleEquiv_ffAdeleExtension Fq K (ffBotAlgEquiv K) (a : FunctionFieldAdeleRing Fq K)
  rw [ffAdeleExtension_self] at h
  exact h.symm

/-- Ground level identification `C_K ≃+ (C_{Kˢ})^{G_K}`. -/
def ffGlobalGroundEquiv (hK : IsFunctionField Fq K) :
    Additive (FunctionFieldIdeleClassGroup hK) ≃+ (ffGlobalFormation hK).level ⊤ :=
  (ffIdeleClassEquiv hK (hK.finite_extension (E := (⊥ : Ω)))
      ((ffBotAlgEquiv K).restrictScalars Fq)).toAdditive.trans
    (ffIdeleClassLevelEquiv hK (E := ((⊥ : Ω) : IntermediateField K (SeparableClosure K)))
      (TauCeti.fixedField_toSubgroup_top K))

@[simp]
theorem ffGlobalGroundEquiv_mk (hK : IsFunctionField Fq K) (a : FunctionFieldIdeleGroup Fq K) :
    (dsimp% only ((ffGlobalGroundEquiv hK (.ofMul (a : FunctionFieldIdeleClassGroup hK)) :
        (ffGlobalFormation hK).level ⊤) : (ffGlobalFormation hK).toRep.V)) =
      ffIdeleClassCoeffEquiv hK (ffIdeleClassMk hK (ffIdeleCoeffOf Fq K ⊥
        (.ofMul (ffIdeleExtension Fq K
          ((⊥ : Ω) : IntermediateField K (SeparableClosure K)) a)))) := by
  simp only [ffGlobalGroundEquiv, AddEquiv.trans_apply, MulEquiv.toAdditive_apply_apply,
    toMul_ofMul, ffIdeleClassEquiv_mk, ← ffIdeleExtension_bot_eq_ffIdeleEquiv,
    ffIdeleClassLevelEquiv_mk, ffIdeleCoeffOfIntermediateField_coe]

end Level

/-! ### Galois module structure and cohomology of layers -/

section GaloisModule

variable {Fq K : Type} [Field Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

theorem ffIdeleClassRep_ρ_mk {F L : Type} [Field F] [Field L]
    [Algebra Fq F] [Algebra Fq L] [Algebra F L] [IsScalarTower Fq F L]
    (hL : IsFunctionField Fq L) (τ : L ≃ₐ[F] L) (a : FunctionFieldIdeleGroup Fq L) :
    (ffIdeleClassRep (k := Fq) (F := F) hL).ρ τ
        (.ofMul (a : FunctionFieldIdeleClassGroup hL)) =
      .ofMul ((ffIdeleGaloisAction Fq F L τ a : FunctionFieldIdeleGroup Fq L) :
        FunctionFieldIdeleClassGroup hL) :=
  congrArg Additive.ofMul (ffIdeleClass_smul_mk hL τ a)

section LayerRep

variable (hK : IsFunctionField Fq K) (L : NormalLayer (AbsoluteGaloisGroup K))
  {E : IntermediateField K (SeparableClosure K)} [FiniteDimensional K E]
  {F : Type} [Field F] [Algebra Fq F] [Algebra F E] [IsScalarTower Fq F E]
  (hE : fixedField L.top.toSubgroup = E) {e : L.Gal ≃* Gal(E/F)}
  (he : ∀ (u : L.ground) (x : E),
    ((e u x : E) : SeparableClosure K) = (u : AbsoluteGaloisGroup K) x)

include he in
theorem ffIdeleClassLevelEquiv_ρ (τ : Gal(E/F))
    (c : (ffIdeleClassRep (k := Fq) (F := F) (hK.finite_extension (E := E))).V) :
    ffIdeleClassLevelEquiv hK hE
        ((ffIdeleClassRep (k := Fq) (F := F) (hK.finite_extension (E := E))).ρ τ c) =
      (L.rep (ffGlobalFormation hK)).ρ (e.symm τ) (ffIdeleClassLevelEquiv hK hE c) := by
  obtain ⟨γ, rfl⟩ := e.surjective τ
  rw [MulEquiv.symm_apply_apply]
  induction γ using QuotientGroup.induction_on with | H u => ?_
  obtain ⟨a, rfl⟩ : ∃ a : FunctionFieldIdeleGroup Fq E,
      (Additive.ofMul (a : FunctionFieldIdeleClassGroup (hK.finite_extension (E := E))) :
        (ffIdeleClassRep (k := Fq) (F := F) (hK.finite_extension (E := E))).V) = c :=
    (QuotientGroup.mk_surjective (Additive.toMul c)).imp fun _ ha ↦ congrArg Additive.ofMul ha
  rw [ffIdeleClassRep_ρ_mk, ffIdeleGaloisAction_apply]
  exact Subtype.ext ((ffIdeleClassLevelEquiv_ffIdeleEquiv hK hE (u : AbsoluteGaloisGroup K)
    ((e u).restrictScalars Fq) (he u) a).trans (L.rep_ρ_mk_apply_coe _ u _).symm)

include he in
theorem isIntertwiningMap_ffIdeleClassLevelEquiv :
    (ffIdeleClassRep (k := Fq) (F := F) (hK.finite_extension (E := E))).ρ.IsIntertwiningMap
      ((L.rep (ffGlobalFormation hK)).ρ.comp (e.symm : Gal(E/F) →* L.Gal))
      ((ffIdeleClassLevelEquiv hK hE :
        (ffIdeleClassRep (k := Fq) (F := F) (hK.finite_extension (E := E))).V ≃+
          (L.rep (ffGlobalFormation hK)).V)
        |>.toIntLinearEquiv.toLinearMap) :=
  ⟨ffIdeleClassLevelEquiv_ρ hK L hE he⟩

/-- Cohomology of a layer of `ffGlobalFormation hK` is `Hⁿ(Gal(E/F), C_E)`. -/
def ffIdeleClassCohomologyEquiv (n : ℕ) :
    L.H (ffGlobalFormation hK) n ≃+
      groupCohomology (ffIdeleClassRep (k := Fq) (F := F) (hK.finite_extension (E := E))) n :=
  (groupCohomology.mapIso e.symm (ffIdeleClassLevelEquiv hK hE).toIntLinearEquiv
    (fun τ ↦ LinearMap.ext (ffIdeleClassLevelEquiv_ρ hK L hE he τ))
    n).toLinearEquiv.toAddEquiv.symm

/-- Tate cohomology of a layer of `ffGlobalFormation hK` is `Hⁿ_T(Gal(E/F), C_E)`. -/
def ffIdeleClassTateCohomologyIso [FiniteDimensional F E] (n : ℤ) :
    L.TateH (ffGlobalFormation hK) n ≅
      tateCohomology (ffIdeleClassRep (k := Fq) (F := F) (hK.finite_extension (E := E))) n :=
  (TateCohomology.mapIso (isIntertwiningMap_ffIdeleClassLevelEquiv hK L hE he) n).symm

include hE he in
theorem herbrandQuotient_rep_ffGlobalFormation [FiniteDimensional F E] :
    TateCohomology.herbrandQuotient (L.rep (ffGlobalFormation hK)) =
      TateCohomology.herbrandQuotient
        (ffIdeleClassRep (k := Fq) (F := F) (hK.finite_extension (E := E))) :=
  (TateCohomology.herbrandQuotient_eq_of_isIntertwiningMap
    (isIntertwiningMap_ffIdeleClassLevelEquiv hK L hE he)).symm

end LayerRep

section CongrAndLayer

variable {L M : Type} [Field L] [Field M] [Algebra Fq L] [Algebra Fq M]
  [Algebra K L] [Algebra K M] [IsScalarTower Fq K L] [IsScalarTower Fq K M]

omit [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)] in
theorem ffIdeleClassEquiv_smul (hL : IsFunctionField Fq L) (hM : IsFunctionField Fq M)
    (e : L ≃ₐ[K] M) (σ : L ≃ₐ[K] L) (c : FunctionFieldIdeleClassGroup hL) :
    let _ := ffIdeleClassMulDistribMulAction (F := K) hL
    let _ := ffIdeleClassMulDistribMulAction (F := K) hM
    ffIdeleClassEquiv hL hM (e.restrictScalars Fq) (σ • c) =
      e.autCongr σ • ffIdeleClassEquiv hL hM (e.restrictScalars Fq) c := by
  let _ := ffIdeleClassMulDistribMulAction (F := K) hL
  let _ := ffIdeleClassMulDistribMulAction (F := K) hM
  dsimp only
  induction c using QuotientGroup.induction_on with | H a => ?_
  rw [ffIdeleClass_smul_mk, ffIdeleClassEquiv_mk, ffIdeleClassEquiv_mk, ffIdeleClass_smul_mk]
  congr 1
  apply Units.ext
  rw [coe_ffIdeleEquiv, coe_ffIdeleGaloisAction, coe_ffIdeleGaloisAction, coe_ffIdeleEquiv,
    ffAdeleGaloisAction_apply, ffAdeleGaloisAction_apply, ← RingEquiv.trans_apply,
    ffAdeleEquiv_trans, ← RingEquiv.trans_apply, ffAdeleEquiv_trans]
  have heq : (σ.restrictScalars Fq).trans (e.restrictScalars Fq) =
      (e.restrictScalars Fq).trans ((e.autCongr σ).restrictScalars Fq) := by
    ext x
    simp [AlgEquiv.autCongr_apply]
  rw [heq]

/-- A `K`-isomorphism `L ≃ₐ[K] M` identifies `Hⁿ(Aut(L/K), C_L)` with `Hⁿ(Aut(M/K), C_M)`. -/
def ffIdeleClassCohomologyCongr (hL : IsFunctionField Fq L) (hM : IsFunctionField Fq M)
    (e : L ≃ₐ[K] M) (n : ℕ) :
    groupCohomology (ffIdeleClassRep (k := Fq) (F := K) hL) n ≃+
      groupCohomology (ffIdeleClassRep (k := Fq) (F := K) hM) n :=
  (groupCohomology.mapIso e.autCongr
    (ffIdeleClassEquiv hL hM (e.restrictScalars Fq)).toAdditive.toIntLinearEquiv
    (fun σ ↦ LinearMap.ext fun c ↦
      congrArg Additive.ofMul (ffIdeleClassEquiv_smul hL hM e σ (Additive.toMul c)))
    n).toLinearEquiv.toAddEquiv

/-- Cohomology of the layer of a finite Galois extension `L/K` is `Hⁿ(Gal(L/K), C_L)`. -/
def ffGlobalLayerCohomologyEquiv (hK : IsFunctionField Fq K) [FiniteDimensional K L]
    [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K) (n : ℕ) :
    (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).H (ffGlobalFormation hK) n ≃+
      groupCohomology (ffIdeleClassRep (k := Fq) (F := K) (hK.finite_extension (E := L))) n :=
  have _ : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  (ffIdeleClassCohomologyEquiv hK (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L))
    (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι)
    (e := (layerGalEquiv ι).trans ι.equivFieldRange.autCongr)
    (coe_autCongr_layerGalEquiv_mk_apply ι) n).trans
    (ffIdeleClassCohomologyCongr (hK.finite_extension (E := ι.fieldRange))
      (hK.finite_extension (E := L)) ι.equivFieldRange.symm n)

theorem subsingleton_groupCohomology_ffIdeleClassRep_iff_subsingleton_H
    (hK : IsFunctionField Fq K) [FiniteDimensional K L] [IsGalois K L] (n : ℕ) :
    Subsingleton
        (groupCohomology (ffIdeleClassRep (k := Fq) (F := K) (hK.finite_extension (E := L))) n) ↔
      Subsingleton
        ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).H (ffGlobalFormation hK) n) :=
  (ffGlobalLayerCohomologyEquiv hK IsSepClosed.lift n).subsingleton_congr.symm

end CongrAndLayer

end GaloisModule

/-! ### Norms of the idele-class formation -/

section Norm

variable {Fq K : Type} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

local notation "Ω" => FiniteGaloisIntermediateField K (SeparableClosure K)

omit [Finite Fq] in
private theorem ffIdeleCoeffOf_bot_ffIdeleExtension (E : Ω) (b : FunctionFieldIdeleGroup Fq K) :
    ffIdeleCoeffOf Fq K ⊥ (.ofMul (ffIdeleExtension Fq K
        ((⊥ : Ω) : IntermediateField K (SeparableClosure K)) b)) =
      ffIdeleCoeffOf Fq K E (.ofMul (ffIdeleExtension Fq K E b)) := by
  rw [← ffIdeleCoeffOf_ffIdeleTransition (bot_le : (⊥ : Ω) ≤ E)]
  refine congrArg _ (congrArg _ (Units.ext ?_))
  let _ := ffInclAlg (bot_le : ((⊥ : Ω) : IntermediateField K (SeparableClosure K)) ≤ E)
  have _ : IsScalarTower Fq ((⊥ : Ω) : IntermediateField K (SeparableClosure K)) E :=
    ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : IsScalarTower K ((⊥ : Ω) : IntermediateField K (SeparableClosure K)) E :=
    ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : IsScalarTower ((⊥ : Ω) : IntermediateField K (SeparableClosure K)) E
      (SeparableClosure K) := ⟨fun _ _ _ ↦ mul_assoc _ _ _⟩
  have _ : FiniteDimensional ((⊥ : Ω) : IntermediateField K (SeparableClosure K)) E :=
    ffInclAlg_finiteDimensional E
      (bot_le : ((⊥ : Ω) : IntermediateField K (SeparableClosure K)) ≤ E)
  rw [coe_ffIdeleTransition, ffAdeleTransition_apply (bot_le : (⊥ : Ω) ≤ E),
    ← coe_ffIdeleExtension]
  exact congrArg Units.val (DFunLike.congr_fun
    (ffIdeleExtension_comp Fq K ((⊥ : Ω) : IntermediateField K (SeparableClosure K)) E) b)

omit [Finite Fq] in
private theorem ffIdeleClassCoeffEquiv_ffIdeleCoeffOf_prod (hK : IsFunctionField Fq K) (E : Ω)
    {ι : Type*} [Fintype ι] (f : ι → FunctionFieldIdeleGroup Fq E) :
    ffIdeleClassCoeffEquiv hK (ffIdeleClassMk hK (ffIdeleCoeffOf Fq K E (.ofMul (∏ i, f i)))) =
      ∑ i, ffIdeleClassCoeffEquiv hK (ffIdeleClassMk hK
        (ffIdeleCoeffOf Fq K E (.ofMul (f i)))) := by
  rw [ofMul_prod, map_sum (ffIdeleCoeffOf Fq K E), map_sum (ffIdeleClassMk hK),
    map_sum (ffIdeleClassCoeffEquiv hK)]

omit [Finite Fq] in
private theorem ffIdeleClassCoeffEquiv_ffIdeleCoeffOf_smul (hK : IsFunctionField Fq K) (E : Ω)
    (g : AbsoluteGaloisGroup K) (a : FunctionFieldIdeleGroup Fq E) :
    (ffGlobalFormation hK).toRep.ρ g
        (ffIdeleClassCoeffEquiv hK (ffIdeleClassMk hK (ffIdeleCoeffOf Fq K E (.ofMul a)))) =
      ffIdeleClassCoeffEquiv hK (ffIdeleClassMk hK (ffIdeleCoeffOf Fq K E
        (.ofMul (ffIdeleGaloisAction Fq K E (g.restrictNormal E) a)))) := by
  rw [← ffIdeleClassCoeffEquiv_smul, ← map_smul (ffIdeleClassMk hK), smul_ffIdeleCoeffOf]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex in
private theorem coe_levelNorm_ffIdeleClassLevelEquiv (hK : IsFunctionField Fq K) (E : Ω)
    {W W₀ : OpenSubgroup (AbsoluteGaloisGroup K)} (h : W ≤ W₀) (hW₀ : W₀ = ⊤)
    (hW : fixedField W.toSubgroup = E)
    (c : FunctionFieldIdeleClassGroup (hK.finite_extension (E := E))) :
    ((ffGlobalFormation hK).levelNorm h (ffIdeleClassLevelEquiv hK hW (.ofMul c)) :
        (ffGlobalFormation hK).toRep.V) =
      (ffGlobalGroundEquiv hK (.ofMul (ffIdeleClassNorm (L := E) hK c)) :
        (ffGlobalFormation hK).toRep.V) := by
  subst hW₀
  induction c using QuotientGroup.induction_on with | H a => ?_
  have hprod := prod_restrictNormal_out hW fun σ ↦
    (ffIdeleGaloisAction Fq K E σ a : FunctionFieldIdeleGroup Fq E)
  rw [Formation.levelNorm_top_apply_coe, finsum_eq_sum_of_fintype, ffIdeleClassLevelEquiv_mk,
    ffIdeleCoeffOfIntermediateField_coe, ffIdeleClassNorm_mk, ffGlobalGroundEquiv_mk,
    ffIdeleCoeffOf_bot_ffIdeleExtension, ffIdeleExtension_ffIdeleNorm, ← hprod,
    ffIdeleClassCoeffEquiv_ffIdeleCoeffOf_prod]
  exact Finset.sum_congr rfl fun q _ ↦ ffIdeleClassCoeffEquiv_ffIdeleCoeffOf_smul hK E q.out a

theorem norm_ffIdeleClassLevelEquiv (hK : IsFunctionField Fq K) (E : Ω)
    {V : OpenNormalSubgroup (AbsoluteGaloisGroup K)}
    (hV : fixedField (NormalLayer.ofOpenNormal V).top.toSubgroup = E)
    (c : FunctionFieldIdeleClassGroup (hK.finite_extension (E := E))) :
    (NormalLayer.ofOpenNormal V).norm (ffGlobalFormation hK)
        (ffIdeleClassLevelEquiv hK hV (.ofMul c)) =
      NormalLayer.groundEquivOfOpenNormal (ffGlobalFormation hK) V
        (ffGlobalGroundEquiv hK (.ofMul (ffIdeleClassNorm (L := E) hK c))) := by
  refine Subtype.ext ?_
  rw [← LinearMap.toAddMonoidHom_coe, NormalLayer.toAddMonoidHom_norm,
    NormalLayer.groundEquivOfOpenNormal_apply_coe]
  exact coe_levelNorm_ffIdeleClassLevelEquiv hK E _ (NormalLayer.ground_ofOpenNormal V) hV c

theorem levelNorm_top_ffIdeleClassLevelEquiv (hK : IsFunctionField Fq K) (E : Ω)
    {W : OpenSubgroup (AbsoluteGaloisGroup K)} (h : W ≤ ⊤) (hW : fixedField W.toSubgroup = E)
    (c : FunctionFieldIdeleClassGroup (hK.finite_extension (E := E))) :
    (ffGlobalFormation hK).levelNorm h (ffIdeleClassLevelEquiv hK hW (.ofMul c)) =
      ffGlobalGroundEquiv hK (.ofMul (ffIdeleClassNorm (L := E) hK c)) :=
  Subtype.ext (coe_levelNorm_ffIdeleClassLevelEquiv hK E h rfl hW c)

theorem ffGlobalGroundEquiv_mem_normSubgroup_iff (hK : IsFunctionField Fq K) (E : Ω)
    {V : OpenNormalSubgroup (AbsoluteGaloisGroup K)}
    (hV : fixedField (NormalLayer.ofOpenNormal V).top.toSubgroup = E)
    (c : FunctionFieldIdeleClassGroup hK) :
    NormalLayer.groundEquivOfOpenNormal (ffGlobalFormation hK) V
        (ffGlobalGroundEquiv hK (.ofMul c)) ∈
        (NormalLayer.ofOpenNormal V).normSubgroup (ffGlobalFormation hK) ↔
      c ∈ (ffIdeleClassNorm (L := E) hK).toMonoidHom.range := by
  rw [NormalLayer.mem_normSubgroup, (ffIdeleClassLevelEquiv hK hV).surjective.exists,
    Additive.ofMul.surjective.exists, MonoidHom.mem_range]
  refine exists_congr fun x ↦ ?_
  rw [norm_ffIdeleClassLevelEquiv, EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq,
    EmbeddingLike.apply_eq_iff_eq, ContinuousMonoidHom.coe_toMonoidHom]
  exact Iff.rfl

/-- Norm quotient of the layer of `E : Ω` is `C_K / N_{E/K}(C_E)`. -/
def ffGlobalNormQuotientEquiv (hK : IsFunctionField Fq K) (E : Ω)
    {V : OpenNormalSubgroup (AbsoluteGaloisGroup K)}
    (hV : fixedField (NormalLayer.ofOpenNormal V).top.toSubgroup = E) :
    Additive (FunctionFieldIdeleClassGroup hK ⧸
        (ffIdeleClassNorm (L := E) hK).toMonoidHom.range) ≃+
      (NormalLayer.ofOpenNormal V).NormQuotient (ffGlobalFormation hK) :=
  (NormalLayer.ofOpenNormal V).normQuotientEquivOfGroundEquiv (ffGlobalFormation hK)
    ((ffGlobalGroundEquiv hK).trans
      (NormalLayer.groundEquivOfOpenNormal (ffGlobalFormation hK) V))
    (ffGlobalGroundEquiv_mem_normSubgroup_iff hK E hV)

theorem ffGlobalNormQuotientEquiv_mk (hK : IsFunctionField Fq K) (E : Ω)
    {V : OpenNormalSubgroup (AbsoluteGaloisGroup K)}
    (hV : fixedField (NormalLayer.ofOpenNormal V).top.toSubgroup = E)
    (c : FunctionFieldIdeleClassGroup hK) :
    ffGlobalNormQuotientEquiv hK E hV
        (.ofMul (c : FunctionFieldIdeleClassGroup hK ⧸
          (ffIdeleClassNorm (L := E) hK).toMonoidHom.range)) =
      (NormalLayer.ofOpenNormal V).normQuotientMk (ffGlobalFormation hK)
        (NormalLayer.groundEquivOfOpenNormal (ffGlobalFormation hK) V
          (ffGlobalGroundEquiv hK (.ofMul c))) :=
  NormalLayer.normQuotientEquivOfGroundEquiv_mk _ _ _ _ c

section LayerNorm

variable (L : Type*) [Field L] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
  [FiniteDimensional K L] [IsGalois K L]

theorem ffGlobalGroundEquiv_mem_layerNormSubgroup_iff (hK : IsFunctionField Fq K)
    (c : FunctionFieldIdeleClassGroup hK) :
    NormalLayer.groundEquivOfOpenNormal (ffGlobalFormation hK) (fixingOpenNormalSubgroup K L)
        (ffGlobalGroundEquiv hK (.ofMul c)) ∈
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).normSubgroup
          (ffGlobalFormation hK) ↔
      c ∈ (ffIdeleClassNorm (L := L) hK).toMonoidHom.range := by
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  have _ : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  have _ : IsGalois K ι.fieldRange := IsGalois.of_algEquiv ι.equivFieldRange
  obtain ⟨E, hE⟩ : ∃ E : Ω, (E : IntermediateField K (SeparableClosure K)) = ι.fieldRange :=
    ⟨⟨ι.fieldRange⟩, rfl⟩
  have hV : fixedField (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).top.toSubgroup =
      E := by
    rw [NormalLayer.top_ofOpenNormal, fixingOpenNormalSubgroup_toSubgroup ι,
      InfiniteGalois.fixedField_fixingSubgroup, hE]
  rw [ffGlobalGroundEquiv_mem_normSubgroup_iff hK E hV,
    range_ffIdeleClassNorm_eq_of_algEquiv hK
      (ι.equivFieldRange.trans (IntermediateField.equivOfEq hE.symm))]

/-- Norm quotient of the layer of a finite Galois extension `L/K` is `C_K / N_{L/K}(C_L)`. -/
def ffGlobalLayerNormQuotientEquiv (hK : IsFunctionField Fq K) :
    Additive (FunctionFieldIdeleClassGroup hK ⧸
        (ffIdeleClassNorm (L := L) hK).toMonoidHom.range) ≃+
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).NormQuotient
        (ffGlobalFormation hK) :=
  (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).normQuotientEquivOfGroundEquiv
    (ffGlobalFormation hK) ((ffGlobalGroundEquiv hK).trans
      (NormalLayer.groundEquivOfOpenNormal (ffGlobalFormation hK)
        (fixingOpenNormalSubgroup K L)))
    (ffGlobalGroundEquiv_mem_layerNormSubgroup_iff L hK)

theorem ffGlobalLayerNormQuotientEquiv_mk (hK : IsFunctionField Fq K)
    (c : FunctionFieldIdeleClassGroup hK) :
    ffGlobalLayerNormQuotientEquiv L hK
        (.ofMul (c : FunctionFieldIdeleClassGroup hK ⧸
          (ffIdeleClassNorm (L := L) hK).toMonoidHom.range)) =
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).normQuotientMk
        (ffGlobalFormation hK)
        (NormalLayer.groundEquivOfOpenNormal (ffGlobalFormation hK)
          (fixingOpenNormalSubgroup K L) (ffGlobalGroundEquiv hK (.ofMul c))) :=
  NormalLayer.normQuotientEquivOfGroundEquiv_mk _ _ _ _ c

end LayerNorm

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex in
omit [Finite Fq] in
private theorem ffLevelNorm_apply_coe (hK : IsFunctionField Fq K)
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)} (h : W' ≤ W)
    (x : (ffGlobalFormation hK).level W') :
    ((ffGlobalFormation hK).levelNorm h x : (ffGlobalFormation hK).toRep.V) =
      ∑ q : W.toSubgroup ⧸ W'.toSubgroup.subgroupOf W.toSubgroup,
        (ffGlobalFormation hK).toRep.ρ (q.out : AbsoluteGaloisGroup K) x := by
  rw [Formation.levelNorm_apply_coe, finsum_eq_sum_of_fintype]

private theorem ffIdeleClassCoeffEquiv_ffIdeleCoeffOf_ffIdeleNorm_of_prod
    (hK : IsFunctionField Fq K) {F L : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K F] [Algebra F L] [IsScalarTower Fq F L] [FiniteDimensional F L]
    (M : Ω) [Algebra L M] [Algebra F M]
    [IsScalarTower Fq L M] [IsScalarTower Fq F M]
    [IsScalarTower F M (SeparableClosure K)]
    [IsScalarTower F L M] [FiniteDimensional L M] [FiniteDimensional F M]
    {ι : Type*} [Fintype ι] (σ : ι → (M ≃ₐ[F] M))
    (hσ : ∀ y : L, algebraMap F M (Algebra.norm F y) = ∏ q, σ q (algebraMap L M y))
    (a : FunctionFieldIdeleGroup Fq L) :
    ffIdeleClassCoeffEquiv hK (ffIdeleClassMk hK
        (ffIdeleCoeffOfIntermediateField Fq K F
          (.ofMul (ffIdeleNorm Fq F L (hK.finite_extension (E := F)) a)))) =
      ∑ q, ffIdeleClassCoeffEquiv hK (ffIdeleClassMk hK (ffIdeleCoeffOf Fq K M
        (.ofMul (ffIdeleEquiv Fq ((σ q).restrictScalars Fq)
          (ffIdeleExtension Fq L M a))))) := by
  have h1 : ffIdeleCoeffOfIntermediateField Fq K F
        (.ofMul (ffIdeleNorm Fq F L (hK.finite_extension (E := F)) a)) =
      ffIdeleCoeffOf Fq K M (.ofMul (ffIdeleExtension Fq F M
        (ffIdeleNorm Fq F L (hK.finite_extension (E := F)) a))) :=
    (ffIdeleCoeffOf_ffIdeleExtension M _).symm
  have h2 : ffIdeleExtension Fq F M
        (ffIdeleNorm Fq F L (hK.finite_extension (E := F)) a) =
      ∏ q, ffIdeleEquiv Fq ((σ q).restrictScalars Fq) (ffIdeleExtension Fq L M a) :=
    ffIdeleExtension_ffIdeleNorm_of_algebraMap_norm_eq_prod Fq F L
      (hK.finite_extension (E := F)) M σ hσ a
  have h3 := ffIdeleClassCoeffEquiv_ffIdeleCoeffOf_prod hK M
    (fun q ↦ ffIdeleEquiv Fq ((σ q).restrictScalars Fq) (ffIdeleExtension Fq L M a))
  exact (congrArg (fun x ↦ ffIdeleClassCoeffEquiv hK (ffIdeleClassMk hK x)) h1).trans
    ((congrArg (fun x ↦ ffIdeleClassCoeffEquiv hK
      (ffIdeleClassMk hK (ffIdeleCoeffOf Fq K M (.ofMul x)))) h2).trans h3)

private theorem coe_ffIdeleClassLevelEquiv_ffIdeleClassNorm_mk
    (hK : IsFunctionField Fq K) {F L : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K F] [Algebra F L] [IsScalarTower Fq F L] [FiniteDimensional F L]
    {W : OpenSubgroup (AbsoluteGaloisGroup K)} (hF : fixedField W.toSubgroup = F)
    (M : Ω) [Algebra L M] [Algebra F M] [IsScalarTower Fq L M] [IsScalarTower Fq F M]
    [IsScalarTower F M (SeparableClosure K)]
    [IsScalarTower F L M] [FiniteDimensional L M] [FiniteDimensional F M]
    {ι : Type*} [Fintype ι] (σ : ι → (M ≃ₐ[F] M))
    (hσ : ∀ y : L, algebraMap F M (Algebra.norm F y) = ∏ q, σ q (algebraMap L M y))
    (a : FunctionFieldIdeleGroup Fq L) :
    (ffIdeleClassLevelEquiv hK hF
        (.ofMul (ffIdeleClassNorm (L := L) (hK.finite_extension (E := F))
          (QuotientGroup.mk a))) : (ffGlobalFormation hK).toRep.V) =
      ∑ q, ffIdeleClassCoeffEquiv hK (ffIdeleClassMk hK (ffIdeleCoeffOf Fq K M
        (.ofMul (ffIdeleEquiv Fq ((σ q).restrictScalars Fq)
          (ffIdeleExtension Fq L M a))))) :=
  (congrArg (fun c ↦ (ffIdeleClassLevelEquiv hK hF (.ofMul c) :
      (ffGlobalFormation hK).toRep.V))
      (ffIdeleClassNorm_mk (L := L) (hK.finite_extension (E := F)) a)).trans
    ((ffIdeleClassLevelEquiv_mk hK hF _).trans
      (ffIdeleClassCoeffEquiv_ffIdeleCoeffOf_ffIdeleNorm_of_prod hK M σ hσ a))

omit [Finite Fq] in
private theorem smul_ffIdeleClassLevelEquiv_mk_eq
    (hK : IsFunctionField Fq K) {L : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K L] {W' : OpenSubgroup (AbsoluteGaloisGroup K)}
    (hL : fixedField W'.toSubgroup = L)
    (M : Ω) [Algebra L M] [IsScalarTower Fq L M] [IsScalarTower L M (SeparableClosure K)]
    [FiniteDimensional L M] (g : AbsoluteGaloisGroup K) (e : M ≃ₐ[Fq] M)
    (he : e = (g.restrictNormal M).restrictScalars Fq) (a : FunctionFieldIdeleGroup Fq L) :
    (ffGlobalFormation hK).toRep.ρ g
        (ffIdeleClassLevelEquiv hK hL (.ofMul (QuotientGroup.mk a)) :
          (ffGlobalFormation hK).toRep.V) =
      ffIdeleClassCoeffEquiv hK (ffIdeleClassMk hK (ffIdeleCoeffOf Fq K M
        (.ofMul (ffIdeleEquiv Fq e (ffIdeleExtension Fq L M a))))) := by
  refine (congrArg ((ffGlobalFormation hK).toRep.ρ g)
    (ffIdeleClassLevelEquiv_mk hK hL a)).trans ?_
  refine (congrArg (fun x ↦ (ffGlobalFormation hK).toRep.ρ g
    (ffIdeleClassCoeffEquiv hK (ffIdeleClassMk hK x)))
    (ffIdeleCoeffOf_ffIdeleExtension M _).symm).trans ?_
  refine (ffIdeleClassCoeffEquiv_ffIdeleCoeffOf_smul hK M g
    (ffIdeleExtension Fq L M a)).trans ?_
  rw [ffIdeleGaloisAction_apply, he]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex in
private theorem coe_levelNorm_ffIdeleClassLevelEquiv_of_eq
    (hK : IsFunctionField Fq K) {F L : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K F] [FiniteDimensional K L] [Algebra F L]
    [IsScalarTower Fq F L] [FiniteDimensional F L]
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)} (h : W' ≤ W)
    (hF : fixedField W.toSubgroup = F) (hL : fixedField W'.toSubgroup = L)
    (a : FunctionFieldIdeleGroup Fq L)
    (f : (W.toSubgroup ⧸ W'.toSubgroup.subgroupOf W.toSubgroup) →
      (ffGlobalFormation hK).toRep.V)
    (h1 : ∀ q, (ffGlobalFormation hK).toRep.ρ (q.out : AbsoluteGaloisGroup K)
      (ffIdeleClassLevelEquiv hK hL (.ofMul (QuotientGroup.mk a))) = f q)
    (h2 : (ffIdeleClassLevelEquiv hK hF
        (.ofMul (ffIdeleClassNorm (L := L) (hK.finite_extension (E := F))
          (QuotientGroup.mk a))) : (ffGlobalFormation hK).toRep.V) = ∑ q, f q) :
    ((ffGlobalFormation hK).levelNorm h
        (ffIdeleClassLevelEquiv hK hL (.ofMul (QuotientGroup.mk a))) :
        (ffGlobalFormation hK).toRep.V) =
      (ffIdeleClassLevelEquiv hK hF
        (.ofMul (ffIdeleClassNorm (L := L) (hK.finite_extension (E := F))
          (QuotientGroup.mk a))) : (ffGlobalFormation hK).toRep.V) :=
  (ffLevelNorm_apply_coe hK h _).trans ((Finset.sum_congr rfl fun q _ ↦ h1 q).trans h2.symm)

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex in
omit [Field Fq] [Finite Fq] [Algebra Fq K] in
private theorem exists_norm_prod_on_normalClosure
    {F L : IntermediateField K (SeparableClosure K)}
    [Algebra F L] [IsScalarTower F L (SeparableClosure K)]
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)}
    (hF : fixedField W.toSubgroup = F) (hL : fixedField W'.toSubgroup = L)
    (M : Ω) [Algebra L M] [Algebra F M] [IsScalarTower K F M]
    [IsScalarTower L M (SeparableClosure K)] [IsScalarTower F M (SeparableClosure K)] :
    ∃ σ : (W.toSubgroup ⧸ W'.toSubgroup.subgroupOf W.toSubgroup) → (M ≃ₐ[F] M),
      (∀ y : L, algebraMap F M (Algebra.norm F y) = ∏ q, σ q (algebraMap L M y)) ∧
      (∀ q, (σ q).restrictScalars K = (q.out : AbsoluteGaloisGroup K).restrictNormal M) := by
  let σ : (W.toSubgroup ⧸ W'.toSubgroup.subgroupOf W.toSubgroup) → (M ≃ₐ[F] M) := fun q ↦
    AlgEquiv.ofCommutes ((q.out : AbsoluteGaloisGroup K).restrictNormal M).toRingEquiv
      fun y ↦ Subtype.ext <| by
        change algebraMap M (SeparableClosure K)
            (((q.out : AbsoluteGaloisGroup K).restrictNormal M) (algebraMap F M y)) =
          algebraMap M (SeparableClosure K) (algebraMap F M y)
        rw [AlgEquiv.restrictNormal_commutes, ← IsScalarTower.algebraMap_apply F M]
        have hy : (y : SeparableClosure K) ∈ fixedField W.toSubgroup := hF.symm ▸ y.property
        exact hy q.out
  refine ⟨σ, fun y ↦ ?_, fun _ ↦ AlgEquiv.ext fun _ ↦ rfl⟩
  refine Subtype.ext ((IsScalarTower.algebraMap_apply F M (SeparableClosure K) _).symm.trans
    ((coe_norm_eq_prod_quotient_out hF hL y).trans ?_))
  rw [IntermediateField.coe_prod]
  exact Finset.prod_congr rfl fun q _ ↦
    (congrArg (q.out : AbsoluteGaloisGroup K)
      (IsScalarTower.algebraMap_apply L M (SeparableClosure K) y)).trans
      (AlgEquiv.restrictNormal_commutes (q.out : AbsoluteGaloisGroup K) M (algebraMap L M y)).symm

omit [Finite Fq] in
private theorem with_normalClosure_instances
    {F L : IntermediateField K (SeparableClosure K)}
    [Algebra F L] [IsScalarTower F L (SeparableClosure K)]
    (M : Ω) (hLM : L ≤ M) (hFM : F ≤ M) {P : Prop}
    (hP : ∀ (M : Ω) [Algebra L M] [Algebra F M]
      [IsScalarTower Fq L M] [IsScalarTower Fq F M]
      [IsScalarTower L M (SeparableClosure K)] [IsScalarTower F M (SeparableClosure K)]
      [IsScalarTower K F M] [IsScalarTower F L M]
      [FiniteDimensional L M] [FiniteDimensional F M], P) : P := by
  let iLM : Algebra L M := ffInclAlg hLM
  let iFM : Algebra F M := ffInclAlg hFM
  have tFqLM : @IsScalarTower Fq L M _ iLM.toSMul _ :=
    ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have tFqFM : @IsScalarTower Fq F M _ iFM.toSMul _ :=
    ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have tLMS : @IsScalarTower L M (SeparableClosure K) iLM.toSMul _ _ :=
    ⟨fun _ _ _ ↦ mul_assoc _ _ _⟩
  have tFMS : @IsScalarTower F M (SeparableClosure K) iFM.toSMul _ _ :=
    ⟨fun _ _ _ ↦ mul_assoc _ _ _⟩
  have tKFM : @IsScalarTower K F M _ iFM.toSMul _ :=
    ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have tFLM : @IsScalarTower F L M _ iLM.toSMul iFM.toSMul :=
    @IsScalarTower.of_algebraMap_eq F L M _ _ _ _ iLM iFM fun x ↦
      Subtype.ext (IsScalarTower.algebraMap_apply F L (SeparableClosure K) x)
  have hFinLM : @Module.Finite L M _ _ iLM.toModule := ffInclAlg_finiteDimensional M hLM
  have hFinFM : @Module.Finite F M _ _ iFM.toModule := ffInclAlg_finiteDimensional M hFM
  exact @hP M iLM iFM tFqLM tFqFM tLMS tFMS tKFM tFLM hFinLM hFinFM

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex in
private theorem coe_levelNorm_ffIdeleClassLevelEquiv_with_M
    (hK : IsFunctionField Fq K) {F L : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K F] [FiniteDimensional K L] [Algebra F L]
    [IsScalarTower Fq F L] [FiniteDimensional F L]
    {W W' : OpenSubgroup (AbsoluteGaloisGroup K)} (h : W' ≤ W)
    (hF : fixedField W.toSubgroup = F) (hL : fixedField W'.toSubgroup = L)
    (M : Ω) [Algebra L M] [Algebra F M] [IsScalarTower Fq L M] [IsScalarTower Fq F M]
    [IsScalarTower L M (SeparableClosure K)] [IsScalarTower F M (SeparableClosure K)]
    [IsScalarTower F L M] [FiniteDimensional L M] [FiniteDimensional F M]
    (σ : (W.toSubgroup ⧸ W'.toSubgroup.subgroupOf W.toSubgroup) → (M ≃ₐ[F] M))
    (hσ : ∀ y : L, algebraMap F M (Algebra.norm F y) = ∏ q, σ q (algebraMap L M y))
    (hσ_Fq : ∀ q, (σ q).restrictScalars Fq =
      ((q.out : AbsoluteGaloisGroup K).restrictNormal M).restrictScalars Fq)
    (a : FunctionFieldIdeleGroup Fq L) :
    ((ffGlobalFormation hK).levelNorm h
        (ffIdeleClassLevelEquiv hK hL (.ofMul (QuotientGroup.mk a))) :
        (ffGlobalFormation hK).toRep.V) =
      (ffIdeleClassLevelEquiv hK hF
        (.ofMul (ffIdeleClassNorm (L := L) (hK.finite_extension (E := F))
          (QuotientGroup.mk a))) : (ffGlobalFormation hK).toRep.V) :=
  coe_levelNorm_ffIdeleClassLevelEquiv_of_eq hK h hF hL a
    (fun q ↦ ffIdeleClassCoeffEquiv hK (ffIdeleClassMk hK (ffIdeleCoeffOf Fq K M
      (.ofMul (ffIdeleEquiv Fq ((σ q).restrictScalars Fq) (ffIdeleExtension Fq L M a))))))
    (fun q ↦ smul_ffIdeleClassLevelEquiv_mk_eq hK hL M q.out ((σ q).restrictScalars Fq)
      (hσ_Fq q) a)
    (coe_ffIdeleClassLevelEquiv_ffIdeleClassNorm_mk hK hF M σ hσ a)

section FixedFieldNorm

variable (hK : IsFunctionField Fq K) {F L : IntermediateField K (SeparableClosure K)}
  [FiniteDimensional K F] [FiniteDimensional K L] [Algebra F L]
  [IsScalarTower F L (SeparableClosure K)] [IsScalarTower Fq F L] [FiniteDimensional F L]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex in
/-- Between levels of arbitrary open subgroups `W' ≤ W` with fixed fields `F ⊆ L`,
`Formation.levelNorm` is the idele-class norm `N_{L/F} : C_L → C_F`. -/
theorem levelNorm_ffIdeleClassLevelEquiv {W W' : OpenSubgroup (AbsoluteGaloisGroup K)}
    (h : W' ≤ W) (hF : fixedField W.toSubgroup = F) (hL : fixedField W'.toSubgroup = L)
    (c : FunctionFieldIdeleClassGroup (hK.finite_extension (E := L))) :
    (ffGlobalFormation hK).levelNorm h (ffIdeleClassLevelEquiv hK hL (.ofMul c)) =
      ffIdeleClassLevelEquiv hK hF
        (.ofMul (ffIdeleClassNorm (L := L) (hK.finite_extension (E := F)) c)) := by
  refine Subtype.ext ?_
  induction c using QuotientGroup.induction_on with | H a => ?_
  have hLM : L ≤ FiniteGaloisIntermediateField.normalClosure K L :=
    FiniteGaloisIntermediateField.le_normalClosure K L
  have hFM : F ≤ FiniteGaloisIntermediateField.normalClosure K L :=
    (IntermediateField.le_of_isScalarTower (E := F) (E' := L)).trans hLM
  refine with_normalClosure_instances (Fq := Fq) (K := K) (F := F) (L := L)
    (FiniteGaloisIntermediateField.normalClosure K L) hLM hFM
    fun M _ _ _ _ _ _ _ _ _ _ ↦ ?_
  obtain ⟨σ, hσ, hσ_K⟩ := exists_norm_prod_on_normalClosure hF hL M
  have hσ_Fq (q : W.toSubgroup ⧸ W'.toSubgroup.subgroupOf W.toSubgroup) :
      (σ q).restrictScalars Fq =
        ((q.out : AbsoluteGaloisGroup K).restrictNormal M).restrictScalars Fq :=
    AlgEquiv.ext fun x ↦ DFunLike.congr_fun (hσ_K q) x
  exact coe_levelNorm_ffIdeleClassLevelEquiv_with_M hK h hF hL M σ hσ hσ_Fq a

variable (Lay : NormalLayer (AbsoluteGaloisGroup K))

theorem norm_ffIdeleClassLevelEquiv_layer (hF : fixedField Lay.ground.toSubgroup = F)
    (hL : fixedField Lay.top.toSubgroup = L)
    (c : FunctionFieldIdeleClassGroup (hK.finite_extension (E := L))) :
    Lay.norm (ffGlobalFormation hK) (ffIdeleClassLevelEquiv hK hL (.ofMul c)) =
      ffIdeleClassLevelEquiv hK hF
        (.ofMul (ffIdeleClassNorm (L := L) (hK.finite_extension (E := F)) c)) := by
  rw [← LinearMap.toAddMonoidHom_coe, NormalLayer.toAddMonoidHom_norm]
  exact levelNorm_ffIdeleClassLevelEquiv hK Lay.top_le_ground hF hL c

theorem ffIdeleClassLevelEquiv_mem_normSubgroup_iff (hF : fixedField Lay.ground.toSubgroup = F)
    (hL : fixedField Lay.top.toSubgroup = L)
    (c : FunctionFieldIdeleClassGroup (hK.finite_extension (E := F))) :
    ffIdeleClassLevelEquiv hK hF (.ofMul c) ∈ Lay.normSubgroup (ffGlobalFormation hK) ↔
      c ∈ (ffIdeleClassNorm (L := L) (hK.finite_extension (E := F))).toMonoidHom.range := by
  rw [NormalLayer.mem_normSubgroup, (ffIdeleClassLevelEquiv hK hL).surjective.exists,
    Additive.ofMul.surjective.exists, MonoidHom.mem_range]
  refine exists_congr fun x ↦ ?_
  rw [norm_ffIdeleClassLevelEquiv_layer hK Lay hF hL, EmbeddingLike.apply_eq_iff_eq,
    EmbeddingLike.apply_eq_iff_eq, ContinuousMonoidHom.coe_toMonoidHom]
  exact Iff.rfl

/-- Norm quotient of an arbitrary layer with fixed fields `F ⊆ L` is `C_F / N_{L/F}(C_L)`. -/
def ffIdeleClassNormQuotientEquiv (hF : fixedField Lay.ground.toSubgroup = F)
    (hL : fixedField Lay.top.toSubgroup = L) :
    Additive (FunctionFieldIdeleClassGroup (hK.finite_extension (E := F)) ⧸
        (ffIdeleClassNorm (L := L) (hK.finite_extension (E := F))).toMonoidHom.range) ≃+
      Lay.NormQuotient (ffGlobalFormation hK) :=
  Lay.normQuotientEquivOfGroundEquiv
    (A := FunctionFieldIdeleClassGroup (hK.finite_extension (E := F)))
    (N := (ffIdeleClassNorm (L := L) (hK.finite_extension (E := F))).toMonoidHom.range)
    (ffGlobalFormation hK) (ffIdeleClassLevelEquiv (E := F) hK hF)
    (ffIdeleClassLevelEquiv_mem_normSubgroup_iff hK Lay hF hL)

theorem ffIdeleClassNormQuotientEquiv_mk (hF : fixedField Lay.ground.toSubgroup = F)
    (hL : fixedField Lay.top.toSubgroup = L)
    (c : FunctionFieldIdeleClassGroup (hK.finite_extension (E := F))) :
    ffIdeleClassNormQuotientEquiv hK Lay hF hL
        (.ofMul (c : FunctionFieldIdeleClassGroup (hK.finite_extension (E := F)) ⧸
          (ffIdeleClassNorm (L := L) (hK.finite_extension (E := F))).toMonoidHom.range)) =
      Lay.normQuotientMk (ffGlobalFormation hK) (ffIdeleClassLevelEquiv hK hF (.ofMul c)) :=
  NormalLayer.normQuotientEquivOfGroundEquiv_mk
    (A := FunctionFieldIdeleClassGroup (hK.finite_extension (E := F)))
    (N := (ffIdeleClassNorm (L := L) (hK.finite_extension (E := F))).toMonoidHom.range)
    _ _ _ _ c

end FixedFieldNorm

end Norm

end TauCeti.FunctionField
