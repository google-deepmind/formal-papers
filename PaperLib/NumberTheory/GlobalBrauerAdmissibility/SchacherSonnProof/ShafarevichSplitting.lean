module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.IdeleClassHom
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification

import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.RestrictedLayerArtin
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.GaloisModule
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Norm
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Shafarevich Tower Splitting and Class-Field Realization over `ℚ`

This module combines global class-field existence, Galois-invariance descent, and Shafarevich's
theorem on abelianized Galois towers (`ClassFormation.map_upperArtinRepHom_fundamentalClass`) to
realize any surjective `Φ : EquivariantIdeleClassHom K M` with
`fundamentalClassPushforward Φ = 0` by a finite Galois extension `L/ℚ` (`K ≤ L`) with norm
group `ker Φ`, explicit local norm and ramification control at finite and infinite places, and a
semidirect-product Galois isomorphism `M ⋊ Gal(K/ℚ) ≃* Gal(L/ℚ)` identifying `M` with
`Gal(L/K)` via the global Artin map `ideleClassArtinMap K L`.

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.exists_split_extension_of_fundamentalClassPushforward_eq_zero`
-/

public section
noncomputable section

open CategoryTheory IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  NumberField
open scoped NumberField AdeleGaloisAction AdicCompletionExtension Pointwise

namespace TauCeti.Algebra.SchacherSonnProof

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

section ShafarevichSplitting

/-- Semidirect-product isomorphism `N ⋊ G ≃* E` constructed from a splitting `s : S.Splitting`
of a group extension `1 → N → E → G → 1` inducing the given `MulDistribMulAction G N`. -/
private def semidirectProductMulEquivOfSplitting
    {N E G : Type*} [Group N] [Group E] [Group G] [MulDistribMulAction G N]
    (S : GroupExtension N E G)
    (hind : ∀ (q : E) (n : N), S.inl (S.rightHom q • n) = q * S.inl n * q⁻¹)
    (s : S.Splitting) :
    N ⋊[MulDistribMulAction.toMulAut G N] G ≃* E where
  toFun p := S.inl p.left * s p.right
  invFun q := ⟨Function.invFun S.inl (q * (s (S.rightHom q))⁻¹), S.rightHom q⟩
  left_inv p := by
    obtain ⟨n, g⟩ := p
    ext
    · dsimp only
      rw [map_mul, S.rightHom_inl, s.rightHom_splitting, one_mul, mul_inv_cancel_right]
      exact Function.leftInverse_invFun S.inl_injective n
    · dsimp only
      rw [map_mul, S.rightHom_inl, s.rightHom_splitting, one_mul]
  right_inv q := by
    dsimp only
    have hmem : q * (s (S.rightHom q))⁻¹ ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
        s.rightHom_splitting, mul_inv_cancel]
    have hinv : S.inl (Function.invFun S.inl (q * (s (S.rightHom q))⁻¹)) =
        q * (s (S.rightHom q))⁻¹ := Function.invFun_eq hmem
    rw [hinv, inv_mul_cancel_right]
  map_mul' p₁ p₂ := by
    obtain ⟨n₁, g₁⟩ := p₁
    obtain ⟨n₂, g₂⟩ := p₂
    dsimp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      MulDistribMulAction.toMulAut_apply]
    have hact : S.inl (g₁ • n₂) = s g₁ * S.inl n₂ * (s g₁)⁻¹ := by
      have h := hind (s g₁) n₂
      rwa [s.rightHom_splitting] at h
    change S.inl (n₁ * (g₁ • n₂)) * s (g₁ * g₂) =
      (S.inl n₁ * s g₁) * (S.inl n₂ * s g₂)
    rw [map_mul, hact, map_mul]
    group

private theorem semidirectProductMulEquivOfSplitting_rightHom
    {N E G : Type*} [Group N] [Group E] [Group G] [MulDistribMulAction G N]
    (S : GroupExtension N E G)
    (hind : ∀ (q : E) (n : N), S.inl (S.rightHom q • n) = q * S.inl n * q⁻¹)
    (s : S.Splitting) (n : N) (g : G) :
    S.rightHom (semidirectProductMulEquivOfSplitting S hind s ⟨n, g⟩) = g := by
  change S.rightHom (S.inl n * s g) = g
  rw [map_mul, S.rightHom_inl, one_mul, s.rightHom_splitting]

private theorem semidirectProductMulEquivOfSplitting_inl
    {N E G : Type*} [Group N] [Group E] [Group G] [MulDistribMulAction G N]
    (S : GroupExtension N E G)
    (hind : ∀ (q : E) (n : N), S.inl (S.rightHom q • n) = q * S.inl n * q⁻¹)
    (s : S.Splitting) (n : N) :
    semidirectProductMulEquivOfSplitting S hind s ⟨n, 1⟩ = S.inl n := by
  change S.inl n * s 1 = S.inl n
  rw [map_one, mul_one]

/-- Realize the kernel of an equivariant idele-class homomorphism
`Φ : EquivariantIdeleClassHom K M` with finite target `M` by a finite Galois subextension `L / ℚ`
(`K ≤ L`) abelian over `K`. -/
private theorem exists_galois_rat_classField_of_equivariantIdeleClassHom
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {M : Type} [CommGroup M] [Finite M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ : EquivariantIdeleClassHom K M) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ)) (hKL : K ≤ L),
      let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      ∃ (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L) (_ : IsAbelianGalois K L),
        (ideleClassNormMap K L :
          IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range =
            Φ.toMonoidHom.ker := by
  have _ : Finite (IdeleClassGroup (𝓞 K) K ⧸ Φ.toMonoidHom.ker) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange Φ.toMonoidHom).symm.toEquiv
  have _ : Φ.toMonoidHom.ker.FiniteIndex := inferInstance
  obtain ⟨L₀, hfin₀, _, hab₀, hnorm₀⟩ :=
    exists_intermediateField_normSubgroup_eq_of_open K (SeparableClosure ℚ)
      Φ.toMonoidHom.ker Φ.isOpen_ker
  let L : IntermediateField ℚ (SeparableClosure ℚ) := L₀.restrictScalars ℚ
  have hKL : K ≤ L := fun x hx ↦ L₀.algebraMap_mem ⟨x, hx⟩
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K L (SeparableClosure ℚ) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eL : L₀ ≃ₐ[K] L :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun x ↦ ⟨x.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have _ : FiniteDimensional K L := LinearEquiv.finiteDimensional eL.toLinearEquiv
  have _ : FiniteDimensional ℚ L := Module.Finite.trans K L
  have _ : IsAbelianGalois K L := IsAbelianGalois.of_algHom eL.symm.toAlgHom
  have hnorm : (ideleClassNormMap K L :
      IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range = Φ.toMonoidHom.ker :=
    (range_ideleClassNormMap_eq_of_algEquiv eL).trans hnorm₀
  have hinv (σ : Gal(K/ℚ)) (c : IdeleClassGroup (𝓞 K) K) :
      σ • c ∈ (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range ↔
      c ∈ (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range := by
    rw [hnorm, MonoidHom.mem_ker, MonoidHom.mem_ker, Φ.map_smul]
    exact ⟨fun h ↦ by simpa using congrArg (σ⁻¹ • ·) h,
      fun h ↦ by rw [h, smul_one]⟩
  have _ : Normal ℚ L := normal_of_galois_invariant_ideleClassNorm_range hKL hinv
  have _ : Algebra.IsSeparable ℚ L :=
    Algebra.isSeparable_tower_bot_of_isSeparable ℚ L (SeparableClosure ℚ)
  have _ : IsGalois ℚ L := ⟨⟩
  exact ⟨L, hKL, inferInstance, inferInstance, inferInstance, hnorm⟩

private theorem not_isRamified_of_ofCompletion_neg_one_mem_norm
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [_root_.Algebra K L]
    [IsAbelianGalois K L]
    (v : InfinitePlace K) (w' : InfinitePlace L) [w'.LiesOver v]
    (hmem : (IdeleGroup.ofCompletion (𝓞 K) K v (-1) : IdeleClassGroup (𝓞 K) K) ∈
      (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range) :
    w'.IsUnramified K := by
  by_contra hw
  have hwR : w'.IsRamified K := hw
  have hvR : v.IsReal := hwR.liesOver_isReal_under w' v
  have hArt := (globalArtinMap_eq_zero_iff K L IsSepClosed.lift
    (IdeleGroup.ofCompletion (𝓞 K) K v (-1) : IdeleClassGroup (𝓞 K) K)).2 hmem
  rw [globalArtinMap_infiniteLocal, ofMul_eq_zero,
    infiniteLocalArtinAt_eq_one_iff_mem_normGroup v w',
    InfinitePlace.Completion.mem_normGroup_iff_of_isRamified hwR hvR] at hArt
  norm_num at hArt

private theorem unramified_finite_and_infinite_of_ideleClassNorm_eq_ker
    {K L : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ L] [_root_.Algebra K L] [IsAbelianGalois K L]
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ : EquivariantIdeleClassHom K M)
    (hnorm : (ideleClassNormMap K L :
      IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range = Φ.toMonoidHom.ker) :
    (∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L))
        [w'.asIdeal.LiesOver w.asIdeal] (u : (w.adicCompletion K)ˣ),
        u ∈ TauCeti.normGroup (w.adicCompletion K) (w'.adicCompletion L) ↔
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1) ∧
    (∀ (w : HeightOneSpectrum (𝓞 K)),
      (∀ u : (w.adicCompletionIntegers K)ˣ,
        Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
          (Units.map (w.adicCompletionIntegers K).subtype.toMonoidHom u)) = 1) →
      ∀ (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver w.asIdeal],
        _root_.Algebra.IsUnramifiedAt (𝓞 K) w'.asIdeal) ∧
    ((∀ x : (InfiniteAdeleRing K)ˣ,
        Φ.toMonoidHom (IdeleGroup.ofInfiniteIdele (𝓞 K) K x) = 1) →
      IsUnramifiedAtInfinitePlaces K L) := by
  have hlocal_norm (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L))
      [w'.asIdeal.LiesOver w.asIdeal] (u : (w.adicCompletion K)ˣ) :
      u ∈ TauCeti.normGroup (w.adicCompletion K) (w'.adicCompletion L) ↔
        Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1 :=
    (ofAdicCompletion_mem_range_ideleClassNormMap_iff w w' u).symm.trans
      (by rw [hnorm, MonoidHom.mem_ker])
  refine ⟨hlocal_norm, fun w hw w' _ ↦ ?_, fun hinf ↦ ⟨fun w' ↦ ?_⟩⟩
  · have hc0 : conductorExponent (w.adicCompletion K) (w'.adicCompletion L) = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [conductorExponent_le_iff]
      intro u hu
      rw [HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff] at hu
      let u_int : (w.adicCompletionIntegers K)ˣ :=
        { val := ⟨u.val, (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K w).mpr hu.le⟩
          inv := ⟨u.inv, (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K w).mpr (by
            change Valued.v (↑u⁻¹ : w.adicCompletion K) ≤ 1
            rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one])⟩
          val_inv := Subtype.ext u.val_inv
          inv_val := Subtype.ext u.inv_val }
      have hu_eq : u = Units.map (w.adicCompletionIntegers K).subtype.toMonoidHom u_int :=
        Units.ext rfl
      rw [hlocal_norm w w' u, hu_eq]
      exact hw u_int
    rw [conductorExponent_eq_zero_iff,
      isUnramified_iff_ramificationIndex_eq_one,
      HeightOneSpectrum.ramificationIndex_adicCompletion] at hc0
    exact Ideal.ramificationIdx_eq_one_iff.mp hc0
  · let _ : FaithfulSMul K L :=
      ⟨fun h ↦ (algebraMap K L).injective <| by
        have h1 := h (1 : L)
        rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at h1
        exact h1⟩
    let v : InfinitePlace K := w'.comap (algebraMap K L)
    let _ : w'.LiesOver v := ⟨rfl⟩
    let z : IdeleGroup (𝓞 K) K := IdeleGroup.ofCompletion (𝓞 K) K v (-1)
    let x_inf : (InfiniteAdeleRing K)ˣ := (MulEquiv.prodUnits z).1
    have hz_inf : z = IdeleGroup.ofInfiniteIdele (𝓞 K) K x_inf := by
      apply Units.ext
      rw [IdeleGroup.coe_ofInfiniteIdele]
      refine Prod.ext rfl ?_
      rw [← IdeleGroup.coe_toFiniteIdele (𝓞 K) K z,
        IdeleGroup.toFiniteIdele_ofCompletion, Units.val_one]
    have hz_mem : (z : IdeleClassGroup (𝓞 K) K) ∈
        (ideleClassNormMap K L :
          IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range := by
      rw [hnorm, MonoidHom.mem_ker, hz_inf]
      exact hinf x_inf
    exact not_isRamified_of_ofCompletion_neg_one_mem_norm v w' hz_mem

private theorem cohomology_map_three_eq_zero_of_comp_eq_zero
    {G₁ G₂ : Type} [Group G₁] [Group G₂]
    {A : Rep ℤ G₁} {B C : Rep ℤ G₂} {D : Rep ℤ G₁}
    (eG : G₂ ≃* G₁)
    (f₁ : Rep.res eG.toMonoidHom A ⟶ B)
    (f₂ : B ⟶ C)
    (f₃ : Rep.res eG.symm.toMonoidHom C ⟶ D)
    (φ : A ⟶ D)
    (hφ : ∀ a : A.V, f₃.hom (f₂.hom (f₁.hom a)) = φ.hom a)
    (x : groupCohomology A 2)
    (hx : (groupCohomology.functor ℤ G₁ 2).map φ x = 0) :
    groupCohomology.map eG.symm.toMonoidHom f₃ 2
      (groupCohomology.map (MonoidHom.id G₂) f₂ 2
        (groupCohomology.map eG.toMonoidHom f₁ 2 x)) = 0 := by
  let f₂' : Rep.res (MonoidHom.id G₂) B ⟶ C :=
    Rep.ofHom ⟨f₂.hom.toLinearMap, fun g ↦ f₂.hom.isIntertwining' g⟩
  have hf₂_eq : groupCohomology.map (MonoidHom.id G₂) f₂ 2 =
      groupCohomology.map (MonoidHom.id G₂) f₂' 2 :=
    groupCohomology.map_congr rfl rfl 2
  rw [hf₂_eq, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    ← Category.assoc, ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  have hmap_eq : groupCohomology.map
      ((eG.toMonoidHom.comp (MonoidHom.id G₂)).comp eG.symm.toMonoidHom)
      ((Rep.resFunctor eG.symm.toMonoidHom).map
        ((Rep.resFunctor (MonoidHom.id G₂)).map f₁ ≫ f₂') ≫ f₃) 2 =
      (groupCohomology.functor ℤ G₁ 2).map φ := by
    refine groupCohomology.map_congr (MonoidHom.ext fun g ↦ eG.apply_symm_apply g) ?_ 2
    ext a
    exact hφ a
  rw [hmap_eq]
  exact hx

private def ideleClassLevelLinearEquiv
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    (hK_fix : fixedField (fixingLayerOfIntermediateFieldRat K).top.toSubgroup = K) :
    (ideleClassRep ℚ K).V ≃ₗ[ℤ]
      ((fixingLayerOfIntermediateFieldRat K).rep (globalFormation ℚ)).V :=
  ((Rep.toAdditive (M := K ≃ₐ[ℚ] K) (G := IdeleClassGroup (𝓞 K) K)).trans
    (ideleClassLevelEquiv hK_fix)).toIntLinearEquiv

private def ideleClassLevelRepHom
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    (hK_fix : fixedField (fixingLayerOfIntermediateFieldRat K).top.toSubgroup = K)
    (eGalK : (fixingLayerOfIntermediateFieldRat K).Gal ≃* (K ≃ₐ[ℚ] K))
    (heGalK : ∀ (u : (fixingLayerOfIntermediateFieldRat K).ground) (x : K),
      ((eGalK u x : K) : SeparableClosure ℚ) = (u : AbsoluteGaloisGroup ℚ) x) :
    Rep.res eGalK.toMonoidHom (ideleClassRep ℚ K) ⟶
      (fixingLayerOfIntermediateFieldRat K).rep (globalFormation ℚ) :=
  Rep.ofHom
    { toLinearMap := (ideleClassLevelLinearEquiv hK_fix).toLinearMap
      isIntertwining' := fun γ ↦ LinearMap.ext fun a ↦ by
        have h := (fixingLayerOfIntermediateFieldRat K).ideleClassLevelEquiv_ρ
          hK_fix heGalK (eGalK γ) a
        rw [MulEquiv.symm_apply_apply] at h
        exact h }

private theorem mapIso_hom_eq_map {G H : Type} [Group G] [Group H]
    {A : Rep ℤ H} {B : Rep ℤ G}
    (e : G ≃* H) (e' : B.V ≃ₗ[ℤ] A.V)
    (he : ∀ g, e'.toLinearMap ∘ₗ B.ρ g = A.ρ (e g) ∘ₗ e'.toLinearMap)
    (f : H →* G) (φ : Rep.res f B ⟶ A)
    (hf : e.symm.toMonoidHom = f) (hφ : e'.toLinearMap = φ.hom.toLinearMap) (n : ℕ) :
    (groupCohomology.mapIso e e' he n).hom = groupCohomology.map f φ n :=
  (groupCohomology.mapIso_hom e e' he n).trans (groupCohomology.map_congr hf hφ n)

private theorem ideleClassCohomologyEquiv_symm_eq_map_ideleClassLevelRepHom
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    (hK_fix : fixedField (fixingLayerOfIntermediateFieldRat K).top.toSubgroup = K)
    (eGalK : (fixingLayerOfIntermediateFieldRat K).Gal ≃* (K ≃ₐ[ℚ] K))
    (heGalK : ∀ (u : (fixingLayerOfIntermediateFieldRat K).ground) (x : K),
      ((eGalK u x : K) : SeparableClosure ℚ) = (u : AbsoluteGaloisGroup ℚ) x)
    (x : groupCohomology (ideleClassRep ℚ K) 2) :
    ((fixingLayerOfIntermediateFieldRat K).ideleClassCohomologyEquiv hK_fix heGalK 2).symm x =
      groupCohomology.map eGalK.toMonoidHom
        (ideleClassLevelRepHom hK_fix eGalK heGalK) 2 x := by
  let e' : (ideleClassRep ℚ K).V ≃ₗ[ℤ]
      ((fixingLayerOfIntermediateFieldRat K).rep (globalFormation ℚ)).V :=
    (ideleClassLevelEquiv hK_fix).toIntLinearEquiv
  let he : ∀ τ : K ≃ₐ[ℚ] K,
      e'.toLinearMap ∘ₗ (ideleClassRep ℚ K).ρ τ =
        ((fixingLayerOfIntermediateFieldRat K).rep (globalFormation ℚ)).ρ (eGalK.symm τ) ∘ₗ
          e'.toLinearMap := fun τ ↦ LinearMap.ext fun c ↦
    (fixingLayerOfIntermediateFieldRat K).ideleClassLevelEquiv_ρ hK_fix heGalK τ c
  exact ((fixingLayerOfIntermediateFieldRat K).ideleClassCohomologyEquiv_symm_apply
    hK_fix heGalK 2 x).trans
    (congrArg (fun m ↦ m.hom x)
      (mapIso_hom_eq_map eGalK.symm e' he eGalK.toMonoidHom
        (ideleClassLevelRepHom hK_fix eGalK heGalK) rfl rfl 2))

private def mulEquivLinearEquiv
    {G₁ G₂ M₁ M₂ : Type} [Group G₁] [Group G₂] [CommGroup M₁] [CommGroup M₂]
    [MulDistribMulAction G₁ M₁] [MulDistribMulAction G₂ M₂]
    (eM : M₁ ≃* M₂) :
    (Rep.ofMulDistribMulAction G₁ M₁).V ≃ₗ[ℤ] (Rep.ofMulDistribMulAction G₂ M₂).V :=
  ((Rep.toAdditive (M := G₁) (G := M₁)).trans
    (eM.toAdditive.trans (Rep.toAdditive (M := G₂) (G := M₂)).symm)).toIntLinearEquiv

private theorem mulEquivLinearEquiv_intertwining
    {G₁ G₂ M₁ M₂ : Type} [Group G₁] [Group G₂] [CommGroup M₁] [CommGroup M₂]
    [MulDistribMulAction G₁ M₁] [MulDistribMulAction G₂ M₂]
    (eG : G₂ ≃* G₁) (eM : M₁ ≃* M₂)
    (hsmul : ∀ (σ : G₁) (m : M₁), eM (σ • m) = eG.symm σ • eM m) (σ : G₁) :
    (mulEquivLinearEquiv (G₁ := G₁) (G₂ := G₂) eM).toLinearMap ∘ₗ
        (Rep.ofMulDistribMulAction G₁ M₁).ρ σ =
      (Rep.ofMulDistribMulAction G₂ M₂).ρ (eG.symm σ) ∘ₗ
        (mulEquivLinearEquiv (G₁ := G₁) (G₂ := G₂) eM).toLinearMap :=
  LinearMap.ext fun a ↦ congrArg
    (fun z ↦ (Rep.toAdditive (M := G₂) (G := M₂)).symm (Additive.ofMul z))
    (hsmul σ (Additive.toMul (Rep.toAdditive (M := G₁) (G := M₁) a)))

private def mulEquivSymmRepHom
    {G₁ G₂ M₁ M₂ : Type} [Group G₁] [Group G₂] [CommGroup M₁] [CommGroup M₂]
    [MulDistribMulAction G₁ M₁] [MulDistribMulAction G₂ M₂]
    (eG : G₂ ≃* G₁) (eM : M₁ ≃* M₂)
    (hsmul : ∀ (σ : G₁) (m : M₁), eM (σ • m) = eG.symm σ • eM m) :
    Rep.res eG.symm.toMonoidHom (Rep.ofMulDistribMulAction G₂ M₂) ⟶
      Rep.ofMulDistribMulAction G₁ M₁ :=
  Rep.ofHom
    { toLinearMap := (mulEquivLinearEquiv (G₁ := G₁) (G₂ := G₂) eM).symm.toLinearMap
      isIntertwining' := fun σ ↦ LinearMap.ext fun b ↦ by
        let E := mulEquivLinearEquiv (G₁ := G₁) (G₂ := G₂) eM
        apply E.injective
        change E (E.symm ((Rep.ofMulDistribMulAction G₂ M₂).ρ (eG.symm σ) b)) =
          E ((Rep.ofMulDistribMulAction G₁ M₁).ρ σ (E.symm b))
        rw [E.apply_symm_apply]
        have h := congrArg (· (E.symm b))
          (mulEquivLinearEquiv_intertwining eG eM hsmul σ)
        dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
        rw [E.apply_symm_apply] at h
        exact h.symm }

private theorem mulEquivSymmRepHom_comp_eq_toRepHom
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    (hK_fix : fixedField (fixingLayerOfIntermediateFieldRat K).top.toSubgroup = K)
    (eGalK : (fixingLayerOfIntermediateFieldRat K).Gal ≃* (K ≃ₐ[ℚ] K))
    (heGalK : ∀ (u : (fixingLayerOfIntermediateFieldRat K).ground) (x : K),
      ((eGalK u x : K) : SeparableClosure ℚ) = (u : AbsoluteGaloisGroup ℚ) x)
    {M M₂ : Type} [CommGroup M] [CommGroup M₂]
    [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    [MulDistribMulAction (fixingLayerOfIntermediateFieldRat K).Gal M₂]
    (Φ : EquivariantIdeleClassHom K M)
    (f₂ : (fixingLayerOfIntermediateFieldRat K).rep (globalFormation ℚ) ⟶
      Rep.ofMulDistribMulAction (fixingLayerOfIntermediateFieldRat K).Gal M₂)
    (eM : M ≃* M₂)
    (heM_smul : ∀ (σ : K ≃ₐ[ℚ] K) (m : M), eM (σ • m) = eGalK.symm σ • eM m)
    (heM_apply : ∀ c : IdeleClassGroup (𝓞 K) K,
      Additive.ofMul (eM (Φ.toMonoidHom c)) =
        Rep.toAdditive (f₂.hom (ideleClassLevelEquiv hK_fix (.ofMul c))))
    (a : (ideleClassRep ℚ K).V) :
    (mulEquivSymmRepHom eGalK eM heM_smul).hom
      (f₂.hom ((ideleClassLevelRepHom hK_fix eGalK heGalK).hom a)) =
      Φ.toRepHom.hom a := by
  let c : IdeleClassGroup (𝓞 K) K :=
    Additive.toMul (Rep.toAdditive (M := K ≃ₐ[ℚ] K) (G := IdeleClassGroup (𝓞 K) K) a)
  apply (mulEquivLinearEquiv (G₁ := K ≃ₐ[ℚ] K)
    (G₂ := (fixingLayerOfIntermediateFieldRat K).Gal) eM).injective
  have hlhs : (mulEquivLinearEquiv (G₁ := K ≃ₐ[ℚ] K)
      (G₂ := (fixingLayerOfIntermediateFieldRat K).Gal) eM)
        ((mulEquivSymmRepHom eGalK eM heM_smul).hom
          (f₂.hom ((ideleClassLevelRepHom hK_fix eGalK heGalK).hom a))) =
      f₂.hom (ideleClassLevelEquiv hK_fix (.ofMul c)) :=
    (mulEquivLinearEquiv (G₁ := K ≃ₐ[ℚ] K)
      (G₂ := (fixingLayerOfIntermediateFieldRat K).Gal) eM).apply_symm_apply _
  rw [hlhs]
  apply (Rep.toAdditive (M := (fixingLayerOfIntermediateFieldRat K).Gal) (G := M₂)).injective
  have hrhs : Rep.toAdditive ((mulEquivLinearEquiv (G₁ := K ≃ₐ[ℚ] K)
      (G₂ := (fixingLayerOfIntermediateFieldRat K).Gal) eM) (Φ.toRepHom.hom a)) =
      Additive.ofMul (eM (Φ.toMonoidHom c)) := by
    have ha : Φ.toRepHom.hom a = Additive.ofMul (Φ.toMonoidHom c) :=
      Φ.toRepHom_hom_apply a
    change eM.toAdditive (Rep.toAdditive (Φ.toRepHom.hom a)) = _
    rw [ha]
    rfl
  rw [hrhs]
  exact (heM_apply c).symm

private theorem abelianizedTowerClass_eq_zero_of_pushforward_eq_zero
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {new : NormalLayer (AbsoluteGaloisGroup ℚ)}
    (T : LayerRefinement (fixingLayerOfIntermediateFieldRat K) new)
    (hK_fix : fixedField (fixingLayerOfIntermediateFieldRat K).top.toSubgroup = K)
    (eGalK : (fixingLayerOfIntermediateFieldRat K).Gal ≃* (K ≃ₐ[ℚ] K))
    (heGalK : ∀ (u : (fixingLayerOfIntermediateFieldRat K).ground) (x : K),
      ((eGalK u x : K) : SeparableClosure ℚ) = (u : AbsoluteGaloisGroup ℚ) x)
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ : EquivariantIdeleClassHom K M)
    (hzero : fundamentalClassPushforward Φ = 0)
    (eM : M ≃* Group.Abelianization T.galHom.ker)
    (heM_apply : ∀ c : IdeleClassGroup (𝓞 K) K,
      let _ := T.kerAbelianizationAction
      Additive.ofMul (eM (Φ.toMonoidHom c)) =
        Rep.toAdditive
          ((T.upperArtinRepHom (globalClassFormation ℚ)).hom
            (ideleClassLevelEquiv hK_fix (.ofMul c))))
    (heM_smul : ∀ (σ : K ≃ₐ[ℚ] K) (m : M),
      let _ := T.kerAbelianizationAction
      eM (σ • m) = eGalK.symm σ • eM m) :
    T.abelianizedTowerClass = 0 := by
  let _ : MulDistribMulAction (fixingLayerOfIntermediateFieldRat K).Gal
    (Group.Abelianization T.galHom.ker) := T.kerAbelianizationAction
  rw [← ClassFormation.map_upperArtinRepHom_fundamentalClass (globalClassFormation ℚ) T]
  let isoM : groupCohomology (Rep.ofMulDistribMulAction (K ≃ₐ[ℚ] K) M) 2 ≅
      groupCohomology (Rep.ofMulDistribMulAction
        (fixingLayerOfIntermediateFieldRat K).Gal (Group.Abelianization T.galHom.ker)) 2 :=
    groupCohomology.mapIso eGalK.symm
      (mulEquivLinearEquiv (G₁ := K ≃ₐ[ℚ] K)
        (G₂ := (fixingLayerOfIntermediateFieldRat K).Gal) eM)
      (mulEquivLinearEquiv_intertwining eGalK eM heM_smul) 2
  apply (ModuleCat.mono_iff_injective isoM.inv).mp inferInstance
  have hf₃_eq : isoM.inv = groupCohomology.map eGalK.symm.toMonoidHom
      (mulEquivSymmRepHom eGalK eM heM_smul) 2 :=
    groupCohomology.map_congr rfl rfl 2
  rw [map_zero, ← ideleClassCohomologyEquiv_symm_ideleClassFundamentalClass K hK_fix heGalK,
    ideleClassCohomologyEquiv_symm_eq_map_ideleClassLevelRepHom hK_fix eGalK heGalK, hf₃_eq]
  exact cohomology_map_three_eq_zero_of_comp_eq_zero eGalK
    (ideleClassLevelRepHom hK_fix eGalK heGalK)
    (T.upperArtinRepHom (globalClassFormation ℚ))
    (mulEquivSymmRepHom eGalK eM heM_smul)
    Φ.toRepHom
    (mulEquivSymmRepHom_comp_eq_toRepHom hK_fix eGalK heGalK Φ
      (T.upperArtinRepHom (globalClassFormation ℚ)) eM heM_smul heM_apply)
    (ideleClassFundamentalClass K)
    (fundamentalClassPushforward_def Φ ▸ hzero)

private def semidirectProductEquivOfExtensionData
    {K L : Type} [Field K] [Field L] [_root_.Algebra ℚ K] [_root_.Algebra ℚ L]
    [_root_.Algebra K L] [IsScalarTower ℚ K L] [IsGalois ℚ K] [IsGalois ℚ L]
    {Q G_old G_new : Type} [Group Q] [Group G_old] [Group G_new]
    {N : Type} [CommGroup N] [MulDistribMulAction G_old N]
    (ext₀ : GroupExtension N Q G_old)
    (hind₀ : ∀ (q : Q) (n : N),
      ext₀.inl (ext₀.rightHom q • n) = q * ext₀.inl n * q⁻¹)
    (eQuotL : Q ≃* (L ≃ₐ[ℚ] L))
    (eGalK : G_old ≃* (K ≃ₐ[ℚ] K))
    (eGalL : G_new ≃* (L ≃ₐ[ℚ] L))
    (q_mk : G_new →* Q)
    (hq_surj : Function.Surjective q_mk)
    (heQuotL_mk : ∀ g : G_new, eQuotL (q_mk g) = eGalL g)
    (hres : ∀ g : G_new, (eGalL g).restrictNormal K = eGalK (ext₀.rightHom (q_mk g)))
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (eM : M ≃* N)
    (heM_smul : ∀ (σ : K ≃ₐ[ℚ] K) (m : M), eM (σ • m) = eGalK.symm σ • eM m)
    (s₀ : ext₀.Splitting) :
    { e : M ⋊[MulDistribMulAction.toMulAut (K ≃ₐ[ℚ] K) M] (K ≃ₐ[ℚ] K) ≃*
        (L ≃ₐ[ℚ] L) //
      (∀ (m : M) (σ : K ≃ₐ[ℚ] K), (e ⟨m, σ⟩).restrictNormal K = σ) ∧
      (∀ m : M, e ⟨m, 1⟩ = eQuotL (ext₀.inl (eM m))) } := by
  let inl_M : M →* (L ≃ₐ[ℚ] L) := eQuotL.toMonoidHom.comp (ext₀.inl.comp eM.toMonoidHom)
  have hinl_M_inj : Function.Injective inl_M :=
    eQuotL.injective.comp (ext₀.inl_injective.comp eM.injective)
  have hres_q (q : Q) : (eQuotL q).restrictNormal K = eGalK (ext₀.rightHom q) := by
    obtain ⟨g, rfl⟩ := hq_surj q
    rw [heQuotL_mk, hres]
  have hinl_M_range : inl_M.range =
      (AlgEquiv.restrictNormalHom K : (L ≃ₐ[ℚ] L) →* (K ≃ₐ[ℚ] K)).ker := by
    ext τ
    obtain ⟨q, rfl⟩ := eQuotL.surjective τ
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    change (∃ a, (eQuotL (ext₀.inl (eM a))) = eQuotL q) ↔ (eQuotL q).restrictNormal K = 1
    rw [hres_q, EmbeddingLike.map_eq_one_iff, ← MonoidHom.mem_ker,
      ← ext₀.range_inl_eq_ker_rightHom]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨eM m, eQuotL.injective hm⟩
    · rintro ⟨n, hn⟩
      exact ⟨eM.symm n, by rw [eM.apply_symm_apply, hn]⟩
  let S_M : GroupExtension M (L ≃ₐ[ℚ] L) (K ≃ₐ[ℚ] K) :=
    { inl := inl_M
      rightHom := AlgEquiv.restrictNormalHom K
      inl_injective := hinl_M_inj
      range_inl_eq_ker_rightHom := hinl_M_range
      rightHom_surjective := AlgEquiv.restrictNormalHom_surjective L }
  have hind_M (τ : L ≃ₐ[ℚ] L) (m : M) :
      S_M.inl (S_M.rightHom τ • m) = τ * S_M.inl m * τ⁻¹ := by
    obtain ⟨q, rfl⟩ := eQuotL.surjective τ
    change eQuotL (ext₀.inl (eM ((eQuotL q).restrictNormal K • m))) =
      eQuotL q * eQuotL (ext₀.inl (eM m)) * (eQuotL q)⁻¹
    rw [hres_q, heM_smul, MulEquiv.symm_apply_apply, hind₀, map_mul, map_mul, map_inv]
  let s_M : S_M.Splitting :=
    { toMonoidHom := eQuotL.toMonoidHom.comp (s₀.toMonoidHom.comp eGalK.symm.toMonoidHom)
      rightInverse_rightHom := fun σ ↦ by
        change (eQuotL (s₀ (eGalK.symm σ))).restrictNormal K = σ
        rw [hres_q, s₀.rightHom_splitting, eGalK.apply_symm_apply] }
  exact ⟨semidirectProductMulEquivOfSplitting S_M hind_M s_M,
    semidirectProductMulEquivOfSplitting_rightHom S_M hind_M s_M,
    semidirectProductMulEquivOfSplitting_inl S_M hind_M s_M⟩

private theorem quotientEquiv_of_surjective_eq_ker
    {C M N : Type*} [Group C] [Group M] [Group N]
    (f : C →* M) (hf : Function.Surjective f)
    (α : C →* N) (hα : Function.Surjective α)
    (hker : α.ker = f.ker) :
    ∃ e : M ≃* N, ∀ c : C, e (f c) = α c := by
  let e : M ≃* N :=
    (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective α hα))
  refine ⟨e, fun c ↦ ?_⟩
  have h1 : (QuotientGroup.quotientKerEquivOfSurjective f hf).symm (f c) =
      (c : C ⧸ f.ker) :=
    (QuotientGroup.quotientKerEquivOfSurjective f hf).injective
      ((MulEquiv.apply_symm_apply _ _).trans rfl)
  change QuotientGroup.quotientKerEquivOfSurjective α hα
      (QuotientGroup.quotientMulEquivOfEq hker.symm
        ((QuotientGroup.quotientKerEquivOfSurjective f hf).symm (f c))) = α c
  rw [h1, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

private def upperArtinAddHom
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] {F : Formation G} (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    F.level old.top →+ Additive (Group.Abelianization T.galHom.ker) :=
  let _ := T.kerAbelianizationAction
  (Rep.toAdditive (M := old.Gal) (G := Group.Abelianization T.galHom.ker)).toAddMonoidHom.comp
    (T.upperArtinRepHom cf).hom.toLinearMap.toAddMonoidHom

private theorem upperArtinAddHom_apply
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] {F : Formation G} (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) (x : F.level old.top) :
    let _ := T.kerAbelianizationAction
    upperArtinAddHom cf T x =
      Rep.toAdditive ((T.upperArtinRepHom cf).hom x) := (rfl)

private theorem toMul_upperArtinAddHom
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] {F : Formation G} (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) (x : F.level old.top) :
    (upperArtinAddHom cf T x).toMul =
      (new.subgroupGalEquiv T.galHom.ker).abelianizationCongr
        ((cf.artinMap (new.subgroupLayer T.galHom.ker) (T.upperGroundEquiv F x)).toMul) := by
  have h : upperArtinAddHom cf T x =
      (new.subgroupGalEquiv T.galHom.ker).abelianizationCongr.toAdditive
        (cf.artinMap (new.subgroupLayer T.galHom.ker) (T.upperGroundEquiv F x)) :=
    T.upperArtinRepHom_apply cf x
  rw [h, MulEquiv.toAdditive_apply_apply, toMul_ofMul]

private def monoidHomOfAdditiveHom {G H : Type*} [Monoid G] [Monoid H]
    (f : Additive G →+ Additive H) : G →* H where
  toFun g := Additive.toMul (f (Additive.ofMul g))
  map_one' := by rw [ofMul_one, map_zero, toMul_zero]
  map_mul' a b := by rw [ofMul_mul, map_add, toMul_add]

private theorem monoidHomOfAdditiveHom_apply {G H : Type*} [Monoid G] [Monoid H]
    (f : Additive G →+ Additive H) (g : G) :
    monoidHomOfAdditiveHom f g = Additive.toMul (f (Additive.ofMul g)) := (rfl)

private theorem ofMul_monoidHomOfAdditiveHom_apply {G H : Type*} [Monoid G] [Monoid H]
    (f : Additive G →+ Additive H) (g : G) :
    Additive.ofMul (monoidHomOfAdditiveHom f g) = f (Additive.ofMul g) :=
  ofMul_toMul _

private def upperArtinMulHom
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {old new : NormalLayer (AbsoluteGaloisGroup ℚ)} (T : LayerRefinement old new)
    (hK_fix : fixedField old.top.toSubgroup = K) :
    IdeleClassGroup (𝓞 K) K →* Group.Abelianization T.galHom.ker :=
  monoidHomOfAdditiveHom
    ((upperArtinAddHom (globalClassFormation ℚ) T).comp
      (ideleClassLevelEquiv hK_fix).toAddMonoidHom)

private theorem upperArtinMulHom_apply
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {old new : NormalLayer (AbsoluteGaloisGroup ℚ)} (T : LayerRefinement old new)
    (hK_fix : fixedField old.top.toSubgroup = K) (c : IdeleClassGroup (𝓞 K) K) :
    upperArtinMulHom T hK_fix c =
      (upperArtinAddHom (globalClassFormation ℚ) T
        (ideleClassLevelEquiv hK_fix (.ofMul c))).toMul :=
  monoidHomOfAdditiveHom_apply _ c

private theorem upperArtinMulHom_apply_ofMul
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {old new : NormalLayer (AbsoluteGaloisGroup ℚ)} (T : LayerRefinement old new)
    (hK_fix : fixedField old.top.toSubgroup = K) (c : IdeleClassGroup (𝓞 K) K) :
    let _ := T.kerAbelianizationAction
    Additive.ofMul (upperArtinMulHom T hK_fix c) =
      Rep.toAdditive
        ((T.upperArtinRepHom (globalClassFormation ℚ)).hom
          (ideleClassLevelEquiv hK_fix (.ofMul c))) :=
  (ofMul_monoidHomOfAdditiveHom_apply
    ((upperArtinAddHom (globalClassFormation ℚ) T).comp
      (ideleClassLevelEquiv hK_fix).toAddMonoidHom) c).trans
    (upperArtinAddHom_apply (globalClassFormation ℚ) T
      (ideleClassLevelEquiv hK_fix (.ofMul c)))

private theorem mulEquiv_abelianizationCongr_eq_of_eq {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) {x : Group.Abelianization A} {y : Group.Abelianization B}
    (h : e.abelianizationCongr x = y) :
    x = e.symm.abelianizationCongr y :=
  h ▸ (e.abelianizationCongr.symm_apply_apply x).symm

private theorem upperGroundEquiv_ideleClassLevelEquiv_eq
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {old new : NormalLayer (AbsoluteGaloisGroup ℚ)} (T : LayerRefinement old new)
    (hK_fix : fixedField old.top.toSubgroup = K)
    (hup_ground : fixedField (new.subgroupLayer T.galHom.ker).ground.toSubgroup = K)
    (c : IdeleClassGroup (𝓞 K) K) :
    T.upperGroundEquiv (globalFormation ℚ) (ideleClassLevelEquiv hK_fix (.ofMul c)) =
      ideleClassLevelEquiv hup_ground (.ofMul c) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  apply Subtype.ext
  change ((T.upperGroundEquiv (globalFormation ℚ)
      (ideleClassLevelEquiv hK_fix (.ofMul (a : IdeleClassGroup (𝓞 K) K))) :
        (globalFormation ℚ).level _) : (globalFormation ℚ).toRep.V) =
    ((ideleClassLevelEquiv hup_ground (.ofMul (a : IdeleClassGroup (𝓞 K) K)) :
        (globalFormation ℚ).level _) : (globalFormation ℚ).toRep.V)
  rw [T.upperGroundEquiv_apply_coe, ideleClassLevelEquiv_mk, ideleClassLevelEquiv_mk]

private theorem upperArtinMulHom_eq_ideleClassArtinMap
    {K L : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ L] [_root_.Algebra K L] [IsScalarTower K L (SeparableClosure ℚ)]
    [IsAbelianGalois K L]
    {old new : NormalLayer (AbsoluteGaloisGroup ℚ)} (T : LayerRefinement old new)
    (hK_fix : fixedField old.top.toSubgroup = K)
    (hup_ground : fixedField (new.subgroupLayer T.galHom.ker).ground.toSubgroup = K)
    (hup_top : fixedField (new.subgroupLayer T.galHom.ker).top.toSubgroup = L)
    (eUpLK : (new.subgroupLayer T.galHom.ker).Gal ≃* Gal(L/K))
    (heUpLK : eUpLK = (new.subgroupLayer T.galHom.ker).galEquivOfFixedField hup_ground hup_top)
    (c : IdeleClassGroup (𝓞 K) K) :
    upperArtinMulHom T hK_fix c =
      (new.subgroupGalEquiv T.galHom.ker).abelianizationCongr
        (eUpLK.symm.abelianizationCongr (Group.Abelianization.of (ideleClassArtinMap K L c))) := by
  have hcomp' : eUpLK.abelianizationCongr
      (((globalClassFormation ℚ).artinMap (new.subgroupLayer T.galHom.ker)
        (ideleClassLevelEquiv hup_ground (.ofMul c))).toMul) =
      Group.Abelianization.of (ideleClassArtinMap K L c) :=
    heUpLK.symm ▸ artinMap_restrictedLayer_eq_ideleClassArtinMap
      (new.subgroupLayer T.galHom.ker) hup_ground hup_top c
  have hx := mulEquiv_abelianizationCongr_eq_of_eq eUpLK hcomp'
  have hlevel := upperGroundEquiv_ideleClassLevelEquiv_eq T hK_fix hup_ground c
  have h1 := upperArtinMulHom_apply T hK_fix c
  have h2 := toMul_upperArtinAddHom (globalClassFormation ℚ) T
    (ideleClassLevelEquiv hK_fix (.ofMul c))
  rw [hlevel] at h2
  exact h1.trans (h2.trans (congrArg (new.subgroupGalEquiv T.galHom.ker).abelianizationCongr hx))

private theorem upperArtinMulHom_smul
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {old new : NormalLayer (AbsoluteGaloisGroup ℚ)} (T : LayerRefinement old new)
    (hK_fix : fixedField old.top.toSubgroup = K)
    (eGalK : old.Gal ≃* (K ≃ₐ[ℚ] K))
    (heGalK : ∀ (u : old.ground) (x : K),
      ((eGalK u x : K) : SeparableClosure ℚ) = (u : AbsoluteGaloisGroup ℚ) x)
    (σ : K ≃ₐ[ℚ] K) (c : IdeleClassGroup (𝓞 K) K) :
    let _ := T.kerAbelianizationAction
    upperArtinMulHom T hK_fix (σ • c) =
      eGalK.symm σ • upperArtinMulHom T hK_fix c := by
  let _ : MulDistribMulAction old.Gal (Group.Abelianization T.galHom.ker) :=
    T.kerAbelianizationAction
  apply Additive.ofMul.injective
  rw [upperArtinMulHom_apply_ofMul]
  have hρ : ideleClassLevelEquiv hK_fix ((ideleClassRep ℚ K).ρ σ (.ofMul c)) =
      (old.rep (globalFormation ℚ)).ρ (eGalK.symm σ) (ideleClassLevelEquiv hK_fix (.ofMul c)) :=
    old.ideleClassLevelEquiv_ρ hK_fix heGalK σ (.ofMul c)
  have hρ' : ideleClassLevelEquiv hK_fix (.ofMul (σ • c)) =
      (old.rep (globalFormation ℚ)).ρ (eGalK.symm σ) (ideleClassLevelEquiv hK_fix (.ofMul c)) :=
    hρ
  have hcomm := Rep.hom_comm_apply (T.upperArtinRepHom (globalClassFormation ℚ)) (eGalK.symm σ)
    (ideleClassLevelEquiv hK_fix (.ofMul c))
  have hlhs : Rep.toAdditive ((T.upperArtinRepHom (globalClassFormation ℚ)).hom
      (ideleClassLevelEquiv hK_fix (.ofMul (σ • c)))) =
      Rep.toAdditive ((Rep.ofMulDistribMulAction old.Gal (Group.Abelianization T.galHom.ker)).ρ
        (eGalK.symm σ) ((T.upperArtinRepHom (globalClassFormation ℚ)).hom
          (ideleClassLevelEquiv hK_fix (.ofMul c)))) :=
    congrArg Rep.toAdditive
      ((congrArg (T.upperArtinRepHom (globalClassFormation ℚ)).hom hρ').trans hcomm)
  rw [hlhs]
  have hrhs : Rep.toAdditive
        ((Rep.ofMulDistribMulAction old.Gal (Group.Abelianization T.galHom.ker)).ρ
          (eGalK.symm σ) ((T.upperArtinRepHom (globalClassFormation ℚ)).hom
            (ideleClassLevelEquiv hK_fix (.ofMul c)))) =
      Additive.ofMul (eGalK.symm σ •
        (Rep.toAdditive ((T.upperArtinRepHom (globalClassFormation ℚ)).hom
          (ideleClassLevelEquiv hK_fix (.ofMul c)))).toMul) := rfl
  rw [hrhs]
  exact congrArg (fun z ↦ Additive.ofMul (eGalK.symm σ • z))
    (congrArg Additive.toMul (upperArtinMulHom_apply_ofMul T hK_fix c)).symm

private theorem surjective_upperArtinMulHom
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {old new : NormalLayer (AbsoluteGaloisGroup ℚ)} (T : LayerRefinement old new)
    (hK_fix : fixedField old.top.toSubgroup = K) :
    Function.Surjective (upperArtinMulHom T hK_fix) := fun y ↦ by
  let _ : MulDistribMulAction old.Gal (Group.Abelianization T.galHom.ker) :=
    T.kerAbelianizationAction
  obtain ⟨x, hx⟩ := T.surjective_upperArtinRepHom (globalClassFormation ℚ)
    ((Rep.toAdditive (M := old.Gal) (G := Group.Abelianization T.galHom.ker)).symm (.ofMul y))
  obtain ⟨a, rfl⟩ := (ideleClassLevelEquiv hK_fix).surjective x
  refine ⟨Additive.toMul a, Additive.ofMul.injective ?_⟩
  rw [upperArtinMulHom_apply_ofMul]
  have ha : ideleClassLevelEquiv hK_fix (.ofMul (Additive.toMul a)) =
      ideleClassLevelEquiv hK_fix a := congrArg (ideleClassLevelEquiv hK_fix) (ofMul_toMul a)
  rw [ha, hx, AddEquiv.apply_symm_apply]

private theorem ker_upperArtinMulHom_eq
    {K L : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ L] [_root_.Algebra K L] [IsScalarTower K L (SeparableClosure ℚ)]
    [IsAbelianGalois K L]
    {old new : NormalLayer (AbsoluteGaloisGroup ℚ)} (T : LayerRefinement old new)
    (hK_fix : fixedField old.top.toSubgroup = K)
    (hup_ground : fixedField (new.subgroupLayer T.galHom.ker).ground.toSubgroup = K)
    (hup_top : fixedField (new.subgroupLayer T.galHom.ker).top.toSubgroup = L)
    (eUpLK : (new.subgroupLayer T.galHom.ker).Gal ≃* Gal(L/K))
    (heUpLK : eUpLK = (new.subgroupLayer T.galHom.ker).galEquivOfFixedField hup_ground hup_top) :
    (upperArtinMulHom T hK_fix).ker =
      (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range := by
  open scoped IsMulCommutative in
  rw [← ker_ideleClassArtinMap K L]
  ext c
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker,
    upperArtinMulHom_eq_ideleClassArtinMap T hK_fix hup_ground hup_top eUpLK heUpLK c,
    EmbeddingLike.map_eq_one_iff, EmbeddingLike.map_eq_one_iff,
    ← map_one (Group.Abelianization.of (G := Gal(L/K)))]
  exact Group.Abelianization.of_injective.eq_iff

private structure UpperArtinEquivWitness
    {K L : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ L] [_root_.Algebra K L] [IsAbelianGalois K L]
    {old new : NormalLayer (AbsoluteGaloisGroup ℚ)} (T : LayerRefinement old new)
    (hK_fix : fixedField old.top.toSubgroup = K)
    (eGalK : old.Gal ≃* (K ≃ₐ[ℚ] K))
    (eUpLK : (new.subgroupLayer T.galHom.ker).Gal ≃* Gal(L/K))
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ : EquivariantIdeleClassHom K M) where
  equiv : M ≃* Group.Abelianization T.galHom.ker
  map_rep : ∀ c : IdeleClassGroup (𝓞 K) K,
    let _ := T.kerAbelianizationAction
    Additive.ofMul (equiv (Φ.toMonoidHom c)) =
      Rep.toAdditive ((T.upperArtinRepHom (globalClassFormation ℚ)).hom
        (ideleClassLevelEquiv hK_fix (.ofMul c)))
  map_artin : ∀ c : IdeleClassGroup (𝓞 K) K,
    equiv (Φ.toMonoidHom c) = (new.subgroupGalEquiv T.galHom.ker).abelianizationCongr
      (eUpLK.symm.abelianizationCongr (Group.Abelianization.of (ideleClassArtinMap K L c)))
  map_smul : ∀ (σ : K ≃ₐ[ℚ] K) (m : M),
    let _ := T.kerAbelianizationAction
    equiv (σ • m) = eGalK.symm σ • equiv m

private def buildUpperArtinEquivWitness
    {K L : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ L]
    [_root_.Algebra K L] [IsScalarTower K L (SeparableClosure ℚ)] [IsAbelianGalois K L]
    {old new : NormalLayer (AbsoluteGaloisGroup ℚ)} (T : LayerRefinement old new)
    (hK_fix : fixedField old.top.toSubgroup = K)
    (hup_ground : fixedField (new.subgroupLayer T.galHom.ker).ground.toSubgroup = K)
    (hup_top : fixedField (new.subgroupLayer T.galHom.ker).top.toSubgroup = L)
    (eGalK : old.Gal ≃* (K ≃ₐ[ℚ] K))
    (heGalK : ∀ (u : old.ground) (x : K),
      ((eGalK u x : K) : SeparableClosure ℚ) = (u : AbsoluteGaloisGroup ℚ) x)
    (eUpLK : (new.subgroupLayer T.galHom.ker).Gal ≃* Gal(L/K))
    (heUpLK : eUpLK = (new.subgroupLayer T.galHom.ker).galEquivOfFixedField hup_ground hup_top)
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ : EquivariantIdeleClassHom K M) (hsurj : Function.Surjective Φ.toMonoidHom)
    (hnorm : (ideleClassNormMap K L :
      IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range = Φ.toMonoidHom.ker) :
    UpperArtinEquivWitness T hK_fix eGalK eUpLK Φ := by
  let _ : MulDistribMulAction old.Gal (Group.Abelianization T.galHom.ker) :=
    T.kerAbelianizationAction
  have hker : (upperArtinMulHom T hK_fix).ker = Φ.toMonoidHom.ker :=
    (ker_upperArtinMulHom_eq T hK_fix hup_ground hup_top eUpLK heUpLK).trans hnorm
  have hex := quotientEquiv_of_surjective_eq_ker Φ.toMonoidHom hsurj
    (upperArtinMulHom T hK_fix) (surjective_upperArtinMulHom T hK_fix) hker
  let eM : M ≃* Group.Abelianization T.galHom.ker := hex.choose
  have heM : ∀ c : IdeleClassGroup (𝓞 K) K,
      eM (Φ.toMonoidHom c) = upperArtinMulHom T hK_fix c :=
    hex.choose_spec
  refine
    { equiv := eM
      map_rep := fun c ↦
        (congrArg Additive.ofMul (heM c)).trans (upperArtinMulHom_apply_ofMul T hK_fix c)
      map_artin := fun c ↦
        (heM c).trans
          (upperArtinMulHom_eq_ideleClassArtinMap T hK_fix hup_ground hup_top eUpLK heUpLK c)
      map_smul := fun σ m ↦ ?_ }
  obtain ⟨c, rfl⟩ := hsurj m
  change eM (σ • Φ.toMonoidHom c) = eGalK.symm σ • eM (Φ.toMonoidHom c)
  rw [← Φ.map_smul, heM, heM]
  exact upperArtinMulHom_smul T hK_fix eGalK heGalK σ c

private theorem layerGalEquiv_restrictNormal_eq_galHom
    {K L : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K] [IsGalois ℚ K]
    [FiniteDimensional ℚ L] [IsGalois ℚ L]
    [_root_.Algebra K L] [IsScalarTower K L (SeparableClosure ℚ)]
    (hVL_VK : fixingOpenNormalSubgroup ℚ L ≤ fixingOpenNormalSubgroup ℚ K)
    (g : (fixingLayerOfIntermediateFieldRat L).Gal) :
    (layerGalEquiv L.val g).restrictNormal K =
      layerGalEquiv K.val ((LayerRefinement.ofOpenNormal hVL_VK).galHom g) := by
  induction g using QuotientGroup.induction_on with
  | H u =>
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    let uK : (fixingLayerOfIntermediateFieldRat K).ground :=
      ⟨(u : AbsoluteGaloisGroup ℚ),
        (NormalLayer.ground_ofOpenNormal (fixingOpenNormalSubgroup ℚ K)).symm ▸
          Subgroup.mem_top _⟩
    have hgal : (LayerRefinement.ofOpenNormal hVL_VK).galHom (QuotientGroup.mk u) =
        QuotientGroup.mk uK := by
      rw [LayerRefinement.galHom_mk]
      exact congrArg QuotientGroup.mk (Subtype.ext rfl)
    have hcomm := AlgEquiv.restrictNormal_commutes (layerGalEquiv L.val u) K x
    have hcomm' : (((layerGalEquiv L.val u).restrictNormal K x : K) : SeparableClosure ℚ) =
        ((layerGalEquiv L.val u (algebraMap K L x) : L) : SeparableClosure ℚ) := by
      change algebraMap K (SeparableClosure ℚ) ((layerGalEquiv L.val u).restrictNormal K x) =
        algebraMap L (SeparableClosure ℚ) (layerGalEquiv L.val u (algebraMap K L x))
      rw [IsScalarTower.algebraMap_apply K L (SeparableClosure ℚ), hcomm]
    rw [hcomm', layerGalEquiv_val_apply_coe L u (algebraMap K L x), hgal,
      layerGalEquiv_val_apply_coe K uK x]
    exact congrArg (u : AbsoluteGaloisGroup ℚ)
      (IsScalarTower.algebraMap_apply K L (SeparableClosure ℚ) x).symm

private theorem layerGalEquiv_subgroupGalEquiv_eq_restrictScalars
    {K L : IntermediateField ℚ (SeparableClosure ℚ)}
    [_root_.Algebra K L] [IsScalarTower K L (SeparableClosure ℚ)]
    {old new : NormalLayer (AbsoluteGaloisGroup ℚ)} (T : LayerRefinement old new)
    (hup_ground : fixedField (new.subgroupLayer T.galHom.ker).ground.toSubgroup = K)
    (hup_top : fixedField (new.subgroupLayer T.galHom.ker).top.toSubgroup = L)
    (eGalL : new.Gal ≃* (L ≃ₐ[ℚ] L))
    (heGalL : ∀ (u : new.ground) (x : L),
      ((eGalL u x : L) : SeparableClosure ℚ) = (u : AbsoluteGaloisGroup ℚ) x)
    (γ : (new.subgroupLayer T.galHom.ker).Gal) :
    eGalL (new.subgroupGalEquiv T.galHom.ker γ : new.Gal) =
      ((new.subgroupLayer T.galHom.ker).galEquivOfFixedField hup_ground hup_top γ).restrictScalars
        ℚ := by
  induction γ using QuotientGroup.induction_on with
  | H v =>
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    have hv2 : (v : AbsoluteGaloisGroup ℚ) ∈ new.subgroupGround T.galHom.ker := by
      rw [← NormalLayer.ground_subgroupLayer]
      exact v.property
    have hsub : (new.subgroupGalEquiv T.galHom.ker (QuotientGroup.mk v) : new.Gal) =
        QuotientGroup.mk ⟨(v : AbsoluteGaloisGroup ℚ),
          ((new.mem_subgroupGround T.galHom.ker).mp hv2).1⟩ := by
      rw [new.subgroupGalEquiv_apply_coe, LayerRestriction.galHom_mk]
      rfl
    rw [hsub, heGalL]
    exact ((new.subgroupLayer T.galHom.ker).coe_galEquivOfFixedField_mk_apply
      hup_ground hup_top v x).symm

private theorem abelianizedTowerExtension_smul_inl
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] {old new : NormalLayer G} (T : LayerRefinement old new)
    (q : new.Gal ⧸ (⁅T.galHom.ker, T.galHom.ker⁆ : Subgroup new.Gal))
    (n : Group.Abelianization T.galHom.ker) :
    let _ := T.kerAbelianizationAction
    T.abelianizedTowerExtension.inl (T.abelianizedTowerExtension.rightHom q • n) =
      q * T.abelianizedTowerExtension.inl n * q⁻¹ := by
  let _ : MulDistribMulAction old.Gal (Group.Abelianization T.galHom.ker) :=
    T.kerAbelianizationAction
  dsimp only
  have hind := (GroupExtension.inducesAction_iff (S := T.abelianizedTowerExtension)).mp
    T.inducesAction_abelianizedTowerExtension q n
  rw [← hind]
  exact T.abelianizedTowerExtension.inl_conjAct_comm

private theorem commutator_ker_eq_bot_of_equiv_comm
    {G_new G_old A : Type*} [Group G_new] [Group G_old] [Group A] [IsMulCommutative A]
    (f : G_new →* G_old) {H : Type*} [Group H]
    (e₁ : H ≃* f.ker) (e₂ : H ≃* A) :
    (⁅f.ker, f.ker⁆ : Subgroup G_new) = ⊥ := by
  have hcomm : IsMulCommutative f.ker :=
    ⟨⟨fun a b ↦ e₁.symm.injective <| e₂.injective <| by
      rw [map_mul, map_mul, map_mul, map_mul, IsMulCommutative.is_comm.comm]⟩⟩
  rw [← f.ker.map_subtype_commutator]
  have hc : commutator f.ker = ⊥ :=
    (Subgroup.commutator_eq_bot_iff_le_centralizer).mpr fun x _ y _ ↦
      IsMulCommutative.is_comm.comm y x
  rw [hc, Subgroup.map_bot]

private theorem semidirect_artin_eval
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [_root_.Algebra ℚ K] [_root_.Algebra ℚ L] [_root_.Algebra K L]
    [IsScalarTower ℚ K L] [IsAbelianGalois K L]
    {G_old G_new G_up : Type} [Group G_old] [Group G_new] [Group G_up]
    (f_gal : G_new →* G_old)
    (eGalL : G_new ≃* (L ≃ₐ[ℚ] L))
    (eUpLK : G_up ≃* Gal(L/K))
    (eSub : G_up ≃* f_gal.ker)
    (heUp_embed : ∀ γ : G_up, eGalL (eSub γ : G_new) = (eUpLK γ).restrictScalars ℚ)
    (inl_ab : Group.Abelianization f_gal.ker →*
      (G_new ⧸ (⁅f_gal.ker, f_gal.ker⁆ : Subgroup G_new)))
    (hinl_ab_of : ∀ n : f_gal.ker, inl_ab (Group.Abelianization.of n) =
      QuotientGroup.mk (n : G_new))
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (eM : M ≃* Group.Abelianization f_gal.ker)
    (Φ_hom : IdeleClassGroup (𝓞 K) K →* M)
    (heM_artin : ∀ c : IdeleClassGroup (𝓞 K) K,
      eM (Φ_hom c) = eSub.abelianizationCongr
        (eUpLK.symm.abelianizationCongr (Group.Abelianization.of (ideleClassArtinMap K L c))))
    (eQuotL : (G_new ⧸ (⁅f_gal.ker, f_gal.ker⁆ : Subgroup G_new)) ≃* (L ≃ₐ[ℚ] L))
    (heQuotL_mk : ∀ g : G_new, eQuotL (QuotientGroup.mk g) = eGalL g)
    (e : M ⋊[MulDistribMulAction.toMulAut (K ≃ₐ[ℚ] K) M] (K ≃ₐ[ℚ] K)
      ≃* (L ≃ₐ[ℚ] L))
    (he_inl : ∀ m : M, e ⟨m, 1⟩ = eQuotL (inl_ab (eM m)))
    (c : IdeleClassGroup (𝓞 K) K) :
    e ⟨Φ_hom c, 1⟩ = (ideleClassArtinMap K L c).restrictScalars ℚ := by
  rw [he_inl, heM_artin]
  change eQuotL (inl_ab (Group.Abelianization.map eSub.toMonoidHom
      (Group.Abelianization.map eUpLK.symm.toMonoidHom
        (Group.Abelianization.of (ideleClassArtinMap K L c))))) = _
  rw [Group.Abelianization.map_of, Group.Abelianization.map_of, hinl_ab_of, heQuotL_mk,
    MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, heUp_embed,
    MulEquiv.apply_symm_apply]

private theorem exists_semidirectProduct_galEquiv_of_pushforward_eq_zero
    {K L : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K] [IsGalois ℚ K]
    [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (hKL : K ≤ L) [_root_.Algebra K L] [IsScalarTower ℚ K L]
    [IsScalarTower K L (SeparableClosure ℚ)] [IsAbelianGalois K L]
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ : EquivariantIdeleClassHom K M)
    (hsurj : Function.Surjective Φ.toMonoidHom)
    (hzero : fundamentalClassPushforward Φ = 0)
    (hnorm : (ideleClassNormMap K L :
      IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range = Φ.toMonoidHom.ker) :
    ∃ e : M ⋊[MulDistribMulAction.toMulAut (K ≃ₐ[ℚ] K) M] (K ≃ₐ[ℚ] K)
        ≃* (L ≃ₐ[ℚ] L),
      (∀ (m : M) (σ : K ≃ₐ[ℚ] K), (e ⟨m, σ⟩).restrictNormal K = σ) ∧
      (∀ c : IdeleClassGroup (𝓞 K) K,
        e ⟨Φ.toMonoidHom c, 1⟩ = (ideleClassArtinMap K L c).restrictScalars ℚ) := by
  let old := fixingLayerOfIntermediateFieldRat K
  let new := fixingLayerOfIntermediateFieldRat L
  have hVL_VK : fixingOpenNormalSubgroup ℚ L ≤ fixingOpenNormalSubgroup ℚ K := by
    intro g hg
    rw [TauCeti.mem_fixingOpenNormalSubgroup_iff L.val] at hg
    rw [TauCeti.mem_fixingOpenNormalSubgroup_iff K.val]
    intro x
    exact hg ⟨x.val, hKL x.property⟩
  let T : LayerRefinement old new := LayerRefinement.ofOpenNormal hVL_VK
  let _ : MulDistribMulAction old.Gal (Group.Abelianization T.galHom.ker) :=
    T.kerAbelianizationAction
  have hK_fix : fixedField old.top.toSubgroup = K :=
    fixedField_top_fixingLayerOfIntermediateFieldRat K
  have hL_fix : fixedField new.top.toSubgroup = L :=
    fixedField_top_fixingLayerOfIntermediateFieldRat L
  have hup_ground : fixedField (new.subgroupLayer T.galHom.ker).ground.toSubgroup = K := by
    rw [T.subgroupLayer_ker_ground_eq_old_top]; exact hK_fix
  have hup_top : fixedField (new.subgroupLayer T.galHom.ker).top.toSubgroup = L := by
    rw [new.top_subgroupLayer]; exact hL_fix
  let eGalK : old.Gal ≃* (K ≃ₐ[ℚ] K) := layerGalEquiv K.val
  let eGalL : new.Gal ≃* (L ≃ₐ[ℚ] L) := layerGalEquiv L.val
  let eUpLK : (new.subgroupLayer T.galHom.ker).Gal ≃* Gal(L/K) :=
    (new.subgroupLayer T.galHom.ker).galEquivOfFixedField hup_ground hup_top
  let W := buildUpperArtinEquivWitness T hK_fix hup_ground hup_top eGalK
    (layerGalEquiv_val_apply_coe K) eUpLK rfl Φ hsurj hnorm
  have hcls0 : T.abelianizedTowerClass = 0 :=
    abelianizedTowerClass_eq_zero_of_pushforward_eq_zero T hK_fix eGalK
      (layerGalEquiv_val_apply_coe K) Φ hzero W.equiv W.map_rep W.map_smul
  obtain ⟨s₀⟩ := T.nonempty_splitting_abelianizedTowerExtension_iff.mpr hcls0
  have hcomm_bot : (⁅T.galHom.ker, T.galHom.ker⁆ : Subgroup new.Gal) = ⊥ :=
    commutator_ker_eq_bot_of_equiv_comm T.galHom (new.subgroupGalEquiv T.galHom.ker) eUpLK
  let eQuotL :
      (new.Gal ⧸ (⁅T.galHom.ker, T.galHom.ker⁆ : Subgroup new.Gal)) ≃* (L ≃ₐ[ℚ] L) :=
    (QuotientGroup.quotientMulEquivOfEq hcomm_bot).trans
      (QuotientGroup.quotientBot.trans eGalL)
  have heQuotL_mk (g : new.Gal) : eQuotL (QuotientGroup.mk g) = eGalL g := rfl
  let data := semidirectProductEquivOfExtensionData
    T.abelianizedTowerExtension
    (abelianizedTowerExtension_smul_inl T)
    eQuotL eGalK eGalL
    (QuotientGroup.mk' (⁅T.galHom.ker, T.galHom.ker⁆ : Subgroup new.Gal))
    QuotientGroup.mk_surjective
    heQuotL_mk
    (fun g ↦ by
      rw [T.abelianizedTowerExtension_rightHom, QuotientGroup.mk'_apply,
        T.abelianizedTowerRightHom_mk]
      exact layerGalEquiv_restrictNormal_eq_galHom hVL_VK g)
    W.equiv W.map_smul s₀
  exact ⟨data.val, data.property.1,
    semidirect_artin_eval T.galHom eGalL eUpLK (new.subgroupGalEquiv T.galHom.ker)
      (layerGalEquiv_subgroupGalEquiv_eq_restrictScalars T hup_ground hup_top eGalL
        (layerGalEquiv_val_apply_coe L))
      T.abelianizedTowerInl T.abelianizedTowerInl_of W.equiv Φ.toMonoidHom W.map_artin
      eQuotL heQuotL_mk data.val (fun m ↦ by
        simpa only [T.abelianizedTowerExtension_inl] using data.property.2 m)⟩

/-- **Shafarevich splitting realization theorem over `ℚ`**: if `K/ℚ` is a finite Galois
extension inside `SeparableClosure ℚ` and `Φ : EquivariantIdeleClassHom K M` is a surjective
continuous `Gal(K/ℚ)`-equivariant idele-class homomorphism onto a finite commutative
`Gal(K/ℚ)`-module `M` with `fundamentalClassPushforward Φ = 0`, then there exists a finite Galois
extension `L/ℚ` with `K ≤ L` and `L/K` abelian such that:
1. the norm subgroup `N_{L/K}(C_L)` equals `ker Φ`;
2. at every finite prime `w` of `K` and `w'` of `L` above `w`, the local norm subgroup
   `N_{L_{w'}/K_w}(L_{w'}ˣ)` is `{u ∈ K_wˣ | Φ(ofAdicCompletion w u) = 1}`;
3. every finite prime `w` of `K` where `Φ` vanishes on `(w.adicCompletionIntegers K)ˣ` is
   unramified in `L`;
4. if `Φ` vanishes on all infinite ideles `(InfiniteAdeleRing K)ˣ`, then `L/K` is unramified at
   all infinite places (`IsUnramifiedAtInfinitePlaces K L`);
5. there exists a semidirect-product Galois isomorphism `e : M ⋊ Gal(K/ℚ) ≃* Gal(L/ℚ)`
   projecting to `restrictNormal K` on `Gal(K/ℚ)` and satisfying
   `e ⟨Φ c, 1⟩ = (ideleClassArtinMap K L c).restrictScalars ℚ` for all `c ∈ C_K`. -/
theorem exists_split_extension_of_fundamentalClassPushforward_eq_zero
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {M : Type} [CommGroup M] [Finite M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ : EquivariantIdeleClassHom K M)
    (hsurj : Function.Surjective Φ.toMonoidHom)
    (hzero : fundamentalClassPushforward Φ = 0) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ)) (hKL : K ≤ L),
      let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      ∃ (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L) (_ : IsAbelianGalois K L)
        (e : M ⋊[MulDistribMulAction.toMulAut (K ≃ₐ[ℚ] K) M] (K ≃ₐ[ℚ] K)
          ≃* (L ≃ₐ[ℚ] L)),
        (ideleClassNormMap K L :
          IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range = Φ.toMonoidHom.ker ∧
        (∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L))
          [w'.asIdeal.LiesOver w.asIdeal] (u : (w.adicCompletion K)ˣ),
          u ∈ TauCeti.normGroup (w.adicCompletion K) (w'.adicCompletion L) ↔
            Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1) ∧
        (∀ (w : HeightOneSpectrum (𝓞 K)),
          (∀ u : (w.adicCompletionIntegers K)ˣ,
            Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
              (Units.map (w.adicCompletionIntegers K).subtype.toMonoidHom u)) = 1) →
          ∀ (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver w.asIdeal],
            _root_.Algebra.IsUnramifiedAt (𝓞 K) w'.asIdeal) ∧
        ((∀ x : (InfiniteAdeleRing K)ˣ,
            Φ.toMonoidHom (IdeleGroup.ofInfiniteIdele (𝓞 K) K x) = 1) →
          IsUnramifiedAtInfinitePlaces K L) ∧
        (∀ (m : M) (σ : K ≃ₐ[ℚ] K), (e ⟨m, σ⟩).restrictNormal K = σ) ∧
        (∀ c : IdeleClassGroup (𝓞 K) K,
          e ⟨Φ.toMonoidHom c, 1⟩ = (ideleClassArtinMap K L c).restrictScalars ℚ) := by
  obtain ⟨L, hKL, hfinL, hgalL, habKL, hnorm⟩ :=
    exists_galois_rat_classField_of_equivariantIdeleClassHom Φ
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have _ : FiniteDimensional ℚ L := hfinL
  have _ : IsGalois ℚ L := hgalL
  have _ : IsAbelianGalois K L := habKL
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K L (SeparableClosure ℚ) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨hloc_norm, hfin_unr, hinf_unr⟩ :=
    unramified_finite_and_infinite_of_ideleClassNorm_eq_ker Φ hnorm
  obtain ⟨e, he_res, he_artin⟩ :=
    exists_semidirectProduct_galEquiv_of_pushforward_eq_zero hKL Φ hsurj hzero hnorm
  exact ⟨L, hKL, hfinL, hgalL, habKL, e, hnorm, hloc_norm, hfin_unr, hinf_unr, he_res, he_artin⟩

end ShafarevichSplitting

end TauCeti.Algebra.SchacherSonnProof
