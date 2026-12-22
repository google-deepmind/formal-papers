/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.PotentialGoodCM
public import PaperLib.NumberTheory.ClassFieldHecke.VeluPointMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.LocalField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
public import TauCeti.NumberTheory.LocalField.Unramified.Reduction

/-!
# Good Reduction of Prime-to-`p` CM Endomorphisms via Vélu Quotients

Let `K` be a nonarchimedean local field with residue field `𝓀[K]`, and let `W` be an elliptic
curve over `K` with good reduction over `𝒪[K]`, admitting an endomorphism `φ` satisfying
`φ ^ 2 - b • φ + c • 1 = 0` with `b ^ 2 - 4 * c < 0` and `(c.natAbs : 𝓀[K]) ≠ 0`.
This file constructs a finite extension `k / 𝓀[K]` and an endomorphism `φ_k` of
`(W.reduction 𝒪[K])⁄k` satisfying `φ_k ^ 2 - b • φ_k + c • 1 = 0`.

Combining with `PotentialGoodCM.exists_finiteExtension_goodReduction_of_cm` gives
`exists_reduced_cm_curve`, which applies to any CM elliptic curve over a local field without
requiring good reduction upfront.
-/

public section

open ValuativeRel IsLocalRing WeierstrassCurve TauCeti TauCeti.Isogeny TauCeti.VeluPointMap

namespace TauCeti.VeluReduction

private lemma map_quadratic_eq {F E : Type*} [Field F] [Field E] (σ : F →+* E)
    {W : WeierstrassCurve.Affine F} [W.IsElliptic] (φ : Hom W W) (b c : ℤ) :
    (φ ^ 2 - b • φ + c • 1).map σ = (φ.map σ) ^ 2 - b • (φ.map σ) + c • 1 := by
  simp only [sq, Hom.mul_def, Hom.map_add, Hom.map_sub, Hom.comp_map,
    Hom.map_zsmul, Hom.one_def, Hom.id_map]

private lemma map_variableChangeIsogeny {F E : Type*} [Field F] [Field E] (σ : F →+* E)
    {W₁ W₂ : WeierstrassCurve.Affine F} (C : VariableChange F) (h : C • W₁ = W₂)
    (h' : C.map σ • W₁.map σ = W₂.map σ) :
    (Isogeny.variableChangeIsogeny C h).map σ = Isogeny.variableChangeIsogeny (C.map σ) h' := by
  have hinv : (C.map σ)⁻¹ = C⁻¹.map σ := (map_inv (VariableChange.mapHom σ) C).symm
  have hu : ((C.map σ)⁻¹.u : E) = σ (C⁻¹.u : F) := by rw [hinv]; rfl
  have hr : (C.map σ)⁻¹.r = σ C⁻¹.r := by rw [hinv]; rfl
  have hs : (C.map σ)⁻¹.s = σ C⁻¹.s := by rw [hinv]; rfl
  have ht : (C.map σ)⁻¹.t = σ C⁻¹.t := by rw [hinv]; rfl
  refine Isogeny.ext (WeierstrassCurve.Affine.CoordinateRing.algHom_ext ?_ ?_)
  · simp only [Isogeny.map_pullback, CoordinatePullback.map_of_X,
      Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangePullback_apply,
      WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm_of_X,
      map_add, map_mul, map_pow,
      WeierstrassCurve.Affine.FunctionField.map_algebraMap_coordinateRing,
      WeierstrassCurve.Affine.CoordinateRing.map_of_X,
      ← IsScalarTower.algebraMap_apply,
      WeierstrassCurve.Affine.FunctionField.map_algebraMap, hu, hr]
  · simp only [Isogeny.map_pullback, CoordinatePullback.map_root,
      Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangePullback_apply,
      WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm_root,
      map_add, map_mul, map_pow,
      WeierstrassCurve.Affine.FunctionField.map_algebraMap_coordinateRing,
      WeierstrassCurve.Affine.CoordinateRing.map_of_X,
      WeierstrassCurve.Affine.CoordinateRing.map_root,
      ← IsScalarTower.algebraMap_apply,
      WeierstrassCurve.Affine.FunctionField.map_algebraMap, hu, hs, ht]

private lemma fieldPullback_map_veluX_veluY
    {F E : Type*} [Field F] [Field E] [DecidableEq F] [DecidableEq E] (σ : F →+* E)
    (W V : WeierstrassCurve.Affine F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ]
    (ψ : Isogeny W V)
    (hX : ψ.fieldPullback V.genericX = W.veluX Φ)
    (hY : ψ.fieldPullback V.genericY = W.veluY Φ) :
    let Φ' := Φ.map (mapAlongSelfHom W σ)
    have _ : Finite Φ' := Set.Finite.to_subtype
      ((Set.finite_coe_iff.mp (inferInstance : Finite Φ)).image _)
    (ψ.map σ).fieldPullback (V.map σ).genericX = (W.map σ).veluX Φ' ∧
    (ψ.map σ).fieldPullback (V.map σ).genericY = (W.map σ).veluY Φ' := by
  intro Φ' _
  have h1 := functionField_map_veluX_veluY W Φ σ
  exact ⟨by rw [← WeierstrassCurve.Affine.FunctionField.map_genericX V σ,
      Isogeny.map_fieldPullback_map, hX]; exact h1.1,
    by rw [← WeierstrassCurve.Affine.FunctionField.map_genericY V σ,
      Isogeny.map_fieldPullback_map, hY]; exact h1.2⟩

private lemma exists_unramified_residueField_equiv.{u}
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    (k₁ : Type u) [Field k₁] [Algebra 𝓀[L] k₁] [Module.Finite 𝓀[L] k₁] :
    ∃ (L' : Type u) (_ : Field L') (_ : ValuativeRel L') (_ : TopologicalSpace L')
      (_ : IsNonarchimedeanLocalField L') (_ : Algebra L L') (_ : ValuativeExtension L L')
      (_ : IsUnramified L L') (_ : DecidableEq L') (_ : DecidableEq 𝓀[L']),
      Nonempty (𝓀[L'] ≃ₐ[𝓀[L]] k₁) := by
  classical
  let f₁ := Module.finrank 𝓀[L] k₁
  let L' := TauCeti.unramifiedExtension L (AlgebraicClosure L) f₁
  let _ := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) L'
  let _ := finiteIntermediateFieldTopology L (AlgebraicClosure L) L'
  have _ := finiteIntermediateField_isNonarchimedeanLocalField L (AlgebraicClosure L) L'
  have _ := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) L'
  have _ : IsUnramified L L' := isUnramified_unramifiedExtension
  exact ⟨L', inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    TauCeti.nonempty_residueFieldAlgEquiv_unramifiedExtension L (AlgebraicClosure L) k₁⟩

private lemma exists_divisionField_localField.{u}
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) [W.IsElliptic]
    [IsMinimal 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    {ℓ : ℕ} [NeZero ℓ] (hℓk : (ℓ : 𝓀[K]) ≠ 0) (hℓK : (ℓ : K) ≠ 0) :
    ∃ (M : Type u) (_ : Field M) (_ : ValuativeRel M) (_ : TopologicalSpace M)
      (_ : IsNonarchimedeanLocalField M) (_ : Algebra K M) (_ : ValuativeExtension K M)
      (_ : IsUnramified K M) (_ : DecidableEq M) (_ : DecidableEq 𝓀[M])
      (_ : (W⁄M).IsElliptic),
      Nat.card (AddSubgroup.torsionBy (W⁄M).toAffine.Point ℓ) = ℓ ^ 2 := by
  classical
  let M := W.divisionField ℓ
  let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) M
  let _ := finiteIntermediateFieldTopology K (SeparableClosure K) M
  have _ := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) M
  have _ := finiteIntermediateField_valuativeExtension K (SeparableClosure K) M
  have _ : IsUnramified K M := isUnramified_divisionField_of_goodReduction W hℓk
  have hWM_ell : (W⁄M).IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hWM_ell, WeierstrassCurve.natCard_torsionBy_of_divisionField_le hℓK (le_refl M)⟩

/-- At good reduction, the reduction map is injective on prime-to-`p` `n`-torsion points. -/
private theorem reductionHom_inj_on_torsion
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [DecidableEq K] [DecidableEq 𝓀[K]]
    (W : WeierstrassCurve K) [W.IsElliptic]
    [IsMinimal 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    {n : ℕ} (hn : (n : 𝓀[K]) ≠ 0) {P₁ P₂ : W.toAffine.Point}
    (h1 : n • P₁ = 0) (h2 : n • P₂ = 0)
    (heq : WeierstrassCurve.Affine.Point.reductionHom (valuation K) P₁ =
      WeierstrassCurve.Affine.Point.reductionHom (valuation K) P₂) :
    P₁ = P₂ := by
  let eTor := W.toAffine.torsionNonsingularReductionAddEquivOfLocalField hn
  have hmem₁ : P₁ ∈ W.toAffine.nonsingularReduction (valuation K) := by simp
  have hmem₂ : P₂ ∈ W.toAffine.nonsingularReduction (valuation K) := by simp
  let x₁ : Submodule.torsionBy ℤ (W.toAffine.nonsingularReduction (valuation K)) (n : ℤ) :=
    ⟨⟨P₁, hmem₁⟩, by
      change (n : ℤ) • (⟨P₁, hmem₁⟩ : W.toAffine.nonsingularReduction (valuation K)) = 0
      apply Subtype.ext
      simpa using h1⟩
  let x₂ : Submodule.torsionBy ℤ (W.toAffine.nonsingularReduction (valuation K)) (n : ℤ) :=
    ⟨⟨P₂, hmem₂⟩, by
      change (n : ℤ) • (⟨P₂, hmem₂⟩ : W.toAffine.nonsingularReduction (valuation K)) = 0
      apply Subtype.ext
      simpa using h2⟩
  have hx : eTor x₁ = eTor x₂ := by
    apply Subtype.ext
    dsimp only [eTor]
    rw [WeierstrassCurve.Affine.coe_torsionNonsingularReductionAddEquivOfLocalField_apply,
      WeierstrassCurve.Affine.coe_torsionNonsingularReductionAddEquivOfLocalField_apply]
    change W.toAffine.nonsingularReductionHom (valuation K) ⟨P₁, hmem₁⟩ =
      W.toAffine.nonsingularReductionHom (valuation K) ⟨P₂, hmem₂⟩
    rw [← WeierstrassCurve.Affine.Point.reductionHom_apply (valuation K) P₁ hmem₁,
      ← WeierstrassCurve.Affine.Point.reductionHom_apply (valuation K) P₂ hmem₂]
    exact heq
  exact congrArg (fun z ↦ z.val.val) (eTor.injective hx)

/-- Stage 1: Over the unramified `N`-division field `L / K` (`N = c.natAbs`), a prime-to-`p`
quadratic endomorphism `φ` factors as `variableChangeIsogeny D ∘ veluIsogeny Φ` with `Φ` an
`N`-torsion subgroup of `(W⁄L)(L)`. -/
private theorem exists_velu_over_unramified.{u}
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) [W.IsElliptic]
    [IsMinimal 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0) (hNk : (c.natAbs : 𝓀[K]) ≠ 0)
    (φ : Hom W.toAffine W.toAffine) (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    ∃ (L : Type u) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra K L) (_ : ValuativeExtension K L)
      (_ : IsUnramified K L) (_ : DecidableEq L) (_ : DecidableEq 𝓀[L])
      (_ : (W⁄L).IsElliptic) (_ : IsMinimal 𝒪[L] (W⁄L))
      (_ : (integralModel 𝒪[L] (W⁄L)).IsElliptic)
      (ψL : Isogeny (W⁄L).toAffine (W⁄L).toAffine)
      (D : VariableChange L)
      (hD : D • WeierstrassCurve.Affine.veluCurve (W⁄L).toAffine ψL.ker = (W⁄L).toAffine),
      φ.map (algebraMap K L) = Hom.ofIsogeny ψL ∧
      (Isogeny.variableChangeIsogeny D hD).comp
        (WeierstrassCurve.Affine.veluIsogeny (W⁄L).toAffine ψL.ker) = ψL ∧
      (∀ R : ψL.ker, c.natAbs • R.val = 0) := by
  classical
  set N : ℕ := c.natAbs
  have ⟨hdeg, hφ_ne⟩ := degree_eq_of_quadratic hdisc φ hφ
  have hN_pos : 0 < N := by
    have : 0 < c := by nlinarith [sq_nonneg b]
    omega
  have _ : NeZero N := ⟨hN_pos.ne'⟩
  have hNK : (N : K) ≠ 0 := fun h0 ↦ hNk <| by
    have hO : (N : 𝒪[K]) = 0 := FaithfulSMul.algebraMap_injective 𝒪[K] K (by simpa using h0)
    simpa using congrArg (residue 𝒪[K]) hO
  let L := W.divisionField N
  let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) L
  let _ := finiteIntermediateFieldTopology K (SeparableClosure K) L
  have _ := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) L
  have _ := finiteIntermediateField_valuativeExtension K (SeparableClosure K) L
  have _ : IsUnramified K L := isUnramified_divisionField_of_goodReduction W hNk
  have hWL_ell : (W⁄L).IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
  have hWL_min : IsMinimal 𝒪[L] (W⁄L) := isMinimal_baseChange_of_isUnramified W
  have hW_good : W.HasGoodReduction 𝒪[K] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[K] W).2
      ‹(integralModel 𝒪[K] W).IsElliptic›.isUnit
  have hWL_good : (W⁄L).HasGoodReduction 𝒪[L] :=
    (hasGoodReduction_baseChange_iff 𝒪[K] 𝒪[L] algebraMap_comp_algebraMap_integerRing W).2
      hW_good
  have hWL_intEll : (integralModel 𝒪[L] (W⁄L)).IsElliptic :=
    ⟨(hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[L] (W⁄L)).1 hWL_good⟩
  let φL : Hom (W⁄L).toAffine (W⁄L).toAffine := φ.map (algebraMap K L)
  have hφL_ne : φL ≠ 0 := fun h ↦ hφ_ne ((Hom.map_eq_zero_iff φ (algebraMap K L)).1 h)
  obtain ⟨ψL, hψL_eq⟩ := (Hom.eq_zero_or_exists_ofIsogeny φL).resolve_left hφL_ne
  have hψL_deg : ψL.degree = N := by
    rw [← Hom.degree_ofIsogeny, ← hψL_eq]
    exact (Hom.degree_map _ _).trans hdeg
  have hNL_field : (N : L) ≠ 0 := by
    rw [← map_natCast (algebraMap K L)]; exact (map_ne_zero _).2 hNK
  have _ : Algebra.IsSeparable ψL.fieldPullback.fieldRange (W⁄L).toAffine.FunctionField :=
    isSeparable_of_degree_ne_zero ψL (by rwa [hψL_deg])
  let ψs := ψL.map (algebraMap L (SeparableClosure K))
  have hψs_deg : ψs.degree = N := (Isogeny.degree_map _ _).trans hψL_deg
  have hNs : (N : SeparableClosure K) ≠ 0 := by
    rw [← map_natCast (algebraMap K (SeparableClosure K))]
    exact (map_ne_zero _).2 hNK
  have _ : Algebra.IsSeparable ψs.fieldPullback.fieldRange
      ((W⁄L).toAffine.map (algebraMap L (SeparableClosure K))).FunctionField :=
    isSeparable_of_degree_ne_zero ψs (by rwa [hψs_deg])
  have hψs_tor : ∀ P : ψs.ker, N • P.val = 0 := fun ⟨P, hP⟩ ↦ by
    let Qs := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf _).symm P
    have hQs_ker : (Hom.ofIsogeny ψs).pointMap Qs = 0 := by
      rw [Hom.pointMap_ofIsogeny_eq_toPointHom, ← Isogeny.mem_ker_iff_toPointHom_eq_zero]
      simpa [Qs] using hP
    have hdual : (Hom.ofIsogeny ψs).dual.comp (Hom.ofIsogeny ψs) = N • Hom.id _ := by
      rw [Hom.dual_comp_self, Hom.degree_ofIsogeny, hψs_deg]
    have hpt := congrArg (fun f : Hom _ _ ↦ f.pointMap Qs) hdual
    simp only [Hom.comp_pointMap, hQs_ker, Hom.pointMap_zero, Hom.nsmul_pointMap,
      Hom.id_pointMap] at hpt
    have := congrArg (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
      ((W⁄L).toAffine.map (algebraMap L (SeparableClosure K)))) hpt.symm
    simpa [Qs] using this
  let fker : ψL.ker → ψs.ker := fun P ↦
    ⟨mapAlongSelfHom (W⁄L).toAffine (algebraMap L (SeparableClosure K)) P.val,
      (mem_ker_map_iff ψL (algebraMap L (SeparableClosure K))
        ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf (W⁄L).toAffine).symm P.val)).mp
        (by simp)⟩
  have hψL_ker_card : Nat.card ψL.ker = ψL.degree := by
    have hcard_s : Nat.card ψs.ker = N := by rw [ψs.card_ker_eq_degree, hψs_deg]
    have hsurj : Function.Surjective fker := by
      intro ⟨P, hP⟩
      let Qs := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf _).symm P
      have hNQs : N • Qs = 0 := by
        have h1 := congrArg (WeierstrassCurve.Affine.Point.equivBaseChangeSelf _).symm
          (hψs_tor ⟨P, hP⟩)
        simpa [Qs] using h1
      have hbc : (W⁄L).map (algebraMap L (SeparableClosure K)) = W⁄(SeparableClosure K) := by
        rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
        rfl
      let ebc := AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure K) ↦
        V.toAffine.Point) hbc
      have hmem : ebc Qs ∈ AddSubgroup.torsionBy (W⁄(SeparableClosure K)).toAffine.Point N := by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, hNQs, map_zero]
      obtain ⟨QL, hQL⟩ :=
        (W.divisionField_le_iff_forall_exists_map_eq (L := L)).1 le_rfl (ebc Qs) hmem
      have hQL_map : QL.mapAlong (algebraMap L (SeparableClosure K))
          (algebraMap L (SeparableClosure K)).injective = Qs := by
        apply ebc.injective
        rw [← hQL, WeierstrassCurve.Affine.Point.map_eq_cast_mapAlong L.val QL]
        rfl
      refine ⟨⟨WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          (W⁄L).toAffine QL, ?_⟩, ?_⟩
      · rw [mem_ker_map_iff ψL (algebraMap L (SeparableClosure K)) QL, hQL_map]
        simpa [Qs] using hP
      · apply Subtype.ext
        simp only [fker, mapAlongSelfHom_apply, AddEquiv.symm_apply_apply, hQL_map]
        exact AddEquiv.apply_symm_apply _ P
    have hinj : Function.Injective fker := fun P₁ P₂ h ↦
      Subtype.ext (mapAlongSelfHom_injective _ _ (congrArg Subtype.val h))
    rw [Nat.card_congr (Equiv.ofBijective fker ⟨hinj, hsurj⟩), hcard_s, hψL_deg]
  obtain ⟨D, ⟨hD, hfac⟩, -⟩ :=
    WeierstrassCurve.Affine.existsUnique_variableChangeIsogeny_comp_veluIsogeny_eq
      ψL hψL_ker_card
  have hΦ_tor : ∀ R : ψL.ker, N • R.val = 0 := fun R ↦ by
    apply mapAlongSelfHom_injective (W⁄L).toAffine (algebraMap L (SeparableClosure K))
    rw [map_nsmul, map_zero]
    exact hψs_tor (fker R)
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hWL_ell, hWL_min, hWL_intEll,
    ψL, D, hD, hψL_eq, hfac, hΦ_tor⟩

private lemma exists_velu_ker_equiv_baseChange
    {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [DecidableEq K] [DecidableEq 𝓀[K]]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [DecidableEq L] [DecidableEq 𝓀[L]] [Algebra K L] [ValuativeExtension K L]
    (W : WeierstrassCurve K) [IsMinimal 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    [IsMinimal 𝒪[L] (W⁄L)] [(integralModel 𝒪[L] (W⁄L)).IsElliptic]
    (hred : (W⁄L).reduction 𝒪[L] = (W.reduction 𝒪[K])⁄𝓀[L])
    (Φ : AddSubgroup (W.toAffine⁄K).toAffine.Point)
    (Φ_res : AddSubgroup ((W.reduction 𝒪[K]).toAffine⁄𝓀[K]).toAffine.Point)
    (eΦ : Φ ≃ Φ_res)
    (heΦ : ∀ R : Φ,
      WeierstrassCurve.Affine.Point.reductionHom (valuation K)
        ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R.val) =
      (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        (W.reduction 𝒪[K]).toAffine).symm (eΦ R).val) :
    ∃ (eΦL : ↥(Φ.map (mapAlongSelfHom W.toAffine (algebraMap K L))) ≃
        ↥(Φ_res.map
          (mapAlongSelfHom (W.reduction 𝒪[K]).toAffine (algebraMap 𝓀[K] 𝓀[L])))),
      ∀ R,
        AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L] ↦ E.toAffine.Point) hred
          (WeierstrassCurve.Affine.Point.reductionHom (valuation L)
            ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf (W⁄L).toAffine).symm R.val)) =
        (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          ((W.reduction 𝒪[K])⁄𝓀[L]).toAffine).symm (eΦL R).val := by
  let f1 : Φ → Φ.map (mapAlongSelfHom W.toAffine (algebraMap K L)) :=
    fun R ↦ ⟨mapAlongSelfHom W.toAffine (algebraMap K L) R.val, ⟨R.val, R.property, rfl⟩⟩
  have hf1_bij : Function.Bijective f1 :=
    ⟨fun R₁ R₂ h ↦ Subtype.ext (mapAlongSelfHom_injective _ _ (congrArg Subtype.val h)),
     by rintro ⟨_, R, hR, rfl⟩; exact ⟨⟨R, hR⟩, rfl⟩⟩
  let e1 := Equiv.ofBijective f1 hf1_bij
  let f2 : Φ_res → Φ_res.map
      (mapAlongSelfHom (W.reduction 𝒪[K]).toAffine (algebraMap 𝓀[K] 𝓀[L])) :=
    fun R ↦ ⟨mapAlongSelfHom (W.reduction 𝒪[K]).toAffine (algebraMap 𝓀[K] 𝓀[L]) R.val,
      ⟨R.val, R.property, rfl⟩⟩
  have hf2_bij : Function.Bijective f2 :=
    ⟨fun R₁ R₂ h ↦ Subtype.ext (mapAlongSelfHom_injective _ _ (congrArg Subtype.val h)),
     by rintro ⟨_, R, hR, rfl⟩; exact ⟨⟨R, hR⟩, rfl⟩⟩
  let e2 := Equiv.ofBijective f2 hf2_bij
  refine ⟨(e1.symm.trans eΦ).trans e2, fun R ↦ ?_⟩
  obtain ⟨R₀, rfl⟩ := e1.surjective R
  have hL : (WeierstrassCurve.Affine.Point.equivBaseChangeSelf (W⁄L).toAffine).symm (e1 R₀).val =
      ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R₀.val).mapAlong
        (algebraMap K L) (algebraMap K L).injective := by
    change (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        (W.toAffine.map (algebraMap K L))).symm
        (mapAlongSelfHom W.toAffine (algebraMap K L) R₀.val) = _
    rw [mapAlongSelfHom_apply, AddEquiv.symm_apply_apply]
  have hR : (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        ((W.reduction 𝒪[K])⁄𝓀[L]).toAffine).symm
          (((e1.symm.trans eΦ).trans e2) (e1 R₀)).val =
      ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        (W.reduction 𝒪[K]).toAffine).symm (eΦ R₀).val).mapAlong
        (algebraMap 𝓀[K] 𝓀[L]) (algebraMap 𝓀[K] 𝓀[L]).injective := by
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    change (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        ((W.reduction 𝒪[K]).toAffine.map (algebraMap 𝓀[K] 𝓀[L]))).symm
        (mapAlongSelfHom (W.reduction 𝒪[K]).toAffine (algebraMap 𝓀[K] 𝓀[L])
          (eΦ R₀).val) = _
    rw [mapAlongSelfHom_apply, AddEquiv.symm_apply_apply]
  rw [hL, hR, reductionHom_mapAlong_eq W hred, heΦ R₀]; rfl

private lemma equation_xCoord_yCoord_of_ne_zero {F : Type*} [Field F]
    {W : WeierstrassCurve.Affine F} {P : W.Point} (hP : P ≠ 0) :
    W.Equation P.xCoord P.yCoord := by
  rcases P with _ | ⟨a, b, hab⟩
  · exact (hP rfl).elim
  · simpa [WeierstrassCurve.Affine.Point.xCoord_some,
      WeierstrassCurve.Affine.Point.yCoord_some] using hab.1

private lemma exists_unramified_five_points_lifting.{u}
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [DecidableEq 𝓀[L]]
    (W : WeierstrassCurve L) [W.IsElliptic]
    [IsMinimal 𝒪[L] W] [(integralModel 𝒪[L] W).IsElliptic]
    [(W.reduction 𝒪[L]).IsElliptic]
    (Φ_res : AddSubgroup ((W.reduction 𝒪[L]).toAffine⁄𝓀[L]).toAffine.Point)
    [Finite Φ_res] :
    ∃ (L' : Type u) (_ : Field L') (_ : ValuativeRel L') (_ : TopologicalSpace L')
      (_ : IsNonarchimedeanLocalField L') (_ : Algebra L L') (_ : ValuativeExtension L L')
      (_ : IsUnramified L L') (_ : DecidableEq L') (_ : DecidableEq 𝓀[L'])
      (_ : (W⁄L').IsElliptic) (_ : IsMinimal 𝒪[L'] (W⁄L'))
      (_ : (integralModel 𝒪[L'] (W⁄L')).IsElliptic)
      (Q_res : Fin 5 → ((W.reduction 𝒪[L])⁄𝓀[L']).toAffine.Point)
      (Q_lift : Fin 5 → (W⁄L').toAffine.Point),
      let V_res : WeierstrassCurve 𝓀[L] :=
        WeierstrassCurve.Affine.veluCurve (W.reduction 𝒪[L]).toAffine Φ_res
      let ψ_Vres :
          Isogeny ((W.reduction 𝒪[L])⁄𝓀[L']).toAffine (V_res⁄𝓀[L']).toAffine :=
        (WeierstrassCurve.Affine.veluIsogeny (W.reduction 𝒪[L]).toAffine Φ_res).map
          (algebraMap 𝓀[L] 𝓀[L'])
      let R_res : Fin 5 → (V_res⁄𝓀[L']).toAffine.Point :=
        fun i ↦ (Hom.ofIsogeny ψ_Vres).pointMap (Q_res i)
      (∀ i, AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L'] ↦ E.toAffine.Point)
        (W.reduction_baseChange 𝒪[L] 𝒪[L'] algebraMap_comp_algebraMap_integerRing)
        (WeierstrassCurve.Affine.Point.reductionHom (valuation L') (Q_lift i)) = Q_res i) ∧
      (∀ i, R_res i ≠ 0) ∧
      (Matrix.of fun i ↦ curveRow (R_res i).xCoord (R_res i).yCoord).det ≠ 0 := by
  let Wres : WeierstrassCurve 𝓀[L] := W.reduction 𝒪[L]
  let V_res : WeierstrassCurve 𝓀[L] := WeierstrassCurve.Affine.veluCurve Wres.toAffine Φ_res
  have hVres_ell : V_res.IsElliptic :=
    WeierstrassCurve.Affine.isElliptic_veluCurve Wres.toAffine Φ_res
  let kbar := AlgebraicClosure 𝓀[L]
  let _ : DecidableEq kbar := Classical.decEq kbar
  let Vres_bar := V_res⁄kbar
  have hVres_bar_ell : Vres_bar.IsElliptic := by
    dsimp only [Vres_bar, WeierstrassCurve.baseChange]; infer_instance
  obtain ⟨R_bar, hR_bar_ne, hM_bar_det⟩ := exists_five_points_det_ne_zero Vres_bar
  let ψ_res_bar : Hom (Wres⁄kbar).toAffine Vres_bar.toAffine :=
    (Hom.ofIsogeny (WeierstrassCurve.Affine.veluIsogeny Wres.toAffine Φ_res)).map
      (algebraMap 𝓀[L] kbar)
  have hψ_res_bar_ne : ψ_res_bar ≠ 0 := fun h ↦
    Hom.ofIsogeny_ne_zero _ ((Hom.map_eq_zero_iff _ _).1 h)
  have hQ_bar_exists : ∀ i : Fin 5, ∃ Q : (Wres⁄kbar).toAffine.Point,
      ψ_res_bar.pointMap Q = R_bar i := fun i ↦
    Hom.pointMap_surjective hψ_res_bar_ne (R_bar i)
  choose Q_bar hQ_bar using hQ_bar_exists
  let coords : Finset kbar :=
    Finset.univ.image (fun i : Fin 5 ↦ (Q_bar i).xCoord) ∪
      Finset.univ.image (fun i : Fin 5 ↦ (Q_bar i).yCoord)
  let k₁ : IntermediateField 𝓀[L] kbar := IntermediateField.adjoin 𝓀[L] (coords : Set kbar)
  have _ : Module.Finite 𝓀[L] k₁ :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
  obtain ⟨L', _, _, _, _, _, _, _, _, _, ⟨ek⟩⟩ :=
    exists_unramified_residueField_equiv (L := L) k₁
  have hWL'_ell : (W⁄L').IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
  have hWL'_min : IsMinimal 𝒪[L'] (W⁄L') := isMinimal_baseChange_of_isUnramified W
  have hW_good : W.HasGoodReduction 𝒪[L] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[L] W).2
      ‹(integralModel 𝒪[L] W).IsElliptic›.isUnit
  have hWL'_good : (W⁄L').HasGoodReduction 𝒪[L'] :=
    (hasGoodReduction_baseChange_iff 𝒪[L] 𝒪[L'] algebraMap_comp_algebraMap_integerRing W).2
      hW_good
  have hWL'_intEll : (integralModel 𝒪[L'] (W⁄L')).IsElliptic :=
    ⟨(hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[L'] (W⁄L')).1 hWL'_good⟩
  have hWL'_red : (W⁄L').reduction 𝒪[L'] = Wres⁄𝓀[L'] :=
    W.reduction_baseChange 𝒪[L] 𝒪[L'] algebraMap_comp_algebraMap_integerRing
  let ιk : 𝓀[L'] →ₐ[𝓀[L]] kbar := k₁.val.comp ek.toAlgHom
  have hιk_comp : ιk.toRingHom.comp (algebraMap 𝓀[L] 𝓀[L']) = algebraMap 𝓀[L] kbar := by
    ext z; exact ιk.commutes z
  have hQ_res_exists : ∀ i : Fin 5, ∃ Q : (Wres⁄𝓀[L']).toAffine.Point,
      WeierstrassCurve.Affine.Point.map ιk Q = Q_bar i := fun i ↦ by
    rcases hQi : Q_bar i with _ | ⟨x, y, hxy⟩
    · exact ⟨0, by simp [← WeierstrassCurve.Affine.Point.zero_def]⟩
    · have hxmem : x ∈ k₁ := IntermediateField.subset_adjoin _ _
        (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image.2
          ⟨i, Finset.mem_univ i, by rw [hQi, WeierstrassCurve.Affine.Point.xCoord_some]⟩)))
      have hymem : y ∈ k₁ := IntermediateField.subset_adjoin _ _
        (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨i, Finset.mem_univ i, by rw [hQi, WeierstrassCurve.Affine.Point.yCoord_some]⟩)))
      let x' : 𝓀[L'] := ek.symm ⟨x, hxmem⟩
      let y' : 𝓀[L'] := ek.symm ⟨y, hymem⟩
      have hx' : ιk x' = x := by simp [ιk, x']
      have hy' : ιk y' = y := by simp [ιk, y']
      have hxy' : (Wres⁄𝓀[L']).toAffine.Nonsingular x' y' := by
        rw [← WeierstrassCurve.Affine.map_nonsingular _ ιk.toRingHom.injective x' y']
        have hbc : (Wres⁄𝓀[L']).toAffine.map ιk.toRingHom = (Wres⁄kbar).toAffine :=
          congrArg WeierstrassCurve.toAffine <| by
            rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
              WeierstrassCurve.map_map, hιk_comp]
        rw [hbc]
        simpa [hx', hy'] using hxy
      refine ⟨.some x' y' hxy', ?_⟩
      simp only [WeierstrassCurve.Affine.Point.map_some, hx', hy']
  choose Q_res hQ_res using hQ_res_exists
  let eWres : ((W⁄L').reduction 𝒪[L']).toAffine.Point ≃+ (Wres⁄𝓀[L']).toAffine.Point :=
    AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L'] ↦ E.toAffine.Point) hWL'_red
  have hQ_lift_exists : ∀ i : Fin 5, ∃ Q : (W⁄L').toAffine.Point,
      eWres (WeierstrassCurve.Affine.Point.reductionHom (valuation L') Q) = Q_res i := fun i ↦ by
    obtain ⟨Q, hQ⟩ := WeierstrassCurve.Affine.Point.reductionHom_surjective (valuation L')
      (W := (W⁄L').toAffine) (eWres.symm (Q_res i))
    exact ⟨Q, by rw [hQ, eWres.apply_symm_apply]⟩
  choose Q_lift hQ_lift using hQ_lift_exists
  let ψ_Vres : Isogeny (Wres⁄𝓀[L']).toAffine (V_res⁄𝓀[L']).toAffine :=
    (WeierstrassCurve.Affine.veluIsogeny Wres.toAffine Φ_res).map (algebraMap 𝓀[L] 𝓀[L'])
  let R_res : Fin 5 → (V_res⁄𝓀[L']).toAffine.Point := fun i ↦
    (Hom.ofIsogeny ψ_Vres).pointMap (Q_res i)
  have hR_res_map : ∀ i, WeierstrassCurve.Affine.Point.map ιk (R_res i) = R_bar i := fun i ↦ by
    have hpm := Hom.pointMap_map_algebraMap_map
      (Hom.ofIsogeny (WeierstrassCurve.Affine.veluIsogeny Wres.toAffine Φ_res)) ιk (Q_res i)
    have hψ : Hom.ofIsogeny ψ_Vres =
        (Hom.ofIsogeny (WeierstrassCurve.Affine.veluIsogeny Wres.toAffine Φ_res)).map
          (algebraMap 𝓀[L] 𝓀[L']) :=
      (Hom.ofIsogeny_map _ _).symm
    dsimp only [R_res]
    rw [hψ, ← hQ_bar i, ← hQ_res i]
    exact hpm.symm
  have hR_res_ne : ∀ i, R_res i ≠ 0 := fun i h0 ↦ hR_bar_ne i <| by
    rw [← hR_res_map i, h0, map_zero]
  have hM_res_det :
      (Matrix.of fun i ↦ curveRow (R_res i).xCoord (R_res i).yCoord).det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg ιk.toRingHom h0
    rw [map_zero, RingHom.map_det] at h1
    change ((Matrix.of fun i ↦ curveRow (R_res i).xCoord (R_res i).yCoord).map
      ιk.toRingHom).det = 0 at h1
    have hmat : (Matrix.of fun i ↦ curveRow (R_res i).xCoord (R_res i).yCoord).map ιk.toRingHom =
        Matrix.of fun i ↦ curveRow (R_bar i).xCoord (R_bar i).yCoord := by
      ext i j
      have hx : ιk (R_res i).xCoord = (R_bar i).xCoord := by
        rw [← hR_res_map i]; cases R_res i <;> simp
      have hy : ιk (R_res i).yCoord = (R_bar i).yCoord := by
        rw [← hR_res_map i]; cases R_res i <;> simp
      simp only [Matrix.map_apply, Matrix.of_apply, curveRow_map]
      change curveRow (ιk (R_res i).xCoord) (ιk (R_res i).yCoord) j = _
      rw [hx, hy]
    rw [hmat] at h1
    exact hM_bar_det h1
  exact ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hWL'_ell, hWL'_min, hWL'_intEll,
    Q_res, Q_lift, hQ_lift, hR_res_ne, hM_res_det⟩

/-- Stage 2: Given a good-reduction curve `W / L` and a prime-to-`p` finite `N`-torsion subgroup
`Φ` with Vélu quotient `V = veluCurve W Φ` and isomorphism `D • V = W`, construct an unramified
extension `L' / L` and an integral variable change `D_int : VariableChange 𝒪[L']` lifting `D`
whose reduction identifies `(veluCurve Wres Φ_res)⁄𝓀[L']` with
`(W.reduction 𝒪[L])⁄𝓀[L']`. -/
private theorem exists_reduced_velu_model.{u}
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [DecidableEq L] [DecidableEq 𝓀[L]]
    (W : WeierstrassCurve L) [W.IsElliptic]
    [IsMinimal 𝒪[L] W] [(integralModel 𝒪[L] W).IsElliptic]
    [(W.reduction 𝒪[L]).IsElliptic]
    {N : ℕ} (hNL : (N : 𝓀[L]) ≠ 0)
    (Φ : AddSubgroup (W.toAffine⁄L).toAffine.Point) [Finite Φ]
    (hΦ_tor : ∀ R : Φ, N • R.val = 0)
    (D : VariableChange L)
    (hD : D • WeierstrassCurve.Affine.veluCurve W.toAffine Φ = W.toAffine) :
    ∃ (L' : Type u) (_ : Field L') (_ : ValuativeRel L') (_ : TopologicalSpace L')
      (_ : IsNonarchimedeanLocalField L') (_ : Algebra L L') (_ : ValuativeExtension L L')
      (_ : IsUnramified L L') (_ : DecidableEq L') (_ : DecidableEq 𝓀[L'])
      (_ : (W⁄L').IsElliptic) (_ : IsMinimal 𝒪[L'] (W⁄L'))
      (_ : (integralModel 𝒪[L'] (W⁄L')).IsElliptic)
      (Φ_res : AddSubgroup ((W.reduction 𝒪[L]).toAffine⁄𝓀[L]).toAffine.Point)
      (_ : Finite Φ_res) (D_int : VariableChange 𝒪[L'])
      (eΦ' : ↥(Φ.map (mapAlongSelfHom W.toAffine (algebraMap L L'))) ≃
        ↥(Φ_res.map
          (mapAlongSelfHom (W.reduction 𝒪[L]).toAffine (algebraMap 𝓀[L] 𝓀[L'])))),
      (∀ R : Φ_res, N • R.val = 0) ∧
      D_int.baseChange L' = D.baseChange L' ∧
      (D_int.map (residue 𝒪[L'])) •
        ((WeierstrassCurve.Affine.veluCurve
          (W.reduction 𝒪[L]).toAffine Φ_res)⁄𝓀[L']).toAffine =
        ((W⁄L').reduction 𝒪[L']).toAffine ∧
      (∀ R,
        AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L'] ↦ E.toAffine.Point)
          (W.reduction_baseChange 𝒪[L] 𝒪[L'] algebraMap_comp_algebraMap_integerRing)
          (WeierstrassCurve.Affine.Point.reductionHom (valuation L')
            ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf
              (W⁄L').toAffine).symm R.val)) =
        (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          ((W.reduction 𝒪[L])⁄𝓀[L']).toAffine).symm (eΦ' R).val) := by
  let V : WeierstrassCurve L := WeierstrassCurve.Affine.veluCurve W.toAffine Φ
  have hV_ell : V.IsElliptic := WeierstrassCurve.Affine.isElliptic_veluCurve W.toAffine Φ
  let Wres : WeierstrassCurve 𝓀[L] := W.reduction 𝒪[L]
  let redL : W.toAffine.Point →+ Wres.toAffine.Point :=
    WeierstrassCurve.Affine.Point.reductionHom (valuation L)
  let redSelf : (W.toAffine⁄L).toAffine.Point →+ (Wres.toAffine⁄𝓀[L]).toAffine.Point :=
    (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).toAddMonoidHom.comp
      (redL.comp (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm.toAddMonoidHom)
  let Φ_res : AddSubgroup (Wres.toAffine⁄𝓀[L]).toAffine.Point := Φ.map redSelf
  have hΦ_res_fin : Finite Φ_res := Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp (inferInstance : Finite Φ)).image redSelf)
  have hΦ_res_tor : ∀ R : Φ_res, N • R.val = 0 := by
    rintro ⟨_, R, hR, rfl⟩
    rw [← map_nsmul, hΦ_tor ⟨R, hR⟩, map_zero]
  let V_res : WeierstrassCurve 𝓀[L] := WeierstrassCurve.Affine.veluCurve Wres.toAffine Φ_res
  have hVres_ell : V_res.IsElliptic :=
    WeierstrassCurve.Affine.isElliptic_veluCurve Wres.toAffine Φ_res
  obtain ⟨L', _, _, _, _, _, _, _, _, _, hWL'_ell, hWL'_min, hWL'_intEll,
      Q_res, Q_lift, hQ_lift, hR_res_ne, hM_res_det⟩ :=
    exists_unramified_five_points_lifting W Φ_res
  have hWL'_red : (W⁄L').reduction 𝒪[L'] = Wres⁄𝓀[L'] :=
    W.reduction_baseChange 𝒪[L] 𝒪[L'] algebraMap_comp_algebraMap_integerRing
  let ψ_V : Isogeny (W⁄L').toAffine (V⁄L').toAffine :=
    (WeierstrassCurve.Affine.veluIsogeny W.toAffine Φ).map (algebraMap L L')
  let ψ_Vres : Isogeny (Wres⁄𝓀[L']).toAffine (V_res⁄𝓀[L']).toAffine :=
    (WeierstrassCurve.Affine.veluIsogeny Wres.toAffine Φ_res).map (algebraMap 𝓀[L] 𝓀[L'])
  let R_res : Fin 5 → (V_res⁄𝓀[L']).toAffine.Point :=
    fun i ↦ (Hom.ofIsogeny ψ_Vres).pointMap (Q_res i)
  let Φ' : AddSubgroup ((W⁄L').toAffine⁄L').toAffine.Point :=
    Φ.map (mapAlongSelfHom W.toAffine (algebraMap L L'))
  have _ : Finite Φ' := Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp (inferInstance : Finite Φ)).image _)
  let Φ_res' : AddSubgroup ((Wres⁄𝓀[L']).toAffine⁄𝓀[L']).toAffine.Point :=
    Φ_res.map (mapAlongSelfHom Wres.toAffine (algebraMap 𝓀[L] 𝓀[L']))
  have _ : Finite Φ_res' := Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp hΦ_res_fin).image _)
  have hψV_XY :
      ψ_V.fieldPullback (V⁄L').toAffine.genericX = (W⁄L').toAffine.veluX Φ' ∧
      ψ_V.fieldPullback (V⁄L').toAffine.genericY = (W⁄L').toAffine.veluY Φ' :=
    fieldPullback_map_veluX_veluY (algebraMap L L') W.toAffine V.toAffine Φ _
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericX _ _)
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericY _ _)
  have hψVres_XY :
      ψ_Vres.fieldPullback (V_res⁄𝓀[L']).toAffine.genericX =
        (Wres⁄𝓀[L']).toAffine.veluX Φ_res' ∧
      ψ_Vres.fieldPullback (V_res⁄𝓀[L']).toAffine.genericY =
        (Wres⁄𝓀[L']).toAffine.veluY Φ_res' :=
    fieldPullback_map_veluX_veluY (algebraMap 𝓀[L] 𝓀[L'])
      Wres.toAffine V_res.toAffine Φ_res _
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericX _ _)
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericY _ _)
  let eΦ_L : Φ ≃ Φ_res := Equiv.ofBijective
    (fun R : Φ ↦ (⟨redSelf R.val, ⟨R.val, R.property, rfl⟩⟩ : Φ_res))
    ⟨fun R₁ R₂ h ↦ by
      have h1 := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).injective
        (congrArg Subtype.val h)
      have h2 := reductionHom_inj_on_torsion W hNL
        (by rw [← map_nsmul, hΦ_tor R₁, map_zero])
        (by rw [← map_nsmul, hΦ_tor R₂, map_zero]) h1
      exact Subtype.ext
        ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm.injective h2),
     by rintro ⟨_, R, hR, rfl⟩; exact ⟨⟨R, hR⟩, rfl⟩⟩
  have heΦ_L : ∀ R : Φ,
      WeierstrassCurve.Affine.Point.reductionHom (valuation L)
        ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R.val) =
      (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).symm (eΦ_L R).val :=
    fun R ↦ (AddEquiv.symm_apply_apply _ _).symm
  obtain ⟨eΦ', heΦ'⟩ := exists_velu_ker_equiv_baseChange W hWL'_red Φ Φ_res eΦ_L heΦ_L
  have h5_exists : ∀ i : Fin 5, ∃ xV yV : 𝒪[L'],
      (Hom.ofIsogeny ψ_V).pointMap (Q_lift i) ≠ 0 ∧
      algebraMap 𝒪[L'] L' xV = ((Hom.ofIsogeny ψ_V).pointMap (Q_lift i)).xCoord ∧
      algebraMap 𝒪[L'] L' yV = ((Hom.ofIsogeny ψ_V).pointMap (Q_lift i)).yCoord ∧
      residue 𝒪[L'] xV = (R_res i).xCoord ∧
      residue 𝒪[L'] yV = (R_res i).yCoord := fun i ↦ by
    have hQres_not : WeierstrassCurve.Affine.Point.equivBaseChangeSelf (Wres⁄𝓀[L']).toAffine
        (AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[L'] ↦ E.toAffine.Point) hWL'_red
          (WeierstrassCurve.Affine.Point.reductionHom (valuation L') (Q_lift i))) ∉
        Φ_res' := by
      rw [hQ_lift i, ← pointMap_velu_eq_zero_iff Φ_res' ψ_Vres hψVres_XY.1 (Q_res i)]
      exact hR_res_ne i
    obtain ⟨xV, yV, hne, -, hx, hy, hrx, hry⟩ := velu_pointMap_reduction hWL'_red Φ' Φ_res'
      eΦ' heΦ' ψ_V hψV_XY.1 hψV_XY.2 ψ_Vres hψVres_XY.1 hψVres_XY.2 (Q_lift i) hQres_not
    rw [hQ_lift i] at hrx hry
    exact ⟨xV, yV, hne, hx, hy, hrx, hry⟩
  choose x_int y_int h5_spec using h5_exists
  have hV_eq : ∀ i, (V⁄L').toAffine.Equation (algebraMap 𝒪[L'] L' (x_int i))
      (algebraMap 𝒪[L'] L' (y_int i)) := fun i ↦ by
    rw [(h5_spec i).2.1, (h5_spec i).2.2.1]
    exact equation_xCoord_yCoord_of_ne_zero (h5_spec i).1
  have hVres_eq : ∀ i, (V_res⁄𝓀[L']).toAffine.Equation (residue 𝒪[L'] (x_int i))
      (residue 𝒪[L'] (y_int i)) := fun i ↦ by
    rw [(h5_spec i).2.2.2.1, (h5_spec i).2.2.2.2]
    exact equation_xCoord_yCoord_of_ne_zero (hR_res_ne i)
  have hdet_int : (Matrix.of fun i ↦
      curveRow (residue 𝒪[L'] (x_int i)) (residue 𝒪[L'] (y_int i))).det ≠ 0 := by
    have : (Matrix.of fun i ↦
          curveRow (residue 𝒪[L'] (x_int i)) (residue 𝒪[L'] (y_int i))) =
        Matrix.of fun i ↦ curveRow (R_res i).xCoord (R_res i).yCoord := by
      ext i j; simp [(h5_spec i).2.2.2.1, (h5_spec i).2.2.2.2]
    rwa [this]
  obtain ⟨V_int, hV_int_base, hV_int_red⟩ :=
    exists_integralModel_of_five_points (V⁄L') (V_res⁄𝓀[L']) x_int y_int
      hV_eq hVres_eq hdet_int
  have _ : IsIntegral 𝒪[L'] (V⁄L') := ⟨V_int, hV_int_base.symm⟩
  have hV_im : integralModel 𝒪[L'] (V⁄L') = V_int :=
    integralModel_eq_of_baseChange_eq hV_int_base
  have hV_int_unitΔ : IsUnit V_int.Δ := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← map_Δ, hV_int_red]
    have : (V_res⁄𝓀[L']).IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
    exact this.isUnit.ne_zero
  have hV_good : (V⁄L').HasGoodReduction 𝒪[L'] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[L'] (V⁄L')).2 (by rwa [hV_im])
  have _ : IsMinimal 𝒪[L'] (V⁄L') := hV_good.toIsMinimal
  have hV'_ell : (V⁄L').IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
  let D' : VariableChange L' := D.baseChange L'
  have hD' : D' • (V⁄L') = W⁄L' := by
    rw [show D' = D.map (algebraMap L L') from rfl, WeierstrassCurve.baseChange,
      WeierstrassCurve.baseChange, map_variableChange]
    exact congrArg (WeierstrassCurve.map · (algebraMap L L')) hD
  obtain ⟨D_int, hD_int_base, hD_int_smul⟩ :=
    VariableChange.exists_baseChange_eq_and_smul_integralModel_eq_of_isMinimal_smul 𝒪[L'] D' hD'
  have hD_res : (D_int.map (residue 𝒪[L'])) • (V_res⁄𝓀[L']).toAffine =
      ((W⁄L').reduction 𝒪[L']).toAffine := by
    have h1 := congrArg (WeierstrassCurve.map · (residue 𝒪[L'])) hD_int_smul
    rw [← map_variableChange, hV_im, hV_int_red] at h1
    exact congrArg WeierstrassCurve.toAffine h1
  exact ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hWL'_ell, hWL'_min, hWL'_intEll,
    Φ_res, hΦ_res_fin, D_int, eΦ', hΦ_res_tor, hD_int_base, hD_res, heΦ'⟩

private lemma reductionHom_comm_velu_variableChange
    {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [DecidableEq M] [DecidableEq 𝓀[M]]
    {W V : WeierstrassCurve M} [W.IsElliptic] [V.IsElliptic]
    [IsMinimal 𝒪[M] W] [(integralModel 𝒪[M] W).IsElliptic]
    {Wres Vres : WeierstrassCurve 𝓀[M]} [Wres.IsElliptic] [Vres.IsElliptic]
    (hred : W.reduction 𝒪[M] = Wres)
    (Φ : AddSubgroup (W.toAffine⁄M).toAffine.Point) [Finite Φ]
    (Φ_res : AddSubgroup (Wres.toAffine⁄𝓀[M]).toAffine.Point) [Finite Φ_res]
    (eΦ : Φ ≃ Φ_res)
    (heΦ : ∀ R : Φ,
      AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[M] ↦ E.toAffine.Point) hred
        (WeierstrassCurve.Affine.Point.reductionHom (valuation M)
          ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R.val)) =
      (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine).symm (eΦ R).val)
    (ψ_V : Isogeny W.toAffine V.toAffine)
    (hψV_X : ψ_V.fieldPullback V.toAffine.genericX = W.toAffine.veluX Φ)
    (hψV_Y : ψ_V.fieldPullback V.toAffine.genericY = W.toAffine.veluY Φ)
    (ψ_Vres : Isogeny Wres.toAffine Vres.toAffine)
    (hψVres_X : ψ_Vres.fieldPullback Vres.toAffine.genericX = Wres.toAffine.veluX Φ_res)
    (hψVres_Y : ψ_Vres.fieldPullback Vres.toAffine.genericY = Wres.toAffine.veluY Φ_res)
    (D_int : VariableChange 𝒪[M])
    (hD : D_int.baseChange M • V.toAffine = W.toAffine)
    (hD_res : (D_int.map (residue 𝒪[M])) • Vres.toAffine = Wres.toAffine)
    (Q : W.toAffine.Point)
    (hQbar_not : WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wres.toAffine
      (AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[M] ↦ E.toAffine.Point) hred
        (WeierstrassCurve.Affine.Point.reductionHom (valuation M) Q)) ∉ Φ_res) :
    let eW : (W.reduction 𝒪[M]).toAffine.Point ≃+ Wres.toAffine.Point :=
      AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[M] ↦ E.toAffine.Point) hred
    let redM : W.toAffine.Point →+ Wres.toAffine.Point :=
      eW.toAddMonoidHom.comp (WeierstrassCurve.Affine.Point.reductionHom (valuation M))
    let φ : Hom W.toAffine W.toAffine :=
      (Hom.ofIsogeny (Isogeny.variableChangeIsogeny (D_int.baseChange M) hD)).comp
        (Hom.ofIsogeny ψ_V)
    let φ_res : Hom Wres.toAffine Wres.toAffine :=
      (Hom.ofIsogeny (Isogeny.variableChangeIsogeny (D_int.map (residue 𝒪[M])) hD_res)).comp
        (Hom.ofIsogeny ψ_Vres)
    redM (φ.pointMap Q) = φ_res.pointMap (redM Q) := by
  intro eW redM φ φ_res
  let DM : VariableChange M := D_int.baseChange M
  let D_resM : VariableChange 𝓀[M] := D_int.map (residue 𝒪[M])
  obtain ⟨xV_int, yV_int, hVQ_ne, hVQbar_ne, hxV_val, hyV_val, hxV_res, hyV_res⟩ :=
    velu_pointMap_reduction hred Φ Φ_res eΦ heΦ ψ_V hψV_X hψV_Y ψ_Vres hψVres_X hψVres_Y
      Q hQbar_not
  rcases hPV : (Hom.ofIsogeny ψ_V).pointMap Q with _ | ⟨xV, yV, hPV_ns⟩
  · exact (hVQ_ne hPV).elim
  · rcases hPVbar : (Hom.ofIsogeny ψ_Vres).pointMap (redM Q) with _ | ⟨xVb, yVb, hPVb_ns⟩
    · exact (hVQbar_ne hPVbar).elim
    · rw [hPV, WeierstrassCurve.Affine.Point.xCoord_some] at hxV_val
      rw [hPV, WeierstrassCurve.Affine.Point.yCoord_some] at hyV_val
      change residue 𝒪[M] xV_int = ((Hom.ofIsogeny ψ_Vres).pointMap (redM Q)).xCoord at hxV_res
      change residue 𝒪[M] yV_int = ((Hom.ofIsogeny ψ_Vres).pointMap (redM Q)).yCoord at hyV_res
      rw [hPVbar, WeierstrassCurve.Affine.Point.xCoord_some] at hxV_res
      rw [hPVbar, WeierstrassCurve.Affine.Point.yCoord_some] at hyV_res
      obtain ⟨hφQ_ne, hφQ_x, hφQ_y⟩ := pointMap_variableChangeIsogeny_some DM hD hPV_ns
      obtain ⟨hφQb_ne, hφQb_x, hφQb_y⟩ :=
        pointMap_variableChangeIsogeny_some D_resM hD_res hPVb_ns
      let x'_int : 𝒪[M] := (D_int⁻¹.u : 𝒪[M]) ^ 2 * xV_int + D_int⁻¹.r
      let y'_int : 𝒪[M] := (D_int⁻¹.u : 𝒪[M]) ^ 3 * yV_int +
        (D_int⁻¹.u : 𝒪[M]) ^ 2 * D_int⁻¹.s * xV_int + D_int⁻¹.t
      have hinv_base : D_int⁻¹.baseChange M = DM⁻¹ :=
        map_inv (VariableChange.mapHom (algebraMap 𝒪[M] M)) D_int
      have hinv_res : D_int⁻¹.map (residue 𝒪[M]) = D_resM⁻¹ :=
        map_inv (VariableChange.mapHom (residue 𝒪[M])) D_int
      have hu_base : (DM⁻¹.u : M) = algebraMap 𝒪[M] M (D_int⁻¹.u : 𝒪[M]) := by
        rw [← hinv_base]; rfl
      have hr_base : DM⁻¹.r = algebraMap 𝒪[M] M D_int⁻¹.r := by rw [← hinv_base]; rfl
      have hs_base : DM⁻¹.s = algebraMap 𝒪[M] M D_int⁻¹.s := by rw [← hinv_base]; rfl
      have ht_base : DM⁻¹.t = algebraMap 𝒪[M] M D_int⁻¹.t := by rw [← hinv_base]; rfl
      have hu_res : (D_resM⁻¹.u : 𝓀[M]) = residue 𝒪[M] (D_int⁻¹.u : 𝒪[M]) := by
        rw [← hinv_res]; rfl
      have hr_res : D_resM⁻¹.r = residue 𝒪[M] D_int⁻¹.r := by rw [← hinv_res]; rfl
      have hs_res : D_resM⁻¹.s = residue 𝒪[M] D_int⁻¹.s := by rw [← hinv_res]; rfl
      have ht_res : D_resM⁻¹.t = residue 𝒪[M] D_int⁻¹.t := by rw [← hinv_res]; rfl
      have hx'_val : algebraMap 𝒪[M] M x'_int = (φ.pointMap Q).xCoord := by
        rw [show φ = _ from rfl, Hom.comp_pointMap, hPV, hφQ_x, hu_base, hr_base]
        simp only [x'_int, map_add, map_mul, map_pow, hxV_val]
      have hy'_val : algebraMap 𝒪[M] M y'_int = (φ.pointMap Q).yCoord := by
        rw [show φ = _ from rfl, Hom.comp_pointMap, hPV, hφQ_y, hu_base, hs_base, ht_base]
        simp only [y'_int, map_add, map_mul, map_pow, hxV_val, hyV_val]
      have hx'_res : residue 𝒪[M] x'_int = (φ_res.pointMap (redM Q)).xCoord := by
        rw [show φ_res = _ from rfl, Hom.comp_pointMap, hPVbar, hφQb_x, hu_res, hr_res]
        simp only [x'_int, map_add, map_mul, map_pow, hxV_res]
      have hy'_res : residue 𝒪[M] y'_int = (φ_res.pointMap (redM Q)).yCoord := by
        rw [show φ_res = _ from rfl, Hom.comp_pointMap, hPVbar, hφQb_y, hu_res, hs_res, ht_res]
        simp only [y'_int, map_add, map_mul, map_pow, hxV_res, hyV_res]
      have hφQ_ne' : φ.pointMap Q ≠ 0 := by
        rw [show φ = _ from rfl, Hom.comp_pointMap, hPV]; exact hφQ_ne
      have hφQb_ne' : φ_res.pointMap (redM Q) ≠ 0 := by
        rw [show φ_res = _ from rfl, Hom.comp_pointMap, hPVbar]; exact hφQb_ne
      have hred_φQ_ne :
          WeierstrassCurve.Affine.Point.reductionHom (valuation M) (φ.pointMap Q) ≠ 0 := by
        intro h0
        rcases (WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff (valuation M) _).1 h0
          with h1 | h1
        · exact hφQ_ne' h1
        · rw [← hx'_val] at h1
          exact h1.not_ge ((Valuation.mem_integer_iff (valuation M) _).1 x'_int.property)
      have hred_coords := (reductionHom_coords_of_ne_zero hred_φQ_ne).2.2.2
        (by rw [← hx'_val]; exact x'_int.property) (by rw [← hy'_val]; exact y'_int.property)
      rcases hLHS : redM (φ.pointMap Q) with _ | ⟨x₁, y₁, h₁⟩
      · rw [← WeierstrassCurve.Affine.Point.zero_def] at hLHS
        dsimp only [redM, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hLHS
        exact (hred_φQ_ne (eW.injective (hLHS.trans (map_zero eW).symm))).elim
      · rcases hRHS : φ_res.pointMap (redM Q) with _ | ⟨x₂, y₂, h₂⟩
        · exact (hφQb_ne' hRHS).elim
        · have hx12 : x₁ = x₂ := by
            have hl : x₁ = residue 𝒪[M] x'_int := by
              have h1 := congrArg WeierstrassCurve.Affine.Point.xCoord hLHS
              rw [WeierstrassCurve.Affine.Point.xCoord_some] at h1
              have h2 : (redM (φ.pointMap Q)).xCoord =
                  (WeierstrassCurve.Affine.Point.reductionHom (valuation M)
                    (φ.pointMap Q)).xCoord :=
                xCoord_cast_eq hred _
              rw [← h1, h2, ← hred_coords.1]
              exact congrArg (residue 𝒪[M]) (Subtype.ext hx'_val.symm)
            rw [hl, hx'_res, hRHS, WeierstrassCurve.Affine.Point.xCoord_some]
          have hy12 : y₁ = y₂ := by
            have hl : y₁ = residue 𝒪[M] y'_int := by
              have h1 := congrArg WeierstrassCurve.Affine.Point.yCoord hLHS
              rw [WeierstrassCurve.Affine.Point.yCoord_some] at h1
              have h2 : (redM (φ.pointMap Q)).yCoord =
                  (WeierstrassCurve.Affine.Point.reductionHom (valuation M)
                    (φ.pointMap Q)).yCoord :=
                yCoord_cast_eq hred _
              rw [← h1, h2, ← hred_coords.2]
              exact congrArg (residue 𝒪[M]) (Subtype.ext hy'_val.symm)
            rw [hl, hy'_res, hRHS, WeierstrassCurve.Affine.Point.yCoord_some]
          subst hx12; subst hy12; rfl

private theorem torsion_card_contradiction.{u}
    {K' M : Type u} [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K'] [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [Algebra K' M]
    [Algebra 𝓀[K'] 𝓀[M]] [Algebra.IsAlgebraic 𝓀[K'] 𝓀[M]]
    [DecidableEq M] [DecidableEq 𝓀[M]]
    [DecidableEq (AlgebraicClosure 𝓀[K'])]
    (W : WeierstrassCurve K') [IsMinimal 𝒪[K'] W]
    [(W.reduction 𝒪[K']).IsElliptic] [(W⁄M).IsElliptic]
    [IsMinimal 𝒪[M] (W⁄M)] [(integralModel 𝒪[M] (W⁄M)).IsElliptic]
    (hWM_red : (W⁄M).reduction 𝒪[M] = (W.reduction 𝒪[K'])⁄𝓀[M])
    {ℓ : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓM : (ℓ : 𝓀[M]) ≠ 0)
    (hcard_M : Nat.card (AddSubgroup.torsionBy (W⁄M).toAffine.Point ℓ) = ℓ ^ 2)
    (φ_res : Hom (W.reduction 𝒪[K']).toAffine (W.reduction 𝒪[K']).toAffine)
    {b c : ℤ}
    (hfin : {P : ((W.reduction 𝒪[K']).toAffine.map
        (algebraMap 𝓀[K'] (AlgebraicClosure 𝓀[K']))).Point |
      ((φ_res.map (algebraMap 𝓀[K'] (AlgebraicClosure 𝓀[K']))) ^ 2 -
        b • (φ_res.map (algebraMap 𝓀[K'] (AlgebraicClosure 𝓀[K']))) + c • 1).pointMap P =
        (0 : Hom _ _).pointMap P}.Finite)
    (N : ℕ) (hℓ_gt : hfin.toFinset.card + ringChar 𝓀[K'] + N + 1 ≤ ℓ)
    (hkill_M : ∀ Q : (W⁄M).toAffine.Point, ℓ • Q = 0 →
      ((φ_res.map (algebraMap 𝓀[K'] 𝓀[M])) ^ 2 -
        b • (φ_res.map (algebraMap 𝓀[K'] 𝓀[M])) + c • 1).pointMap
        ((AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[M] ↦ E.toAffine.Point)
          hWM_red).toAddMonoidHom.comp
          (WeierstrassCurve.Affine.Point.reductionHom (valuation M)) Q) = 0) :
    False := by
  have _ : ((W⁄M).reduction 𝒪[M]).IsElliptic := hWM_red.symm ▸ inferInstance
  let kbar := AlgebraicClosure 𝓀[K']
  let eWM : ((W⁄M).reduction 𝒪[M]).toAffine.Point ≃+
      ((W.reduction 𝒪[K'])⁄𝓀[M]).toAffine.Point :=
    AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[M] ↦ E.toAffine.Point) hWM_red
  let redM : (W⁄M).toAffine.Point →+ ((W.reduction 𝒪[K'])⁄𝓀[M]).toAffine.Point :=
    eWM.toAddMonoidHom.comp (WeierstrassCurve.Affine.Point.reductionHom (valuation M))
  let ιM : 𝓀[M] →ₐ[𝓀[K']] kbar := IsAlgClosed.lift
  let fpt : AddSubgroup.torsionBy (W⁄M).toAffine.Point ℓ →
      ((W.reduction 𝒪[K']).toAffine.map (algebraMap 𝓀[K'] kbar)).Point :=
    fun Q ↦ WeierstrassCurve.Affine.Point.map ιM (redM Q.val)
  have hfpt_inj : Function.Injective fpt := fun Q₁ Q₂ h ↦ Subtype.ext <|
    reductionHom_inj_on_torsion (W⁄M) hℓM ((AddSubgroup.torsionBy.nsmul_iff).1 Q₁.property)
      ((AddSubgroup.torsionBy.nsmul_iff).1 Q₂.property)
      (eWM.injective (WeierstrassCurve.Affine.Point.map_injective ιM h))
  have hfpt_mem : ∀ Q, fpt Q ∈ {P |
      ((φ_res.map (algebraMap 𝓀[K'] kbar)) ^ 2 -
        b • (φ_res.map (algebraMap 𝓀[K'] kbar)) + c • 1).pointMap P =
        (0 : Hom _ _).pointMap P} := fun Q ↦ by
    simp only [Set.mem_ofPred_eq, Hom.zero_pointMap]
    have hpm := Hom.pointMap_map_algebraMap_map (φ_res ^ 2 - b • φ_res + c • 1) ιM (redM Q.val)
    dsimp only [fpt]
    rw [← map_quadratic_eq (algebraMap 𝓀[K'] kbar) φ_res b c, hpm,
      map_quadratic_eq (algebraMap 𝓀[K'] 𝓀[M]) φ_res b c,
      hkill_M Q.val ((AddSubgroup.torsionBy.nsmul_iff).1 Q.property)]
    rfl
  have hfin_tor : Finite (AddSubgroup.torsionBy (W⁄M).toAffine.Point ℓ) :=
    Nat.finite_of_card_ne_zero (by
      rw [hcard_M]
      exact pow_ne_zero 2 hℓ_prime.ne_zero)
  let _ := Fintype.ofFinite (AddSubgroup.torsionBy (W⁄M).toAffine.Point ℓ)
  let _ : DecidableEq ((W.reduction 𝒪[K']).toAffine.map (algebraMap 𝓀[K'] kbar)).Point :=
    Classical.decEq _
  have hcard_le : ℓ ^ 2 ≤ hfin.toFinset.card := by
    rw [← hcard_M, Nat.card_eq_fintype_card]
    calc Fintype.card (AddSubgroup.torsionBy (W⁄M).toAffine.Point ℓ)
        = (Finset.univ.image fpt).card := (Finset.card_image_of_injective _ hfpt_inj).symm
      _ ≤ hfin.toFinset.card := Finset.card_le_card fun P hP ↦ by
          obtain ⟨Q, -, rfl⟩ := Finset.mem_image.1 hP
          exact hfin.mem_toFinset.2 (hfpt_mem Q)
  have hℓ2 : 2 ≤ ℓ := hℓ_prime.two_le
  nlinarith

/-- Stage 3: Prime-to-`(p N)` torsion rigidity over an abstract local field `K'` shows that the
reduced composite `φ_res = variableChangeIsogeny D_res ∘ ψ_Vres` satisfies the same quadratic
equation `φ_res ^ 2 - b • φ_res + c • 1 = 0` as `φ = variableChangeIsogeny D ∘ ψ_V`. -/
private theorem quadratic_relation_of_reduced_velu.{u}
    {K' : Type u} [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K'] [DecidableEq K'] [DecidableEq 𝓀[K']]
    (W V : WeierstrassCurve K') [W.IsElliptic] [V.IsElliptic]
    [IsMinimal 𝒪[K'] W] [(integralModel 𝒪[K'] W).IsElliptic]
    [(W.reduction 𝒪[K']).IsElliptic]
    (V_res : WeierstrassCurve 𝓀[K']) [V_res.IsElliptic]
    (Φ : AddSubgroup (W.toAffine⁄K').toAffine.Point) [Finite Φ]
    (Φ_res : AddSubgroup ((W.reduction 𝒪[K']).toAffine⁄𝓀[K']).toAffine.Point)
    [Finite Φ_res]
    (eΦ : Φ ≃ Φ_res)
    (heΦ : ∀ R : Φ,
      WeierstrassCurve.Affine.Point.reductionHom (valuation K')
        ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine).symm R.val) =
      (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        (W.reduction 𝒪[K']).toAffine).symm (eΦ R).val)
    {N : ℕ} (hN_pos : 0 < N) (hΦ_res_tor : ∀ R : Φ_res, N • R.val = 0)
    (ψ_V : Isogeny W.toAffine V.toAffine)
    (hψV_X : ψ_V.fieldPullback V.toAffine.genericX = W.toAffine.veluX Φ)
    (hψV_Y : ψ_V.fieldPullback V.toAffine.genericY = W.toAffine.veluY Φ)
    (ψ_Vres : Isogeny (W.reduction 𝒪[K']).toAffine V_res.toAffine)
    (hψVres_X : ψ_Vres.fieldPullback V_res.toAffine.genericX =
      (W.reduction 𝒪[K']).toAffine.veluX Φ_res)
    (hψVres_Y : ψ_Vres.fieldPullback V_res.toAffine.genericY =
      (W.reduction 𝒪[K']).toAffine.veluY Φ_res)
    (D_int : VariableChange 𝒪[K'])
    (hD : D_int.baseChange K' • V.toAffine = W.toAffine)
    (hD_res : (D_int.map (residue 𝒪[K'])) • V_res.toAffine = (W.reduction 𝒪[K']).toAffine)
    {b c : ℤ}
    (hφ_rel :
      let φ : Hom W.toAffine W.toAffine :=
        (Hom.ofIsogeny (Isogeny.variableChangeIsogeny (D_int.baseChange K') hD)).comp
          (Hom.ofIsogeny ψ_V)
      φ ^ 2 - b • φ + c • 1 = 0) :
    let φ_res : Hom (W.reduction 𝒪[K']).toAffine (W.reduction 𝒪[K']).toAffine :=
      (Hom.ofIsogeny (Isogeny.variableChangeIsogeny (D_int.map (residue 𝒪[K'])) hD_res)).comp
        (Hom.ofIsogeny ψ_Vres)
    φ_res ^ 2 - b • φ_res + c • 1 = 0 := by
  intro φ_res
  let φ : Hom W.toAffine W.toAffine :=
    (Hom.ofIsogeny (Isogeny.variableChangeIsogeny (D_int.baseChange K') hD)).comp
      (Hom.ofIsogeny ψ_V)
  have hW_good : W.HasGoodReduction 𝒪[K'] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[K'] W).2
      ‹(integralModel 𝒪[K'] W).IsElliptic›.isUnit
  let kbar := AlgebraicClosure 𝓀[K']
  let _ : DecidableEq kbar := Classical.decEq kbar
  let φ_bar := φ_res.map (algebraMap 𝓀[K'] kbar)
  suffices hbar : φ_bar ^ 2 - b • φ_bar + c • 1 = 0 by
    apply Hom.map_injective (algebraMap 𝓀[K'] kbar)
    dsimp only
    rw [map_quadratic_eq (algebraMap 𝓀[K'] kbar) φ_res b c, Hom.zero_map]
    exact hbar
  refine Hom.eq_of_infinite_setOf_pointMap_eq fun hfin ↦ ?_
  obtain ⟨ℓ, hℓ_gt, hℓ_prime⟩ := Nat.exists_infinite_primes
    (hfin.toFinset.card + ringChar 𝓀[K'] + N + 1)
  have _ : NeZero ℓ := ⟨hℓ_prime.pos.ne'⟩
  have hℓk : (ℓ : 𝓀[K']) ≠ 0 := fun h0 ↦ by
    have hdvd := (CharP.cast_eq_zero_iff 𝓀[K'] (ringChar 𝓀[K']) ℓ).1 h0
    have hp := CharP.char_is_prime 𝓀[K'] (ringChar 𝓀[K'])
    rcases hℓ_prime.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exact hp.ne_one h1
    · omega
  have hℓK' : (ℓ : K') ≠ 0 := fun h0 ↦ hℓk <| by
    have hO : (ℓ : 𝒪[K']) = 0 :=
      FaithfulSMul.algebraMap_injective 𝒪[K'] K' (by simpa using h0)
    simpa using congrArg (residue 𝒪[K']) hO
  have hcop : Nat.Coprime ℓ N := hℓ_prime.coprime_iff_not_dvd.2 fun hdvd ↦
    (Nat.le_of_dvd hN_pos hdvd).not_gt (by omega)
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hWM_ell, hcard_M⟩ :=
    exists_divisionField_localField W hℓk hℓK'
  have hWM_min : IsMinimal 𝒪[M] (W⁄M) := isMinimal_baseChange_of_isUnramified W
  have hWM_good : (W⁄M).HasGoodReduction 𝒪[M] :=
    (hasGoodReduction_baseChange_iff 𝒪[K'] 𝒪[M]
      algebraMap_comp_algebraMap_integerRing W).2 hW_good
  have hWM_intEll : (integralModel 𝒪[M] (W⁄M)).IsElliptic :=
    ⟨(hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[M] (W⁄M)).1 hWM_good⟩
  have hWM_red : (W⁄M).reduction 𝒪[M] = (W.reduction 𝒪[K'])⁄𝓀[M] :=
    W.reduction_baseChange 𝒪[K'] 𝒪[M] algebraMap_comp_algebraMap_integerRing
  have hℓM : (ℓ : 𝓀[M]) ≠ 0 := by
    rwa [← map_natCast (algebraMap 𝓀[K'] 𝓀[M]),
      map_ne_zero_iff _ (algebraMap 𝓀[K'] 𝓀[M]).injective]
  let φM : Hom (W⁄M).toAffine (W⁄M).toAffine := φ.map (algebraMap K' M)
  have hφM_rel : φM ^ 2 - b • φM + c • 1 = 0 :=
    map_quadratic_relation hφ_rel (algebraMap K' M)
  let φ_resM := φ_res.map (algebraMap 𝓀[K'] 𝓀[M])
  let eWM : ((W⁄M).reduction 𝒪[M]).toAffine.Point ≃+
      ((W.reduction 𝒪[K'])⁄𝓀[M]).toAffine.Point :=
    AddEquiv.cast (M := fun E : WeierstrassCurve 𝓀[M] ↦ E.toAffine.Point) hWM_red
  let redM : (W⁄M).toAffine.Point →+ ((W.reduction 𝒪[K'])⁄𝓀[M]).toAffine.Point :=
    eWM.toAddMonoidHom.comp (WeierstrassCurve.Affine.Point.reductionHom (valuation M))
  let ψ_VM : Isogeny (W⁄M).toAffine (V⁄M).toAffine := ψ_V.map (algebraMap K' M)
  let ψ_VresM : Isogeny ((W.reduction 𝒪[K'])⁄𝓀[M]).toAffine (V_res⁄𝓀[M]).toAffine :=
    ψ_Vres.map (algebraMap 𝓀[K'] 𝓀[M])
  let ΦM : AddSubgroup ((W⁄M).toAffine⁄M).toAffine.Point :=
    Φ.map (mapAlongSelfHom W.toAffine (algebraMap K' M))
  have _ : Finite ΦM := Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp (inferInstance : Finite Φ)).image _)
  let Φ_resM :
      AddSubgroup (((W.reduction 𝒪[K'])⁄𝓀[M]).toAffine⁄𝓀[M]).toAffine.Point :=
    Φ_res.map (mapAlongSelfHom (W.reduction 𝒪[K']).toAffine (algebraMap 𝓀[K'] 𝓀[M]))
  have _ : Finite Φ_resM := Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp (inferInstance : Finite Φ_res)).image _)
  have hψVM_XY :
      ψ_VM.fieldPullback (V⁄M).toAffine.genericX = (W⁄M).toAffine.veluX ΦM ∧
      ψ_VM.fieldPullback (V⁄M).toAffine.genericY = (W⁄M).toAffine.veluY ΦM :=
    fieldPullback_map_veluX_veluY (algebraMap K' M) W.toAffine V.toAffine Φ ψ_V hψV_X hψV_Y
  have hψVresM_XY :
      ψ_VresM.fieldPullback (V_res⁄𝓀[M]).toAffine.genericX =
        ((W.reduction 𝒪[K'])⁄𝓀[M]).toAffine.veluX Φ_resM ∧
      ψ_VresM.fieldPullback (V_res⁄𝓀[M]).toAffine.genericY =
        ((W.reduction 𝒪[K'])⁄𝓀[M]).toAffine.veluY Φ_resM :=
    fieldPullback_map_veluX_veluY (algebraMap 𝓀[K'] 𝓀[M])
      (W.reduction 𝒪[K']).toAffine V_res.toAffine Φ_res ψ_Vres hψVres_X hψVres_Y
  let D_intM : VariableChange 𝒪[M] := D_int.map (algebraMap 𝒪[K'] 𝒪[M])
  have hDM_eq : D_intM.baseChange M = (D_int.baseChange K').baseChange M := by
    simp only [D_intM, VariableChange.baseChange, VariableChange.map_map]
    exact congrArg (D_int.map ·) ((IsScalarTower.algebraMap_eq 𝒪[K'] 𝒪[M] M).trans
      (IsScalarTower.algebraMap_eq 𝒪[K'] K' M).symm)
  have hDM : D_intM.baseChange M • (V⁄M).toAffine = (W⁄M).toAffine := by
    have h1 : ((D_int.baseChange K').baseChange M) • (V⁄M) = W⁄M := by
      rw [VariableChange.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
        map_variableChange]
      exact congrArg (WeierstrassCurve.map · (algebraMap K' M)) hD
    rw [hDM_eq]; exact congrArg WeierstrassCurve.toAffine h1
  have hφM_fac : φM =
      (Hom.ofIsogeny (Isogeny.variableChangeIsogeny (D_intM.baseChange M) hDM)).comp
        (Hom.ofIsogeny ψ_VM) := by
    dsimp only [φM, φ]
    have hD' : (D_int.baseChange K').map (algebraMap K' M) •
        V.toAffine.map (algebraMap K' M) = W.toAffine.map (algebraMap K' M) := by
      rw [← VariableChange.baseChange, ← hDM_eq]; exact hDM
    rw [Hom.comp_map, Hom.ofIsogeny_map, Hom.ofIsogeny_map,
      map_variableChangeIsogeny (algebraMap K' M) (D_int.baseChange K') hD hD']
    have hv : ∀ {C₁ C₂ : VariableChange M} (h1 : C₁ • (V⁄M).toAffine = (W⁄M).toAffine)
        (h2 : C₂ • (V⁄M).toAffine = (W⁄M).toAffine), C₁ = C₂ →
        Isogeny.variableChangeIsogeny C₁ h1 = Isogeny.variableChangeIsogeny C₂ h2 := by
      rintro C _ h1 h2 rfl; rfl
    exact congrArg (fun g : Hom (V⁄M).toAffine (W⁄M).toAffine ↦ g.comp (Hom.ofIsogeny ψ_VM))
      (congrArg Hom.ofIsogeny (hv hD' hDM hDM_eq.symm))
  have hD_intM_res :
      D_intM.map (residue 𝒪[M]) = (D_int.map (residue 𝒪[K'])).baseChange 𝓀[M] := by
    simp only [D_intM, VariableChange.baseChange, VariableChange.map_map]
    exact congrArg (D_int.map ·) (RingHom.ext fun z ↦
      (IsLocalRing.ResidueField.algebraMap_residue z).symm)
  have hD_resM :
      (D_intM.map (residue 𝒪[M])) • (V_res⁄𝓀[M]).toAffine =
        ((W.reduction 𝒪[K'])⁄𝓀[M]).toAffine := by
    have h1 : ((D_int.map (residue 𝒪[K'])).baseChange 𝓀[M]) • (V_res⁄𝓀[M]) =
        (W.reduction 𝒪[K'])⁄𝓀[M] := by
      rw [VariableChange.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
        map_variableChange]
      exact congrArg (WeierstrassCurve.map · (algebraMap 𝓀[K'] 𝓀[M])) hD_res
    rw [hD_intM_res]; exact congrArg WeierstrassCurve.toAffine h1
  have hφ_resM_fac : φ_resM =
      (Hom.ofIsogeny (Isogeny.variableChangeIsogeny (D_intM.map (residue 𝒪[M])) hD_resM)).comp
        (Hom.ofIsogeny ψ_VresM) := by
    dsimp only [φ_resM]
    have hDr' : (D_int.map (residue 𝒪[K'])).map (algebraMap 𝓀[K'] 𝓀[M]) •
        V_res.toAffine.map (algebraMap 𝓀[K'] 𝓀[M]) =
        (W.reduction 𝒪[K']).toAffine.map (algebraMap 𝓀[K'] 𝓀[M]) := by
      rw [← VariableChange.baseChange, ← hD_intM_res]; exact hD_resM
    rw [Hom.comp_map, Hom.ofIsogeny_map, Hom.ofIsogeny_map,
      map_variableChangeIsogeny (algebraMap 𝓀[K'] 𝓀[M])
        (D_int.map (residue 𝒪[K'])) hD_res hDr']
    have hv : ∀ {C₁ C₂ : VariableChange 𝓀[M]}
        (h1 : C₁ • (V_res⁄𝓀[M]).toAffine = ((W.reduction 𝒪[K'])⁄𝓀[M]).toAffine)
        (h2 : C₂ • (V_res⁄𝓀[M]).toAffine = ((W.reduction 𝒪[K'])⁄𝓀[M]).toAffine),
        C₁ = C₂ →
        Isogeny.variableChangeIsogeny C₁ h1 = Isogeny.variableChangeIsogeny C₂ h2 := by
      rintro C _ h1 h2 rfl; rfl
    exact congrArg
      (fun g : Hom (V_res⁄𝓀[M]).toAffine ((W.reduction 𝒪[K'])⁄𝓀[M]).toAffine ↦
        g.comp (Hom.ofIsogeny ψ_VresM))
      (congrArg Hom.ofIsogeny (hv hDr' hD_resM hD_intM_res.symm))
  obtain ⟨eΦM, heΦM⟩ := exists_velu_ker_equiv_baseChange W hWM_red Φ Φ_res eΦ heΦ
  have hΦ_resM_tor : ∀ R : Φ_resM, N • R.val = 0 := by
    rintro ⟨_, R, hR, rfl⟩
    change N • mapAlongSelfHom (W.reduction 𝒪[K']).toAffine (algebraMap 𝓀[K'] 𝓀[M]) R = 0
    rw [← map_nsmul, hΦ_res_tor ⟨R, hR⟩, map_zero]
  have hcomm_tor : ∀ Q : (W⁄M).toAffine.Point, ℓ • Q = 0 →
      redM (φM.pointMap Q) = φ_resM.pointMap (redM Q) := by
    intro Q hQℓ
    rcases eq_or_ne Q 0 with rfl | hQ_ne
    · simp only [Hom.pointMap_zero, map_zero]
      exact (Hom.pointMap_zero φ_resM).symm
    have hQbar_ne : redM Q ≠ 0 := fun h0 ↦ hQ_ne <|
      reductionHom_inj_on_torsion (W⁄M) hℓM hQℓ (smul_zero ℓ) <|
        (eWM.injective (h0.trans (map_zero eWM).symm)).trans (map_zero _).symm
    have hQbar_not :
        WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          ((W.reduction 𝒪[K'])⁄𝓀[M]).toAffine (redM Q) ∉ Φ_resM := by
      intro hmem
      have hN0 : N • redM Q = 0 := by
        have h1 := congrArg (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          ((W.reduction 𝒪[K'])⁄𝓀[M]).toAffine).symm (hΦ_resM_tor ⟨_, hmem⟩)
        simpa using h1
      have hℓ0 : ℓ • redM Q = 0 := by rw [← map_nsmul, hQℓ, map_zero]
      have hdvd : addOrderOf (redM Q) ∣ Nat.gcd ℓ N :=
        Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hℓ0) (addOrderOf_dvd_of_nsmul_eq_zero hN0)
      rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd
      exact hQbar_ne (AddMonoid.addOrderOf_eq_one_iff.1 hdvd)
    rw [hφM_fac, hφ_resM_fac]
    exact reductionHom_comm_velu_variableChange hWM_red ΦM Φ_resM eΦM heΦM ψ_VM
      hψVM_XY.1 hψVM_XY.2 ψ_VresM hψVresM_XY.1 hψVresM_XY.2 D_intM hDM hD_resM Q hQbar_not
  have hkill_M : ∀ Q : (W⁄M).toAffine.Point, ℓ • Q = 0 →
      (φ_resM ^ 2 - b • φ_resM + c • 1).pointMap (redM Q) = 0 := fun Q hQℓ ↦ by
    have hφQℓ : ℓ • φM.pointMap Q = 0 := by
      rw [← Hom.pointMap_nsmul, hQℓ, Hom.pointMap_zero]
    have h1 := hcomm_tor Q hQℓ
    have h2 := hcomm_tor (φM.pointMap Q) hφQℓ
    have h0 := congrArg (fun f : Hom _ _ ↦ redM (f.pointMap Q)) hφM_rel
    simp only [sq, Hom.mul_def, Hom.add_pointMap, Hom.sub_pointMap, Hom.comp_pointMap,
      Hom.zsmul_pointMap, Hom.one_def, Hom.id_pointMap, Hom.zero_pointMap, map_add, map_sub,
      map_zsmul, map_zero] at h0
    let P : ((W.reduction 𝒪[K']).toAffine.map (algebraMap 𝓀[K'] 𝓀[M])).Point := redM Q
    let P1 : ((W.reduction 𝒪[K']).toAffine.map (algebraMap 𝓀[K'] 𝓀[M])).Point :=
      redM (φM.pointMap Q)
    let P2 : ((W.reduction 𝒪[K']).toAffine.map (algebraMap 𝓀[K'] 𝓀[M])).Point :=
      redM (φM.pointMap (φM.pointMap Q))
    change (φ_resM ^ 2 - b • φ_resM + c • 1).pointMap P = 0
    simp only [sq, Hom.mul_def, Hom.add_pointMap, Hom.sub_pointMap, Hom.comp_pointMap,
      Hom.zsmul_pointMap, Hom.one_def, Hom.id_pointMap]
    change P1 = φ_resM.pointMap P at h1
    change P2 = φ_resM.pointMap P1 at h2
    change P2 - b • P1 + c • P = 0 at h0
    rw [← h1, ← h2]; exact h0
  exact torsion_card_contradiction W hWM_red hℓ_prime hℓM hcard_M
    φ_res hfin N hℓ_gt hkill_M

/-- **Good reduction of prime-to-`p` quadratic endomorphisms**: if `W` over a local field `K`
has good reduction over `𝒪[K]` and an endomorphism `φ` satisfying
`φ ^ 2 - b • φ + c • 1 = 0` with `b ^ 2 - 4 * c < 0` and `(c.natAbs : 𝓀[K]) ≠ 0`,
then over a finite extension `k / 𝓀[K]` the reduced curve `(W.reduction 𝒪[K])⁄k`
admits an endomorphism with the same equation. -/
public theorem exists_reduced_endomorphism_of_goodReduction.{u}
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) [W.IsElliptic]
    [IsMinimal 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0) (hNk : (c.natAbs : 𝓀[K]) ≠ 0)
    (φ : Hom W.toAffine W.toAffine) (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    ∃ (k : Type u) (_ : Field k) (_ : Finite k) (_ : Algebra 𝓀[K] k)
      (_ : ((W.reduction 𝒪[K])⁄k).IsElliptic)
      (φ_k : Hom ((W.reduction 𝒪[K])⁄k).toAffine ((W.reduction 𝒪[K])⁄k).toAffine),
      φ_k ^ 2 - b • φ_k + c • 1 = 0 := by
  classical
  have hN_pos : 0 < c.natAbs := by
    have : 0 < c := by nlinarith [sq_nonneg b]
    omega
  obtain ⟨L, _, _, _, _, _, _, _, _, _, _, _, _, ψL, D, hD, hψL_eq, hfac, hΦ_tor⟩ :=
    exists_velu_over_unramified W hdisc hNk φ hφ
  have hNL : (c.natAbs : 𝓀[L]) ≠ 0 := by
    rwa [← map_natCast (algebraMap 𝓀[K] 𝓀[L]),
      map_ne_zero_iff _ (algebraMap 𝓀[K] 𝓀[L]).injective]
  have hWres_ell : ((W⁄L).reduction 𝒪[L]).IsElliptic := by
    change ((integralModel 𝒪[L] (W⁄L)).map (residue 𝒪[L])).IsElliptic; infer_instance
  obtain ⟨L', _, _, _, _, _, _, _, _, _, _, _, _, Φ_res, hΦ_res_fin, D_int, eΦ',
      hΦ_res_tor, hD_int_base, hD_res, heΦ'⟩ :=
    exists_reduced_velu_model (W⁄L) hNL ψL.ker hΦ_tor D hD
  let V : WeierstrassCurve L := WeierstrassCurve.Affine.veluCurve (W⁄L).toAffine ψL.ker
  have hV_ell : V.IsElliptic :=
    WeierstrassCurve.Affine.isElliptic_veluCurve (W⁄L).toAffine ψL.ker
  have hV'_ell : (V⁄L').IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
  let Wres : WeierstrassCurve 𝓀[L] := (W⁄L).reduction 𝒪[L]
  let V_res : WeierstrassCurve 𝓀[L] := WeierstrassCurve.Affine.veluCurve Wres.toAffine Φ_res
  have hVres_ell : V_res.IsElliptic :=
    WeierstrassCurve.Affine.isElliptic_veluCurve Wres.toAffine Φ_res
  have hVres'_ell : (V_res⁄𝓀[L']).IsElliptic := by
    rw [WeierstrassCurve.baseChange]; infer_instance
  have hWL'_red : ((W⁄L)⁄L').reduction 𝒪[L'] = Wres⁄𝓀[L'] :=
    (W⁄L).reduction_baseChange 𝒪[L] 𝒪[L'] algebraMap_comp_algebraMap_integerRing
  let Φ' : AddSubgroup (((W⁄L)⁄L').toAffine⁄L').toAffine.Point :=
    ψL.ker.map (mapAlongSelfHom (W⁄L).toAffine (algebraMap L L'))
  have _ : Finite Φ' := Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp (inferInstance : Finite ψL.ker)).image _)
  let Φ_res' : AddSubgroup ((Wres⁄𝓀[L']).toAffine⁄𝓀[L']).toAffine.Point :=
    Φ_res.map (mapAlongSelfHom Wres.toAffine (algebraMap 𝓀[L] 𝓀[L']))
  have _ : Finite Φ_res' := Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp hΦ_res_fin).image _)
  let ψ_V : Isogeny ((W⁄L)⁄L').toAffine (V⁄L').toAffine :=
    (WeierstrassCurve.Affine.veluIsogeny (W⁄L).toAffine ψL.ker).map (algebraMap L L')
  let ψ_Vres_raw : Isogeny (Wres⁄𝓀[L']).toAffine (V_res⁄𝓀[L']).toAffine :=
    (WeierstrassCurve.Affine.veluIsogeny Wres.toAffine Φ_res).map (algebraMap 𝓀[L] 𝓀[L'])
  have hψV_XY :
      ψ_V.fieldPullback (V⁄L').toAffine.genericX = ((W⁄L)⁄L').toAffine.veluX Φ' ∧
      ψ_V.fieldPullback (V⁄L').toAffine.genericY = ((W⁄L)⁄L').toAffine.veluY Φ' :=
    fieldPullback_map_veluX_veluY (algebraMap L L') (W⁄L).toAffine V.toAffine ψL.ker _
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericX _ _)
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericY _ _)
  have hψVres_XY :
      ψ_Vres_raw.fieldPullback (V_res⁄𝓀[L']).toAffine.genericX =
        (Wres⁄𝓀[L']).toAffine.veluX Φ_res' ∧
      ψ_Vres_raw.fieldPullback (V_res⁄𝓀[L']).toAffine.genericY =
        (Wres⁄𝓀[L']).toAffine.veluY Φ_res' :=
    fieldPullback_map_veluX_veluY (algebraMap 𝓀[L] 𝓀[L'])
      Wres.toAffine V_res.toAffine Φ_res _
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericX _ _)
      (WeierstrassCurve.Affine.fieldPullback_veluIsogeny_genericY _ _)
  have hD' : D_int.baseChange L' • (V⁄L').toAffine = ((W⁄L)⁄L').toAffine := by
    have h1 : D_int.baseChange L' • (V⁄L') = (W⁄L)⁄L' := by
      rw [hD_int_base, VariableChange.baseChange, WeierstrassCurve.baseChange,
        WeierstrassCurve.baseChange, map_variableChange]
      exact congrArg (WeierstrassCurve.map · (algebraMap L L')) hD
    exact congrArg WeierstrassCurve.toAffine h1
  have hφL'_rel :
      let φ' : Hom ((W⁄L)⁄L').toAffine ((W⁄L)⁄L').toAffine :=
        (Hom.ofIsogeny (Isogeny.variableChangeIsogeny (D_int.baseChange L') hD')).comp
          (Hom.ofIsogeny ψ_V)
      φ' ^ 2 - b • φ' + c • 1 = 0 := by
    have hrel0 : ((Hom.ofIsogeny ψL).map (algebraMap L L')) ^ 2 -
        b • ((Hom.ofIsogeny ψL).map (algebraMap L L')) + c • 1 = 0 := by
      have hL : (Hom.ofIsogeny ψL) ^ 2 - b • (Hom.ofIsogeny ψL) + c • 1 = 0 := by
        rw [← hψL_eq]; exact map_quadratic_relation hφ (algebraMap K L)
      exact map_quadratic_relation hL (algebraMap L L')
    have heq : (Hom.ofIsogeny ψL).map (algebraMap L L') =
        (Hom.ofIsogeny (Isogeny.variableChangeIsogeny (D_int.baseChange L') hD')).comp
          (Hom.ofIsogeny ψ_V) := by
      have hD_map : D.map (algebraMap L L') • V.toAffine.map (algebraMap L L') =
          (W⁄L).toAffine.map (algebraMap L L') := by
        rw [← VariableChange.baseChange, ← hD_int_base]; exact hD'
      rw [← hfac, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_map,
        Hom.ofIsogeny_map, Hom.ofIsogeny_map,
        map_variableChangeIsogeny (algebraMap L L') D hD hD_map]
      congr 1; apply congrArg Hom.ofIsogeny
      exact (Isogeny.variableChangeIsogeny_inj _ _ _ _).2 hD_int_base.symm
    rwa [← heq]
  have hW_redL'_ell : (((W⁄L)⁄L').reduction 𝒪[L']).IsElliptic := by
    change ((integralModel 𝒪[L'] ((W⁄L)⁄L')).map (residue 𝒪[L'])).IsElliptic
    infer_instance
  have hrel_step : ∃ φ_red : Hom (((W⁄L)⁄L').reduction 𝒪[L']).toAffine
      (((W⁄L)⁄L').reduction 𝒪[L']).toAffine,
      φ_red ^ 2 - b • φ_red + c • 1 = 0 := by
    have hstep : ∀ (E : WeierstrassCurve 𝓀[L']) (hE : E = Wres⁄𝓀[L'])
        (hEll : E.IsElliptic)
        (ψ_r : Isogeny E.toAffine (V_res⁄𝓀[L']).toAffine)
        (Φ_r : AddSubgroup (E.toAffine⁄𝓀[L']).toAffine.Point) [Finite Φ_r]
        (e_r : Φ' ≃ Φ_r)
        (hDr : (D_int.map (residue 𝒪[L'])) • (V_res⁄𝓀[L']).toAffine = E.toAffine),
        (∀ R : Φ_r, c.natAbs • R.val = 0) →
        ψ_r.fieldPullback (V_res⁄𝓀[L']).toAffine.genericX = E.toAffine.veluX Φ_r →
        ψ_r.fieldPullback (V_res⁄𝓀[L']).toAffine.genericY = E.toAffine.veluY Φ_r →
        (∀ R : Φ',
          AddEquiv.cast (M := fun U : WeierstrassCurve 𝓀[L'] ↦ U.toAffine.Point) hE
            (AddEquiv.cast (M := fun U : WeierstrassCurve 𝓀[L'] ↦ U.toAffine.Point)
              (hWL'_red.trans hE.symm)
              (WeierstrassCurve.Affine.Point.reductionHom (valuation L')
                ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf
                  ((W⁄L)⁄L').toAffine).symm R.val))) =
          AddEquiv.cast (M := fun U : WeierstrassCurve 𝓀[L'] ↦ U.toAffine.Point) hE
            ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf E.toAffine).symm (e_r R).val)) →
        E = ((W⁄L)⁄L').reduction 𝒪[L'] →
        ∃ φ_red : Hom (((W⁄L)⁄L').reduction 𝒪[L']).toAffine
          (((W⁄L)⁄L').reduction 𝒪[L']).toAffine,
          φ_red ^ 2 - b • φ_red + c • 1 = 0 := by
      rintro E hE hEll ψ_r Φ_r _ e_r hDr htor hX hY he heq
      subst heq
      have he' : ∀ R : Φ',
          WeierstrassCurve.Affine.Point.reductionHom (valuation L')
            ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf
              ((W⁄L)⁄L').toAffine).symm R.val) =
          (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
            (((W⁄L)⁄L').reduction 𝒪[L']).toAffine).symm (e_r R).val := fun R ↦ by
        have h1 := (AddEquiv.cast (M := fun U : WeierstrassCurve 𝓀[L'] ↦ U.toAffine.Point)
          hE).injective (he R)
        have hself : hWL'_red.trans hE.symm = rfl := rfl
        rw [hself] at h1
        exact h1
      exact ⟨_, quadratic_relation_of_reduced_velu ((W⁄L)⁄L') (V⁄L') (V_res⁄𝓀[L'])
        Φ' Φ_r e_r he' hN_pos htor ψ_V hψV_XY.1 hψV_XY.2 ψ_r hX hY D_int hD' hDr hφL'_rel⟩
    have hcast_ready : ∀ (E : WeierstrassCurve 𝓀[L']) (hE : Wres⁄𝓀[L'] = E),
        (hDr : (D_int.map (residue 𝒪[L'])) • (V_res⁄𝓀[L']).toAffine = E.toAffine) →
        (∀ R : Φ',
          AddEquiv.cast (M := fun U : WeierstrassCurve 𝓀[L'] ↦ U.toAffine.Point) hE.symm
            (AddEquiv.cast (M := fun U : WeierstrassCurve 𝓀[L'] ↦ U.toAffine.Point)
              (hWL'_red.trans hE)
              (WeierstrassCurve.Affine.Point.reductionHom (valuation L')
                ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf
                  ((W⁄L)⁄L').toAffine).symm R.val))) =
          (WeierstrassCurve.Affine.Point.equivBaseChangeSelf (Wres⁄𝓀[L']).toAffine).symm
            (eΦ' R).val) →
        E = ((W⁄L)⁄L').reduction 𝒪[L'] →
        ∃ φ_red : Hom (((W⁄L)⁄L').reduction 𝒪[L']).toAffine
          (((W⁄L)⁄L').reduction 𝒪[L']).toAffine,
          φ_red ^ 2 - b • φ_red + c • 1 = 0 := by
      rintro E rfl hDr he heq
      have hEll : (Wres⁄𝓀[L']).IsElliptic := by
        rw [WeierstrassCurve.baseChange]; infer_instance
      have htor' : ∀ R : Φ_res', c.natAbs • R.val = 0 := by
        rintro ⟨_, R, hR, rfl⟩
        change c.natAbs • mapAlongSelfHom Wres.toAffine (algebraMap 𝓀[L] 𝓀[L']) R = 0
        rw [← map_nsmul, hΦ_res_tor ⟨R, hR⟩, map_zero]
      exact hstep (Wres⁄𝓀[L']) rfl hEll ψ_Vres_raw Φ_res' eΦ' hDr htor'
        hψVres_XY.1 hψVres_XY.2 he heq
    exact hcast_ready (((W⁄L)⁄L').reduction 𝒪[L']) hWL'_red.symm hD_res heΦ' rfl
  let _ : Algebra 𝓀[K] 𝓀[L'] :=
    ((algebraMap 𝓀[L] 𝓀[L']).comp (algebraMap 𝓀[K] 𝓀[L])).toAlgebra
  have hWL_red : (W⁄L).reduction 𝒪[L] = (W.reduction 𝒪[K])⁄𝓀[L] :=
    W.reduction_baseChange 𝒪[K] 𝒪[L] algebraMap_comp_algebraMap_integerRing
  have hred_eq : ((W⁄L)⁄L').reduction 𝒪[L'] = (W.reduction 𝒪[K])⁄𝓀[L'] := by
    rw [hWL'_red, show Wres = (W⁄L).reduction 𝒪[L] from rfl, hWL_red,
      WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    rfl
  have hEll_res : ((W.reduction 𝒪[K])⁄𝓀[L']).IsElliptic := by
    have : (W.reduction 𝒪[K]).IsElliptic := by
      change ((integralModel 𝒪[K] W).map (residue 𝒪[K])).IsElliptic; infer_instance
    rw [WeierstrassCurve.baseChange]; infer_instance
  have hcast_eq : ∀ {E₁ E₂ : WeierstrassCurve 𝓀[L']}, E₁ = E₂ →
      ∀ [E₁.IsElliptic] [E₂.IsElliptic],
      (∃ φ : Hom E₁.toAffine E₁.toAffine, φ ^ 2 - b • φ + c • 1 = 0) →
      ∃ φ : Hom E₂.toAffine E₂.toAffine, φ ^ 2 - b • φ + c • 1 = 0 := by
    rintro E _ rfl _ _ h; exact h
  obtain ⟨φ_k, hφ_k⟩ := hcast_eq hred_eq hrel_step
  exact ⟨𝓀[L'], inferInstance, inferInstance, inferInstance, hEll_res, φ_k, hφ_k⟩

/-- **Good reduction of CM curves and prime-to-`p` endomorphisms**: combining potential good
reduction (`PotentialGoodCM`) with Vélu reduction, every CM elliptic curve over a local field `K`
with a quadratic endomorphism of negative discriminant and degree prime to the residue
characteristic reduces (over a finite extension of `𝓀[K]`) to an elliptic curve carrying an
endomorphism satisfying the same quadratic equation. -/
public theorem exists_reduced_cm_curve.{u}
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) [W.IsElliptic]
    {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0) (hNk : (c.natAbs : 𝓀[K]) ≠ 0)
    (φ : Hom W.toAffine W.toAffine) (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    ∃ (k : Type u) (_ : Field k) (_ : Finite k) (_ : Algebra 𝓀[K] k)
      (W_k : WeierstrassCurve k) (_ : W_k.IsElliptic)
      (φ_k : Hom W_k.toAffine W_k.toAffine),
      φ_k ^ 2 - b • φ_k + c • 1 = 0 := by
  obtain ⟨L, hfin, hrest⟩ :=
    PotentialGoodCM.exists_finiteExtension_goodReduction_of_cm W hdisc φ hφ
  dsimp only at hrest
  let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
  let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
  have _ := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
  have _ := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
  obtain ⟨W', hW'ell, hW'min, hW'intEll, C, -, φ', hφ'⟩ := hrest
  have hNL : (c.natAbs : 𝓀[L]) ≠ 0 := by
    rwa [← map_natCast (algebraMap 𝓀[K] 𝓀[L]),
      map_ne_zero_iff _ (algebraMap 𝓀[K] 𝓀[L]).injective]
  obtain ⟨k, _, _, _, hEll_k, φ_k, hφ_k⟩ :=
    exists_reduced_endomorphism_of_goodReduction W' hdisc hNL φ' hφ'
  let _ : Algebra 𝓀[K] k :=
    ((algebraMap 𝓀[L] k).comp (algebraMap 𝓀[K] 𝓀[L])).toAlgebra
  exact ⟨k, inferInstance, inferInstance, inferInstance,
    (W'.reduction 𝒪[L])⁄k, hEll_k, φ_k, hφ_k⟩

end TauCeti.VeluReduction

end
