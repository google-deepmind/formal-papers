/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Unramified
public import TauCeti.GroupTheory.QuotientGroup.Index
public import TauCeti.NumberTheory.LocalField.UnitFiltration.GaloisAction
public import TauCeti.NumberTheory.LocalField.UnitFiltration.HerbrandQuotient
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Unramified
public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Shapiro
public import TauCeti.RingTheory.Norm.Units
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldSemilocal

/-!
# Relative Norms, Idele Classes, and Semilocal Galois Representations for Function Fields

This module builds the second layer of the global-to-local infrastructure for extensions of
algebraic function fields over finite constant fields:

1. Continuous relative norms on adeles and ideles (`ffAdeleNorm`, `ffIdeleNorm`), tower
   compatibility, the product-of-conjugates norm formula
   (`ffAdeleExtension_ffAdeleNorm_of_algebraMap_norm_eq_prod`), and preservation of `ideleDegree`.
2. The idele class group `FunctionFieldIdeleClassGroup`, its extension and relative norm maps
   (`ffIdeleClassExtension`, `ffIdeleClassNorm`), and subgroup index identities.
3. Semilocal Galois representations (`ffSemilocalUnitsRep`, `ffSemilocalIntegralUnitsRep`),
   Shapiro coinduction isomorphisms from the place stabilizer, Herbrand quotients, and vanishing
   of `H¹` and unramified integral-unit cohomology.
-/

open CategoryTheory CategoryTheory.Limits Filter Module
open scoped BigOperators Pointwise RestrictedProduct TensorProduct ValuativeRel WithZero

namespace TauCeti.FunctionField

public section

/-- Fast `CommGroup` instance on `FunctionFieldIdeleGroup k F` whose `.toGroup` is definitionally
`Units.instGroup` via `RestrictedProduct.instMonoid`, avoiding the `CommRing` vs `Monoid` diamond
on `RestrictedProduct`. -/
noncomputable instance instCommGroupFunctionFieldIdeleGroup (k F : Type*)
    [Field k] [Field F] [Algebra k F] : CommGroup (FunctionFieldIdeleGroup k F) :=
  { (inferInstance : Group (FunctionFieldIdeleGroup k F)) with
    mul_comm := fun _ _ ↦ Units.ext (DFunLike.coe_injective (funext fun _ ↦ mul_comm _ _)) }

/-! ### Relative norms on adeles and ideles -/

section Norm

variable (k F L : Type*) [Field k] [Finite k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]

/-- The product of local norms above `P` is integral when every coordinate above `P` is integral. -/
theorem finprod_ffNorm_mem_completionIntegers [FiniteDimensional F L] (hF : IsFunctionField k F)
    (x : ∀ Q : Place k L, Q.Completion) (P : Place k F)
    (hx : ∀ Q : Place k L, Q.restrict k F = P → x Q ∈ Q.completionPlace.integers) :
    (∏ᶠ Q : {Q : Place k L // Q.restrict k F = P},
      (let _ := P.completionExtensionAlgebra Q.val Q.property
       Algebra.norm P.Completion (x Q.val))) ∈ P.completionPlace.integers :=
  finprod_induction _ (one_mem _) (fun _ _ ↦ mul_mem) fun Q ↦
    ffNorm_mem_completionIntegers hF P Q.val Q.property (hx Q.val Q.property)

private theorem eventually_finprod_ffNorm_mem_completionIntegers [FiniteDimensional F L]
    (hF : IsFunctionField k F) (x : FunctionFieldAdeleRing k L) :
    ∀ᶠ P : Place k F in Filter.cofinite,
      (∏ᶠ Q : {Q : Place k L // Q.restrict k F = P},
        (let _ := P.completionExtensionAlgebra Q.val Q.property
         Algebra.norm P.Completion (x Q.val))) ∈ P.completionPlace.integers := by
  have hx : {Q : Place k L | x Q ∉ Q.completionPlace.integers}.Finite :=
    Filter.eventually_cofinite.mp x.property
  refine Filter.eventually_cofinite.mpr
    ((hx.image (fun Q : Place k L ↦ Q.restrict k F)).subset fun P hP ↦ ?_)
  by_contra hP'
  refine hP (finprod_ffNorm_mem_completionIntegers k F L hF x P fun Q hQP ↦ ?_)
  by_contra hQ
  exact hP' ⟨Q, hQ, hQP⟩

/-- **The relative adele norm** `N_{L/F} : 𝔸_L →* 𝔸_F` for a finite extension `L / F` of global
function fields. -/
noncomputable def ffAdeleNorm [FiniteDimensional F L] (hF : IsFunctionField k F) :
    FunctionFieldAdeleRing k L →* FunctionFieldAdeleRing k F where
  toFun x :=
    ⟨fun P ↦ ∏ᶠ Q : {Q : Place k L // Q.restrict k F = P},
        (let _ := P.completionExtensionAlgebra Q.val Q.property
         Algebra.norm P.Completion (x Q.val)),
      eventually_finprod_ffNorm_mem_completionIntegers k F L hF x⟩
  map_one' := Subtype.ext <| funext fun P ↦
    (congrArg finprod (funext fun Q ↦ by
      let _ := P.completionExtensionAlgebra Q.val Q.property
      exact map_one (Algebra.norm P.Completion))).trans finprod_one
  map_mul' x y := Subtype.ext <| funext fun P ↦
    (congrArg finprod (funext fun Q ↦ by
      let _ := P.completionExtensionAlgebra Q.val Q.property
      exact map_mul (Algebra.norm P.Completion) (x Q.val) (y Q.val))).trans
      (finprod_mul_distrib (Set.toFinite _) (Set.toFinite _))

variable {k F L} in
@[simp]
theorem ffAdeleNorm_apply [FiniteDimensional F L] (hF : IsFunctionField k F)
    (x : FunctionFieldAdeleRing k L) (P : Place k F) :
    ffAdeleNorm k F L hF x P =
      ∏ᶠ Q : {Q : Place k L // Q.restrict k F = P},
        (let _ := P.completionExtensionAlgebra Q.val Q.property
         Algebra.norm P.Completion (x Q.val)) := by
  rfl

@[simp]
theorem ffAdeleNorm_functionFieldAdeleRingHom [FiniteDimensional F L] (hF : IsFunctionField k F)
    (x : L) :
    ffAdeleNorm k F L hF (functionFieldAdeleRingHom (hF.finite_extension (E := L)) x) =
      functionFieldAdeleRingHom hF (Algebra.norm F x) := by
  ext P
  let _ : Fintype {Q : Place k L // Q.restrict k F = P} := Fintype.ofFinite _
  rw [ffAdeleNorm_apply, finprod_eq_prod_of_fintype]
  exact (ffAlgebraMap_norm_eq_prod_norm hF P x).symm

@[simp]
theorem ffAdeleNorm_ffAdeleExtension [FiniteDimensional F L] (hF : IsFunctionField k F)
    (a : FunctionFieldAdeleRing k F) :
    ffAdeleNorm k F L hF (ffAdeleExtension k F L a) = a ^ Module.finrank F L := by
  ext P
  let _ : Fintype {Q : Place k L // Q.restrict k F = P} := Fintype.ofFinite _
  have h (Q : {Q : Place k L // Q.restrict k F = P}) :
      (let _ := P.completionExtensionAlgebra Q.val Q.property
       Algebra.norm P.Completion (ffAdeleExtension k F L a Q.val)) =
        a P ^ (let _ := P.completionExtensionAlgebra Q.val Q.property
               Module.finrank P.Completion Q.val.Completion) := by
    let _ := P.completionExtensionAlgebra Q.val Q.property
    obtain ⟨Q, hQ⟩ := Q
    subst hQ
    rw [ffAdeleExtension_apply, ← (Q.restrict k F).algebraMap_completionExtensionAlgebra Q rfl,
      Algebra.norm_algebraMap]
  rw [ffAdeleNorm_apply, finprod_eq_prod_of_fintype, Finset.prod_congr rfl fun Q _ ↦ h Q,
    Finset.prod_pow_eq_pow_sum, sum_finrank_completion_eq_finrank hF P]
  exact (RestrictedProduct.pow_apply (x := a) (i := P) ..).symm

@[simp]
theorem ffAdeleNorm_comp [FiniteDimensional F L] (hF : IsFunctionField k F)
    (M : Type*) [Field M] [Algebra k M] [Algebra F M] [Algebra L M]
    [IsScalarTower k F M] [IsScalarTower k L M] [IsScalarTower F L M] [FiniteDimensional L M] :
    let _ : FiniteDimensional F M := Module.Finite.trans L M
    (ffAdeleNorm k F L hF).comp (ffAdeleNorm k L M (hF.finite_extension (E := L))) =
      ffAdeleNorm k F M hF := by
  let _ : FiniteDimensional F M := Module.Finite.trans L M
  apply MonoidHom.ext
  intro x
  ext P
  let _ : Fintype {Q : Place k L // Q.restrict k F = P} := Fintype.ofFinite _
  let _ (Q : {Q : Place k L // Q.restrict k F = P}) :
      Fintype {R : Place k M // R.restrict k L = Q.val} := Fintype.ofFinite _
  let _ : Fintype {R : Place k M // R.restrict k F = P} := Fintype.ofFinite _
  simp only [MonoidHom.comp_apply, ffAdeleNorm_apply]
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  have h1 : ∀ Q : {Q : Place k L // Q.restrict k F = P},
      (let _ := P.completionExtensionAlgebra Q.val Q.property
       Algebra.norm P.Completion (∏ᶠ R : {R : Place k M // R.restrict k L = Q.val},
         (let _ := Q.val.completionExtensionAlgebra R.val R.property
          Algebra.norm Q.val.Completion (x R.val)))) =
      ∏ R : {R : Place k M // R.restrict k L = Q.val},
        (let _ := P.completionExtensionAlgebra Q.val Q.property
         let _ := Q.val.completionExtensionAlgebra R.val R.property
         Algebra.norm P.Completion (Algebra.norm Q.val.Completion (x R.val))) := by
    intro Q
    let _ := P.completionExtensionAlgebra Q.val Q.property
    rw [finprod_eq_prod_of_fintype, map_prod]
  rw [Finset.prod_congr rfl fun Q _ ↦ h1 Q, ← Fintype.prod_sigma']
  let e : (Σ Q : {Q : Place k L // Q.restrict k F = P},
      {R : Place k M // R.restrict k L = Q.val}) ≃ {R : Place k M // R.restrict k F = P} :=
    { toFun := fun p ↦
        ⟨p.2.val, by rw [← p.2.val.restrict_restrict (k₁ := k) (F₁ :=
            L), p.2.property, p.1.property]⟩
      invFun := fun R ↦
        ⟨⟨R.val.restrict k L, by rw [R.val.restrict_restrict (k₁ := k) (F₁ :=
            L), R.property]⟩, ⟨R.val, rfl⟩⟩
      left_inv := fun ⟨⟨Q, hQ⟩, ⟨R, hR⟩⟩ ↦ by
        dsimp only at hR ⊢
        subst hR
        rfl
      right_inv := fun ⟨R, hR⟩ ↦ rfl }
  refine Fintype.prod_equiv e _ _ fun p ↦ ?_
  let _ := P.completionExtensionAlgebra p.1.val p.1.property
  let _ := p.1.val.completionExtensionAlgebra p.2.val p.2.property
  let _ := P.completionExtensionAlgebra (e p).val (e p).property
  have _ : IsScalarTower P.Completion p.1.val.Completion (e p).val.Completion :=
    IsScalarTower.of_algebraMap_eq fun y ↦ by
      rw [P.algebraMap_completionExtensionAlgebra, P.algebraMap_completionExtensionAlgebra,
        p.1.val.algebraMap_completionExtensionAlgebra]
      exact (RingHom.congr_fun
        (Place.completionExtension_comp P p.1.val p.1.property p.2.val p.2.property) y).symm
  exact Algebra.norm_norm

@[continuity, fun_prop]
theorem continuous_ffAdeleNorm [FiniteDimensional F L] (hF : IsFunctionField k F) :
    Continuous (ffAdeleNorm k F L hF) := by
  refine RestrictedProduct.continuous_dom.mpr fun S hS ↦ ?_
  let T : Set (Place k F) := ((fun Q : Place k L ↦ Q.restrict k F) '' Sᶜ)ᶜ
  have hT : Filter.cofinite ≤ Filter.principal T := by
    rw [Filter.le_principal_iff, Filter.mem_cofinite] at hS ⊢
    simpa only [T, compl_compl] using hS.image (fun Q : Place k L ↦ Q.restrict k F)
  refine (TauCeti.continuous_restrictedProduct_iff_of_forall_mem hT ?_).mpr ?_
  · intro x P hP
    refine finprod_ffNorm_mem_completionIntegers k F L hF _ P fun Q hQP ↦ ?_
    have hQS : Q ∈ S := by
      by_contra hQ
      exact hP ⟨Q, hQ, hQP⟩
    exact Filter.eventually_principal.mp x.property Q hQS
  · refine continuous_pi fun P ↦ ?_
    refine continuous_finprod (fun Q ↦ ?_) (locallyFinite_of_finite _)
    exact (continuous_norm_completionExtension P Q.val Q.property).comp
      (RestrictedProduct.continuous_eval Q.val)

private theorem continuous_finset_prod' {X M ι : Type*} [TopologicalSpace X] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Product-of-conjugates transfer for adeles**: if `σ : ι → (M ≃ₐ[F] M)` realizes
`N_{L/F}(y) = ∏ i, σ i y` for all `y ∈ L`, then the same identity holds on adeles
`𝔸_L → 𝔸_M`, proved place by place via weak approximation. -/
theorem ffAdeleExtension_ffAdeleNorm_of_algebraMap_norm_eq_prod
    [FiniteDimensional F L] (hF : IsFunctionField k F)
    (M : Type*) [Field M] [Algebra k M] [Algebra F M] [Algebra L M]
    [IsScalarTower k F M] [IsScalarTower k L M] [IsScalarTower F L M] [FiniteDimensional L M]
    {ι : Type*} [Fintype ι] (σ : ι → (M ≃ₐ[F] M))
    (hσ : ∀ y : L, algebraMap F M (Algebra.norm F y) = ∏ i, σ i (algebraMap L M y))
    (x : FunctionFieldAdeleRing k L) :
    let _ : FiniteDimensional F M := Module.Finite.trans L M
    ffAdeleExtension k F M (ffAdeleNorm k F L hF x) =
      ∏ i, ffAdeleEquiv k ((σ i).restrictScalars k) (ffAdeleExtension k L M x) := by
  let _ : FiniteDimensional F M := Module.Finite.trans L M
  ext R
  let P : Place k F := R.restrict k F
  let _ : Fintype {Q : Place k L // Q.restrict k F = P} := Fintype.ofFinite _
  let qOf : ι → {Q : Place k L // Q.restrict k F = P} := fun i ↦
    ⟨(R.map ((σ i).restrictScalars k).symm).restrict k L, by
      rw [(R.map ((σ i).restrictScalars k).symm).restrict_restrict (k₁ := k) (F₁ := L)]
      exact Place.restrict_map_restrictScalars R (σ i).symm⟩
  let hvalσ (i : ι) : ∀ z : M,
      R.valuation (((σ i).restrictScalars k) z) =
        (R.map ((σ i).restrictScalars k).symm).valuation z :=
    fun z ↦ by simp
  let fL : ((Q : {Q : Place k L // Q.restrict k F = P}) → Q.val.Completion) → R.Completion :=
    fun v ↦ P.completionExtension R rfl
      (∏ Q : {Q : Place k L // Q.restrict k F = P},
        (let _ := P.completionExtensionAlgebra Q.val Q.property
         Algebra.norm P.Completion (v Q)))
  let fR : ((Q : {Q : Place k L // Q.restrict k F = P}) → Q.val.Completion) → R.Completion :=
    fun v ↦ ∏ i : ι,
      Place.completionCongr (R.map ((σ i).restrictScalars k).symm) R ((σ i).restrictScalars k)
        (hvalσ i)
        ((qOf i).val.completionExtension (R.map ((σ i).restrictScalars k).symm) rfl (v (qOf i)))
  have hfL_cont : Continuous fL :=
    (P.continuous_completionExtension R rfl).comp <|
      continuous_finset_prod' Finset.univ fun Q _ ↦
        (continuous_norm_completionExtension P Q.val Q.property).comp (continuous_apply Q)
  have hfR_cont : Continuous fR :=
    continuous_finset_prod' Finset.univ fun i _ ↦
      ((Place.continuous_completionCongr (hvalσ i)).comp
        ((qOf i).val.continuous_completionExtension _ rfl)).comp (continuous_apply (qOf i))
  have heq : fL = fR :=
    (ffWeakApprox_denseRange (L := L) P).equalizer hfL_cont hfR_cont (funext fun y ↦ by
      simp only [Function.comp_apply, fL, fR]
      rw [← ffAlgebraMap_norm_eq_prod_norm hF P y,
        P.completionExtension_completionEmbedding R rfl, hσ y, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [(qOf i).val.completionExtension_completionEmbedding _ rfl]
      exact (Place.completionCongr_completionEmbedding (hvalσ i) (algebraMap L M y)).symm)
  have hval := congrFun heq (fun Q ↦ x Q.val)
  have hLHS : ffAdeleExtension k F M (ffAdeleNorm k F L hF x) R = fL (fun Q ↦ x Q.val) := by
    simp only [ffAdeleExtension_apply, ffAdeleNorm_apply, fL, P]
    rw [finprod_eq_prod_of_fintype]
  have hRHS : (∏ i, ffAdeleEquiv k ((σ i).restrictScalars k) (ffAdeleExtension k L M x)) R =
      fR (fun Q ↦ x Q.val) := by
    rw [show ((∏ i, ffAdeleEquiv k ((σ i).restrictScalars k) (ffAdeleExtension k L M x)) :
        FunctionFieldAdeleRing k M) R =
        ∏ i, (ffAdeleEquiv k ((σ i).restrictScalars k) (ffAdeleExtension k L M x)) R from
      map_prod (RestrictedProduct.evalMonoidHom _ R) _ _]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ffAdeleEquiv_apply, ffAdeleExtension_apply]
  rw [hLHS, hRHS, hval]

/-- In a finite Galois extension `L / F`, the adele norm extended back to `L` is the product of
the Galois conjugates. -/
theorem ffAdeleExtension_ffAdeleNorm [FiniteDimensional F L] [IsGalois F L]
    (hF : IsFunctionField k F) (x : FunctionFieldAdeleRing k L) :
    ffAdeleExtension k F L (ffAdeleNorm k F L hF x) =
      ∏ σ : L ≃ₐ[F] L, ffAdeleGaloisAction k F L σ x := by
  have h := ffAdeleExtension_ffAdeleNorm_of_algebraMap_norm_eq_prod k F L hF L
    (fun σ : L ≃ₐ[F] L ↦ σ)
    (fun y ↦ by simpa using Algebra.norm_eq_prod_automorphisms F y) x
  simpa [ffAdeleExtension_self, ffAdeleGaloisAction_apply] using h

/-- **The continuous relative norm of function-field ideles** `N_{L/F} : 𝕀_L →ₜ* 𝕀_F`. -/
noncomputable def ffIdeleNorm [FiniteDimensional F L] (hF : IsFunctionField k F) :
    FunctionFieldIdeleGroup k L →ₜ* FunctionFieldIdeleGroup k F where
  toMonoidHom := Units.map (ffAdeleNorm k F L hF)
  continuous_toFun := (continuous_ffAdeleNorm k F L hF).units_map _

variable {k F L} in
@[simp]
theorem coe_ffIdeleNorm [FiniteDimensional F L] (hF : IsFunctionField k F)
    (x : FunctionFieldIdeleGroup k L) :
    (ffIdeleNorm k F L hF x : FunctionFieldAdeleRing k F) = ffAdeleNorm k F L hF x := by
  rfl

@[simp]
theorem ffIdeleNorm_principal [FiniteDimensional F L] (hF : IsFunctionField k F) (x : Lˣ) :
    ffIdeleNorm k F L hF (functionFieldPrincipalIdeleHom (hF.finite_extension (E := L)) x) =
      functionFieldPrincipalIdeleHom hF (Algebra.normUnits F x) := by
  apply Units.ext
  simp only [coe_ffIdeleNorm, functionFieldPrincipalIdeleHom_def, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, ffAdeleNorm_functionFieldAdeleRingHom,
    Algebra.coe_normUnits]

@[simp]
theorem ffIdeleNorm_ffIdeleExtension [FiniteDimensional F L] (hF : IsFunctionField k F)
    (x : FunctionFieldIdeleGroup k F) :
    ffIdeleNorm k F L hF (ffIdeleExtension k F L x) = x ^ Module.finrank F L := by
  apply Units.ext
  rw [coe_ffIdeleNorm, coe_ffIdeleExtension, ffAdeleNorm_ffAdeleExtension,
    Units.val_pow_eq_pow_val]

@[simp]
theorem ffIdeleNorm_comp [FiniteDimensional F L] (hF : IsFunctionField k F)
    (M : Type*) [Field M] [Algebra k M] [Algebra F M] [Algebra L M]
    [IsScalarTower k F M] [IsScalarTower k L M] [IsScalarTower F L M] [FiniteDimensional L M] :
    let _ : FiniteDimensional F M := Module.Finite.trans L M
    (ffIdeleNorm k F L hF).comp (ffIdeleNorm k L M (hF.finite_extension (E := L))) =
      ffIdeleNorm k F M hF := by
  let _ : FiniteDimensional F M := Module.Finite.trans L M
  refine ContinuousMonoidHom.ext fun x ↦ Units.ext ?_
  exact congrFun (congrArg DFunLike.coe (ffAdeleNorm_comp k F L hF M))
    (x : FunctionFieldAdeleRing k M)

/-- The idele norm of a single-place idele at `Q ∣ P` is concentrated at `P` with coordinate
`N_{L_Q / F_P}(u)`. -/
theorem ffIdeleNorm_ofPlaceCompletionUnits [FiniteDimensional F L] (hF : IsFunctionField k F)
    (P : Place k F) (Q : Place k L) (hQ : Q.restrict k F = P) (u : Q.Completionˣ) :
    let _ := P.completionExtensionAlgebra Q hQ
    ffIdeleNorm k F L hF (ofPlaceCompletionUnits Q u) =
      ofPlaceCompletionUnits P (Algebra.normUnits P.Completion u) := by
  let _ := P.completionExtensionAlgebra Q hQ
  apply Units.ext
  ext P'
  rw [coe_ffIdeleNorm, ffAdeleNorm_apply]
  by_cases hPP' : P' = P
  · subst hPP'
    rw [ofPlaceCompletionUnits_val_same, finprod_eq_single _ ⟨Q, hQ⟩]
    · rw [ofPlaceCompletionUnits_val_same, Algebra.coe_normUnits]
    · rintro ⟨Q', hQ'⟩ hne
      have hne' : Q' ≠ Q := fun h ↦ hne (Subtype.ext h)
      rw [ofPlaceCompletionUnits_val_of_ne hne']
      let _ := P'.completionExtensionAlgebra Q' hQ'
      exact map_one (Algebra.norm P'.Completion)
  · rw [ofPlaceCompletionUnits_val_of_ne hPP']
    refine finprod_eq_one_of_forall_eq_one fun ⟨Q', hQ'⟩ ↦ ?_
    have hne : Q' ≠ Q := fun h ↦ hPP' (by rw [← hQ', h, hQ])
    rw [ofPlaceCompletionUnits_val_of_ne hne]
    let _ := P'.completionExtensionAlgebra Q' hQ'
    exact map_one (Algebra.norm P'.Completion)

/-- Transfer of a product-of-conjugates norm formula to ideles. -/
theorem ffIdeleExtension_ffIdeleNorm_of_algebraMap_norm_eq_prod
    [FiniteDimensional F L] (hF : IsFunctionField k F)
    (M : Type*) [Field M] [Algebra k M] [Algebra F M] [Algebra L M]
    [IsScalarTower k F M] [IsScalarTower k L M] [IsScalarTower F L M] [FiniteDimensional L M]
    {ι : Type*} [Fintype ι] (σ : ι → (M ≃ₐ[F] M))
    (hσ : ∀ y : L, algebraMap F M (Algebra.norm F y) = ∏ i, σ i (algebraMap L M y))
    (x : FunctionFieldIdeleGroup k L) :
    let _ : FiniteDimensional F M := Module.Finite.trans L M
    ffIdeleExtension k F M (ffIdeleNorm k F L hF x) =
      ∏ i, ffIdeleEquiv k ((σ i).restrictScalars k) (ffIdeleExtension k L M x) := by
  let _ : FiniteDimensional F M := Module.Finite.trans L M
  apply Units.ext
  rw [coe_ffIdeleExtension, coe_ffIdeleNorm,
    ffAdeleExtension_ffAdeleNorm_of_algebraMap_norm_eq_prod k F L hF M σ hσ, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [coe_ffIdeleEquiv, coe_ffIdeleExtension]

/-- In a finite Galois extension `L / F`, the idele norm extended back to `L` is the product of
the Galois conjugates. -/
theorem ffIdeleExtension_ffIdeleNorm [FiniteDimensional F L] [IsGalois F L]
    (hF : IsFunctionField k F) (x : FunctionFieldIdeleGroup k L) :
    ffIdeleExtension k F L (ffIdeleNorm k F L hF x) =
      ∏ σ : L ≃ₐ[F] L, ffIdeleGaloisAction k F L σ x := by
  apply Units.ext
  rw [coe_ffIdeleExtension, coe_ffIdeleNorm, ffAdeleExtension_ffAdeleNorm, Units.coe_prod]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [coe_ffIdeleGaloisAction]

/-- The relative idele norm preserves `ideleDegree`. -/
theorem ideleDegree_ffIdeleNorm [FiniteDimensional F L] (hF : IsFunctionField k F)
    (x : FunctionFieldIdeleGroup k L) :
    ideleDegree (ffIdeleNorm k F L hF x) = ideleDegree x := by
  classical
  have hL : IsFunctionField k L := hF.finite_extension (E := L)
  have hterm (P : Place k F) :
      (P.degree : ℤ) * P.completionPlace.ord ((ffIdeleNorm k F L hF x).val P) =
        ∑ᶠ Q : {Q : Place k L // Q.restrict k F = P},
          (Q.val.degree : ℤ) * Q.val.completionPlace.ord (x.val Q.val) := by
    let _ : Fintype {Q : Place k L // Q.restrict k F = P} := Fintype.ofFinite _
    have _ : IsNonarchimedeanLocalField P.Completion := isNonarchimedeanLocalField_completion hF P
    rw [coe_ffIdeleNorm, ffAdeleNorm_apply, finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype]
    have hne : ∀ Q : {Q : Place k L // Q.restrict k F = P},
        (let _ := P.completionExtensionAlgebra Q.val Q.property
         Algebra.norm P.Completion (x.val Q.val)) ≠ 0 := by
      intro Q
      let _ := P.completionExtensionAlgebra Q.val Q.property
      have h0 : x.val Q.val ≠ 0 := left_ne_zero_of_mul_eq_one
        (congrArg (fun a : FunctionFieldAdeleRing k L ↦ a Q.val) x.val_inv)
      have _ : FiniteDimensional P.Completion Q.val.Completion :=
        P.finiteDimensional_completion Q.val Q.property
      exact Algebra.norm_ne_zero_iff.mpr h0
    rw [P.completionPlace.ord_prod Finset.univ (fun Q _ ↦ hne Q), Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    let _ := P.completionExtensionAlgebra Q.val Q.property
    have _ : IsNonarchimedeanLocalField Q.val.Completion :=
      isNonarchimedeanLocalField_completion hL Q.val
    have _ : ValuativeExtension P.Completion Q.val.Completion :=
      completionValuativeExtension P Q.val Q.property
    have _ : FiniteDimensional P.Completion Q.val.Completion :=
      P.finiteDimensional_completion Q.val Q.property
    have h0 : x.val Q.val ≠ 0 := left_ne_zero_of_mul_eq_one
      (congrArg (fun a : FunctionFieldAdeleRing k L ↦ a Q.val) x.val_inv)
    let uQ : Q.val.Completionˣ := Units.mk0 (x.val Q.val) h0
    have hord := toAdd_normalizedValuation_norm (K := P.Completion) (L := Q.val.Completion) uQ
    rw [toAdd_normalizedValuation_completion P, toAdd_normalizedValuation_completion Q.val,
      Algebra.coe_normUnits, Units.val_mk0, inertiaDegree_completion P Q.val Q.property] at hord
    have hdeg := Place.degree_eq_degree_restrict_mul_relativeDegree k F Q.val
    rw [Q.property] at hdeg
    rw [hord, hdeg]
    push_cast
    ring
  rw [ideleDegree_def, ideleDegree_def]
  have hsupp_x := hasFiniteSupport_completionOrd_mul_degree x
  have hsupp_n := hasFiniteSupport_completionOrd_mul_degree (ffIdeleNorm k F L hF x)
  let S : Finset (Place k F) :=
    hsupp_n.toFinset ∪ (hsupp_x.image (fun Q : Place k L ↦ Q.restrict k F)).toFinset
  let T : Finset (Place k L) :=
    S.biUnion fun P ↦ (Place.finite_setOf_restrict_eq (k' := k) (F' := L) k F P).toFinset
  rw [finsum_eq_sum_of_support_subset _ (s := S) (fun P hP ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp_n.mem_toFinset.mpr hP)))]
  rw [finsum_eq_sum_of_support_subset _ (s := T) (fun Q hQ ↦ by
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨Q.restrict k F, ?_, ?_⟩)
    · exact Finset.mem_union_right _
        ((hsupp_x.image (fun Q : Place k L ↦ Q.restrict k F)).mem_toFinset.mpr ⟨Q, hQ, rfl⟩)
    · exact (Place.finite_setOf_restrict_eq (k' := k) (F' := L) k F _).mem_toFinset.mpr rfl)]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [hterm P]
    let _ : Fintype {Q : Place k L // Q.restrict k F = P} := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype]
    let hfin := Place.finite_setOf_restrict_eq (k' := k) (F' := L) k F P
    let e : {Q : Place k L // Q.restrict k F = P} ≃ hfin.toFinset :=
      Equiv.subtypeEquivRight fun Q ↦ hfin.mem_toFinset.symm
    let g : Place k L → ℤ := fun Q ↦ (Q.degree : ℤ) * Q.completionPlace.ord (x.val Q)
    exact (Fintype.sum_equiv e _ (fun Q ↦ g Q.val) fun _ ↦ rfl).trans
      (Finset.sum_coe_sort hfin.toFinset g)
  · intro P₁ _ P₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro Q h1 h2
    have e1 := (Place.finite_setOf_restrict_eq (k' := k) (F' := L) k F P₁).mem_toFinset.mp h1
    have e2 := (Place.finite_setOf_restrict_eq (k' := k) (F' := L) k F P₂).mem_toFinset.mp h2
    exact hne (e1.symm.trans e2)

end Norm

/-! ### Function-field idele class group and its relative norm -/

section IdeleClass

variable {k F L : Type*} [Field k] [Field F] [Algebra k F]

/-- The subgroup of principal ideles `Fˣ ↪ 𝕀_F`. -/
noncomputable abbrev principalIdeleSubgroup (hF : IsFunctionField k F) :
    Subgroup (FunctionFieldIdeleGroup k F) :=
  (functionFieldPrincipalIdeleHom hF).range

/-- The idele class group `C_F = 𝕀_F / Fˣ` of a global function field `F / k`. -/
abbrev FunctionFieldIdeleClassGroup (hF : IsFunctionField k F) : Type _ :=
  FunctionFieldIdeleGroup k F ⧸ principalIdeleSubgroup hF

variable [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]

/-- Continuous extension homomorphism of idele class groups `C_F →ₜ* C_L`. -/
noncomputable def ffIdeleClassExtension [FiniteDimensional F L] (hF : IsFunctionField k F) :
    FunctionFieldIdeleClassGroup hF →ₜ*
      FunctionFieldIdeleClassGroup (hF.finite_extension (E := L)) :=
  ContinuousMonoidHom.quotientLift
    ((Subgroup.quotientMkContinuousMonoidHom _).comp (ffIdeleExtension k F L))
    (principalIdeleSubgroup hF) (by
      rintro _ ⟨x, rfl⟩
      simp)

@[simp]
theorem ffIdeleClassExtension_mk [FiniteDimensional F L] (hF : IsFunctionField k F)
    (x : FunctionFieldIdeleGroup k F) :
    ffIdeleClassExtension hF (x : FunctionFieldIdeleClassGroup hF) =
      (ffIdeleExtension k F L x : FunctionFieldIdeleClassGroup (hF.finite_extension (E := L))) := by
  simp [ffIdeleClassExtension]

/-- Continuous relative norm of idele class groups `N_{L/F} : C_L →ₜ* C_F`. -/
noncomputable def ffIdeleClassNorm [Finite k] [FiniteDimensional F L] (hF : IsFunctionField k F) :
    FunctionFieldIdeleClassGroup (hF.finite_extension (E := L)) →ₜ*
      FunctionFieldIdeleClassGroup hF :=
  ContinuousMonoidHom.quotientLift
    ((Subgroup.quotientMkContinuousMonoidHom _).comp (ffIdeleNorm k F L hF))
    (principalIdeleSubgroup (hF.finite_extension (E := L))) (by
      rintro _ ⟨x, rfl⟩
      simp)

@[simp]
theorem ffIdeleClassNorm_mk [Finite k] [FiniteDimensional F L] (hF : IsFunctionField k F)
    (x : FunctionFieldIdeleGroup k L) :
    ffIdeleClassNorm hF (x : FunctionFieldIdeleClassGroup (hF.finite_extension (E := L))) =
      (ffIdeleNorm k F L hF x : FunctionFieldIdeleClassGroup hF) := by
  simp [ffIdeleClassNorm]

theorem range_ffIdeleClassNorm [Finite k] [FiniteDimensional F L] (hF : IsFunctionField k F) :
    (ffIdeleClassNorm (L := L) hF).toMonoidHom.range =
      (ffIdeleNorm k F L hF).toMonoidHom.range.map
        (QuotientGroup.mk' (principalIdeleSubgroup hF)) := by
  ext c
  constructor
  · rintro ⟨y, rfl⟩
    induction y using QuotientGroup.induction_on with
    | H x => exact ⟨ffIdeleNorm k F L hF x, ⟨x, rfl⟩, (ffIdeleClassNorm_mk hF x).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, ffIdeleClassNorm_mk hF x⟩

theorem index_range_ffIdeleClassNorm [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) :
    (ffIdeleClassNorm (L := L) hF).toMonoidHom.range.index =
      (principalIdeleSubgroup hF ⊔ (ffIdeleNorm k F L hF).toMonoidHom.range).index := by
  rw [range_ffIdeleClassNorm, Subgroup.index_map_mk'_eq_index_sup, sup_comm]

@[simp]
theorem ffIdeleClassNorm_ffIdeleClassExtension [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) (c : FunctionFieldIdeleClassGroup hF) :
    ffIdeleClassNorm (L := L) hF (ffIdeleClassExtension hF c) = c ^ Module.finrank F L := by
  induction c using QuotientGroup.induction_on with
  | H x =>
    rw [ffIdeleClassExtension_mk, ffIdeleClassNorm_mk, ffIdeleNorm_ffIdeleExtension,
      ← QuotientGroup.mk_pow]

@[simp]
theorem ffIdeleClassNorm_comp [Finite k] [FiniteDimensional F L] (hF : IsFunctionField k F)
    (M : Type*) [Field M] [Algebra k M] [Algebra F M] [Algebra L M]
    [IsScalarTower k F M] [IsScalarTower k L M] [IsScalarTower F L M] [FiniteDimensional L M] :
    let _ : FiniteDimensional F M := Module.Finite.trans L M
    (ffIdeleClassNorm (L := L) hF).comp
        (ffIdeleClassNorm (L := M) (hF.finite_extension (E := L))) =
      ffIdeleClassNorm (L := M) hF := by
  let _ : FiniteDimensional F M := Module.Finite.trans L M
  ext c
  induction c using QuotientGroup.induction_on with
  | H x =>
    simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply, ffIdeleClassNorm_mk]
    exact congrArg (fun y : FunctionFieldIdeleGroup k F ↦
      (y : FunctionFieldIdeleClassGroup hF))
      (DFunLike.congr_fun (ffIdeleNorm_comp k F L hF M) x)

theorem range_ffIdeleClassNorm_le_of_algHom [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) {M : Type*} [Field M] [Algebra k M] [Algebra F M]
    [IsScalarTower k F M] [FiniteDimensional F M] (f : L →ₐ[F] M) :
    (ffIdeleClassNorm (L := M) hF).toMonoidHom.range ≤
      (ffIdeleClassNorm (L := L) hF).toMonoidHom.range := by
  let _ : Algebra L M := f.toRingHom.toAlgebra
  have _ : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have _ : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k F L, ← IsScalarTower.algebraMap_apply F L M,
      IsScalarTower.algebraMap_apply k F M]
  have _ : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite F L M
  rintro _ ⟨y, rfl⟩
  exact ⟨ffIdeleClassNorm (L := M) (hF.finite_extension (E := L)) y,
    DFunLike.congr_fun (ffIdeleClassNorm_comp (L := L) hF M) y⟩

theorem range_ffIdeleClassNorm_eq_of_algEquiv [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) {M : Type*} [Field M] [Algebra k M] [Algebra F M]
    [IsScalarTower k F M] [FiniteDimensional F M] (e : L ≃ₐ[F] M) :
    (ffIdeleClassNorm (L := L) hF).toMonoidHom.range =
      (ffIdeleClassNorm (L := M) hF).toMonoidHom.range :=
  le_antisymm (range_ffIdeleClassNorm_le_of_algHom hF e.symm.toAlgHom)
    (range_ffIdeleClassNorm_le_of_algHom hF e.toAlgHom)

/-- Transport of idele class groups along a `k`-algebra isomorphism `e : E ≃ₐ[k] E'`. -/
noncomputable def ffIdeleClassEquiv {E E' : Type*} [Field E] [Field E'] [Algebra k E]
    [Algebra k E'] (hE : IsFunctionField k E) (hE' : IsFunctionField k E') (e : E ≃ₐ[k] E') :
    FunctionFieldIdeleClassGroup hE ≃* FunctionFieldIdeleClassGroup hE' :=
  QuotientGroup.congr (principalIdeleSubgroup hE) (principalIdeleSubgroup hE')
    (ffIdeleEquiv k e) (by
      ext y
      simp only [Subgroup.mem_map, MonoidHom.mem_range, principalIdeleSubgroup]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨Units.map (e : E →* E') x, (Units.ext ?_).symm⟩
        simp only [coe_ffIdeleEquiv, functionFieldPrincipalIdeleHom_def, Units.coe_map,
          RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
          ffAdeleEquiv_functionFieldAdeleRingHom k hE e]
      · rintro ⟨x, rfl⟩
        refine ⟨functionFieldPrincipalIdeleHom hE (Units.map (e.symm : E' →* E) x),
          ⟨_, rfl⟩, ?_⟩
        apply Units.ext
        simp only [coe_ffIdeleEquiv, functionFieldPrincipalIdeleHom_def, Units.coe_map,
          RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
          ffAdeleEquiv_functionFieldAdeleRingHom k hE e, AlgEquiv.apply_symm_apply])

@[simp]
theorem ffIdeleClassEquiv_mk {E E' : Type*} [Field E] [Field E'] [Algebra k E] [Algebra k E']
    (hE : IsFunctionField k E) (hE' : IsFunctionField k E') (e : E ≃ₐ[k] E')
    (x : FunctionFieldIdeleGroup k E) :
    ffIdeleClassEquiv hE hE' e (x : FunctionFieldIdeleClassGroup hE) =
      (ffIdeleEquiv k e x : FunctionFieldIdeleClassGroup hE') := by
  rfl

/-- The Galois action of `L ≃ₐ[F] L` on the idele class group `C_L`. -/
@[instance_reducible]
noncomputable def ffIdeleClassMulDistribMulAction (hL : IsFunctionField k L) :
    MulDistribMulAction (L ≃ₐ[F] L) (FunctionFieldIdeleClassGroup hL) :=
  MulDistribMulAction.compHom (FunctionFieldIdeleClassGroup hL)
    { toFun := fun σ ↦ ffIdeleClassEquiv hL hL (σ.restrictScalars k)
      map_one' := MulEquiv.ext fun c ↦ by
        induction c using QuotientGroup.induction_on with
        | H x =>
          change ffIdeleClassEquiv hL hL ((1 : L ≃ₐ[F] L).restrictScalars k) x = x
          rw [ffIdeleClassEquiv_mk, ← ffIdeleGaloisAction_apply (F := F), map_one]
          rfl
      map_mul' := fun σ τ ↦ MulEquiv.ext fun c ↦ by
        induction c using QuotientGroup.induction_on with
        | H x =>
          change ffIdeleClassEquiv hL hL ((σ * τ).restrictScalars k) x =
            ffIdeleClassEquiv hL hL (σ.restrictScalars k)
              (ffIdeleClassEquiv hL hL (τ.restrictScalars k) x)
          simp only [ffIdeleClassEquiv_mk, ← ffIdeleGaloisAction_apply (F := F), map_mul]
          rfl }

@[simp]
theorem ffIdeleClass_smul_mk (hL : IsFunctionField k L) (σ : L ≃ₐ[F] L)
    (x : FunctionFieldIdeleGroup k L) :
    let _ := ffIdeleClassMulDistribMulAction (F := F) hL
    σ • (x : FunctionFieldIdeleClassGroup hL) =
      (ffIdeleGaloisAction k F L σ x : FunctionFieldIdeleClassGroup hL) := by
  change ffIdeleClassEquiv hL hL (σ.restrictScalars k) x = _
  rw [ffIdeleClassEquiv_mk, ffIdeleGaloisAction_apply]

end IdeleClass

/-- The idele class group `C_L` as a `ℤ[Gal(L/F)]`-representation. -/
noncomputable abbrev ffIdeleClassRep {k F L : Type} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    (hL : IsFunctionField k L) : Rep ℤ (L ≃ₐ[F] L) :=
  let _ := ffIdeleClassMulDistribMulAction (F := F) hL
  Rep.ofMulDistribMulAction (L ≃ₐ[F] L) (FunctionFieldIdeleClassGroup hL)

/-! ### Semilocal Galois representations, adele localization homs, and Shapiro cohomology -/

section SemilocalRep

section AdeleSemilocal

variable {k F L : Type*} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]

/-- Under `ffSemilocalEquiv`, `id ⊗ σ` permutes completions via `Place.completionCongr`. -/
theorem ffSemilocalEquiv_baseChangeAutHom [FiniteDimensional F L] (hF : IsFunctionField k F)
    (P : Place k F) (σ : L ≃ₐ[F] L)
    {Q Q' : {Q : Place k L // Q.restrict k F = P}} (h : Q'.val = σ • Q.val)
    (z : P.Completion ⊗[F] L) :
    let _ : ∀ Q₀ : {Q₀ : Place k L // Q₀.restrict k F = P},
        Algebra P.Completion Q₀.val.Completion :=
      fun Q₀ ↦ P.completionExtensionAlgebra Q₀.val Q₀.property
    ffSemilocalEquiv (L := L) hF P
        (Algebra.TensorProduct.baseChangeAutHom P.Completion L σ z) Q' =
      Place.completionCongr Q.val Q'.val (σ.restrictScalars k)
        (fun x ↦ by rw [h]; exact Place.valuation_smul_apply σ Q.val x)
        (ffSemilocalEquiv (L := L) hF P z Q) := by
  let _ : ∀ Q₀ : {Q₀ : Place k L // Q₀.restrict k F = P},
      Algebra P.Completion Q₀.val.Completion :=
    fun Q₀ ↦ P.completionExtensionAlgebra Q₀.val Q₀.property
  dsimp only
  have hval : ∀ x : L, Q'.val.valuation ((σ.restrictScalars k) x) = Q.val.valuation x := fun x ↦ by
    rw [h]
    exact Place.valuation_smul_apply σ Q.val x
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    rw [Algebra.TensorProduct.baseChangeAutHom_tmul, ffSemilocalEquiv_tmul,
      ffSemilocalEquiv_tmul, map_mul]
    congr 1
    · have hcomp : ((Place.completionCongr Q.val Q'.val (σ.restrictScalars k) hval).toRingHom).comp
          (P.completionExtension Q.val Q.property) = P.completionExtension Q'.val Q'.property := by
        refine P.eq_completionExtension_of_continuous Q'.val Q'.property
          ((Place.continuous_completionCongr hval).comp
              (P.continuous_completionExtension Q.val Q.property))
          fun y ↦ ?_
        rw [RingHom.comp_apply, P.completionExtension_completionEmbedding]
        exact (Place.completionCongr_completionEmbedding hval (algebraMap F L y)).trans
          (congrArg Q'.val.completionEmbedding (σ.commutes y))
      exact (RingHom.congr_fun hcomp a).symm
    · exact (Place.completionCongr_completionEmbedding hval x).symm
  | add x y hx hy => simp [map_add, hx, hy]

/-- Semilocal component map `𝔸_L →+* P.Completion ⊗[F] L` above a place `P` of `F`. -/
noncomputable def ffAdeleSemilocalHom [FiniteDimensional F L] (hF : IsFunctionField k F)
    (P : Place k F) : FunctionFieldAdeleRing k L →+* P.Completion ⊗[F] L := by
  let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P}, Algebra P.Completion Q.val.Completion :=
    fun Q ↦ P.completionExtensionAlgebra Q.val Q.property
  exact (ffSemilocalEquiv (L := L) hF P).symm.toRingHom.comp
    (RingHom.pi fun Q : {Q : Place k L // Q.restrict k F =
        P} ↦ RestrictedProduct.evalRingHom _ Q.val)

@[simp]
theorem ffSemilocalEquiv_ffAdeleSemilocalHom [FiniteDimensional F L] (hF : IsFunctionField k F)
    (P : Place k F) (a : FunctionFieldAdeleRing k L)
    (Q : {Q : Place k L // Q.restrict k F = P}) :
    let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F =
        P}, Algebra P.Completion Q'.val.Completion :=
      fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
    ffSemilocalEquiv (L := L) hF P (ffAdeleSemilocalHom (L := L) hF P a) Q = a Q.val := by
  let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F = P}, Algebra P.Completion Q'.val.Completion :=
    fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
  dsimp only
  change ffSemilocalEquiv (L := L) hF P
    ((ffSemilocalEquiv (L := L) hF P).symm
      (RingHom.pi (fun Q' : {Q' : Place k L // Q'.restrict k F = P} ↦
        RestrictedProduct.evalRingHom _ Q'.val) a)) Q = a Q.val
  rw [AlgEquiv.apply_symm_apply]
  rfl

@[simp]
theorem ffAdeleSemilocalHom_functionFieldAdeleRingHom [FiniteDimensional F L]
    (hF : IsFunctionField k F) (P : Place k F) (x : L) :
    ffAdeleSemilocalHom (L := L) hF P
        (functionFieldAdeleRingHom (hF.finite_extension (E := L)) x) =
      (1 : P.Completion) ⊗ₜ[F] x := by
  let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P}, Algebra P.Completion Q.val.Completion :=
    fun Q ↦ P.completionExtensionAlgebra Q.val Q.property
  apply (ffSemilocalEquiv (L := L) hF P).injective
  funext Q
  rw [ffSemilocalEquiv_ffAdeleSemilocalHom, ffSemilocalEquiv_tmul, map_one, one_mul,
    functionFieldAdeleRingHom_apply]

theorem ffAdeleSemilocalHom_ffAdeleExtension [FiniteDimensional F L] (hF : IsFunctionField k F)
    (P : Place k F) (M : Type*) [Field M] [Algebra k M] [Algebra F M] [Algebra L M]
    [IsScalarTower k F M] [IsScalarTower k L M] [IsScalarTower F L M] [FiniteDimensional L M]
    (a : FunctionFieldAdeleRing k L) :
    let _ : FiniteDimensional F M := Module.Finite.trans L M
    ffAdeleSemilocalHom (L := M) hF P (ffAdeleExtension k L M a) =
      Algebra.TensorProduct.map (AlgHom.id P.Completion P.Completion)
        (IsScalarTower.toAlgHom F L M) (ffAdeleSemilocalHom (L := L) hF P a) := by
  let _ : FiniteDimensional F M := Module.Finite.trans L M
  let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P}, Algebra P.Completion Q.val.Completion :=
    fun Q ↦ P.completionExtensionAlgebra Q.val Q.property
  let _ : ∀ R : {R : Place k M // R.restrict k F = P}, Algebra P.Completion R.val.Completion :=
    fun R ↦ P.completionExtensionAlgebra R.val R.property
  apply (ffSemilocalEquiv (L := M) hF P).injective
  funext R
  rw [ffSemilocalEquiv_ffAdeleSemilocalHom, ffAdeleExtension_apply]
  set z := ffAdeleSemilocalHom (L := L) hF P a
  let Q₀ : {Q : Place k L // Q.restrict k F = P} :=
    ⟨R.val.restrict k L, by rw [R.val.restrict_restrict (k₁ := k) (F₁ := L), R.property]⟩
  have hz : ffSemilocalEquiv (L := L) hF P z Q₀ = a Q₀.val :=
    ffSemilocalEquiv_ffAdeleSemilocalHom hF P a Q₀
  rw [← hz]
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ffSemilocalEquiv_tmul,
      ffSemilocalEquiv_tmul, map_mul, Q₀.val.completionExtension_completionEmbedding R.val rfl]
    congr 1
    exact RingHom.congr_fun (Place.completionExtension_comp P Q₀.val Q₀.property R.val rfl) c
  | add x y hx hy => simp [map_add, hx, hy]

theorem ffAdeleSemilocalHom_ffAdeleGaloisAction [FiniteDimensional F L]
    (hF : IsFunctionField k F) (P : Place k F) (σ : L ≃ₐ[F] L)
    (a : FunctionFieldAdeleRing k L) :
    ffAdeleSemilocalHom (L := L) hF P (ffAdeleGaloisAction k F L σ a) =
      Algebra.TensorProduct.baseChangeAutHom P.Completion L σ
        (ffAdeleSemilocalHom (L := L) hF P a) := by
  let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P}, Algebra P.Completion Q.val.Completion :=
    fun Q ↦ P.completionExtensionAlgebra Q.val Q.property
  apply (ffSemilocalEquiv (L := L) hF P).injective
  funext Q
  let Q' : {Q : Place k L // Q.restrict k F = P} :=
    ⟨Q.val.map (σ.symm.restrictScalars k), by
      rw [Place.restrict_map_restrictScalars Q.val σ.symm, Q.property]⟩
  have hQ : Q.val = σ • Q'.val := by
    rw [Place.smul_eq_map]
    exact (Place.map_map_symm (σ.restrictScalars k) Q.val).symm
  rw [ffSemilocalEquiv_baseChangeAutHom hF P σ hQ, ffSemilocalEquiv_ffAdeleSemilocalHom,
    ffSemilocalEquiv_ffAdeleSemilocalHom, ffAdeleGaloisAction_apply, ffAdeleEquiv_apply]
  rfl

end AdeleSemilocal

section Coinduction

variable {k F : Type} [Field k] [Field F] [Algebra k F] {L : Type} [Field L]
  [Algebra k L] [Algebra F L] [IsScalarTower k F L] (P : Place k F)

/-- Decomposition homomorphism from the place stabilizer `MulAction.stabilizer (L ≃ₐ[F] L) Q`
into the local Galois group `Q.Completion ≃ₐ[P.Completion] Q.Completion`. -/
noncomputable def ffStabilizerDecompositionHom [Algebra.IsIntegral F L]
    (Q : Place k L) (hQ : Q.restrict k F = P) :
    let _ := P.completionExtensionAlgebra Q hQ
    MulAction.stabilizer (L ≃ₐ[F] L) Q →* (Q.Completion ≃ₐ[P.Completion] Q.Completion) :=
  let _ := P.completionExtensionAlgebra Q hQ
  (completionDecompositionHom P Q hQ).comp
    (MulEquiv.subgroupCongr (Place.stabilizer_eq_decompositionSubgroup (F := F) Q)).toMonoidHom

theorem ffStabilizerDecompositionHom_bijective [FiniteDimensional F L] [IsGalois F L]
    (Q : Place k L) (hQ : Q.restrict k F = P) :
    let _ := P.completionExtensionAlgebra Q hQ
    Function.Bijective (ffStabilizerDecompositionHom P Q hQ) := by
  let _ := P.completionExtensionAlgebra Q hQ
  exact ⟨(completionDecompositionHom_injective P Q hQ).comp (MulEquiv.injective _),
    (completionDecompositionHom_surjective P Q hQ).comp (MulEquiv.surjective _)⟩

/-- The stabilizer decomposition isomorphism
`MulAction.stabilizer (L ≃ₐ[F] L) Q ≃* (Q.Completion ≃ₐ[P.Completion] Q.Completion)`. -/
@[expose] noncomputable def ffStabilizerDecompositionEquiv [FiniteDimensional F L] [IsGalois F L]
    (Q : Place k L) (hQ : Q.restrict k F = P) :
    let _ := P.completionExtensionAlgebra Q hQ
    MulAction.stabilizer (L ≃ₐ[F] L) Q ≃* (Q.Completion ≃ₐ[P.Completion] Q.Completion) :=
  let _ := P.completionExtensionAlgebra Q hQ
  MulEquiv.ofBijective (ffStabilizerDecompositionHom P Q hQ)
    (ffStabilizerDecompositionHom_bijective P Q hQ)

variable (L) in
/-- Semilocal units `(P.Completion ⊗[F] L)ˣ` as a `ℤ[Aut(L/F)]`-representation. -/
noncomputable abbrev ffSemilocalUnitsRep : Rep ℤ (L ≃ₐ[F] L) :=
  Rep.res (Algebra.TensorProduct.baseChangeAutHom P.Completion L)
    (Rep.ofAlgebraAutOnUnits P.Completion (P.Completion ⊗[F] L))

/-- The local units `Q.Completionˣ` as a representation of the stabilizer of `Q`. -/
noncomputable abbrev ffDecompositionUnitsRep [Algebra.IsIntegral F L]
    (Q : Place k L) (hQ : Q.restrict k F = P) :
    Rep ℤ (MulAction.stabilizer (L ≃ₐ[F] L) Q) :=
  let _ := P.completionExtensionAlgebra Q hQ
  Rep.res (ffStabilizerDecompositionHom P Q hQ)
    (Rep.ofAlgebraAutOnUnits P.Completion Q.Completion)

private noncomputable def ffSemilocalUnitsComponent [FiniteDimensional F L]
    (hF : IsFunctionField k F) (Q : Place k L) (hQ : Q.restrict k F = P) :
    Rep.res (MulAction.stabilizer (L ≃ₐ[F] L) Q).subtype (ffSemilocalUnitsRep L P) ⟶
      ffDecompositionUnitsRep P Q hQ :=
  let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F = P}, Algebra P.Completion Q'.val.Completion :=
    fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
  Rep.ofHom ⟨(Units.map ((Pi.evalMonoidHom
      (fun Q' : {Q' : Place k L // Q'.restrict k F = P} ↦ Q'.val.Completion) ⟨Q, hQ⟩).comp
      (ffSemilocalEquiv (L := L) hF P : P.Completion ⊗[F] L →* _))).toAdditive.toIntLinearMap,
    fun d ↦ LinearMap.ext fun y ↦ Additive.toMul.injective <| Units.ext <| by
      let σ : L ≃ₐ[F] L := d
      have hstab : Q = σ • Q := (MulAction.mem_stabilizer_iff.mp d.property).symm
      have hval : ∀ x : L, Q.valuation ((σ.restrictScalars k) x) = Q.valuation x := fun x ↦ by
        conv_lhs => rw [hstab]
        exact Place.valuation_smul_apply σ Q x
      exact (ffSemilocalEquiv_baseChangeAutHom hF P σ (Q := ⟨Q, hQ⟩) (Q' := ⟨Q, hQ⟩)
        hstab _).trans (completionCongr_eq_completionDecompositionHom P Q hQ
          (MulEquiv.subgroupCongr (Place.stabilizer_eq_decompositionSubgroup (F := F) Q) d)
          hval _)⟩

/-- Coinduction morphism from semilocal units to `Coind_{D_Q}^G L_Qˣ`. -/
noncomputable def ffSemilocalUnitsToCoind [FiniteDimensional F L] (hF : IsFunctionField k F)
    (Q : Place k L) (hQ : Q.restrict k F = P) :
    ffSemilocalUnitsRep L P ⟶
      Rep.coind (MulAction.stabilizer (L ≃ₐ[F] L) Q).subtype
        (ffDecompositionUnitsRep P Q hQ) :=
  Rep.resCoindToHom _ _ _ (ffSemilocalUnitsComponent P hF Q hQ)

theorem ffSemilocalUnitsToCoind_apply [FiniteDimensional F L] (hF : IsFunctionField k F)
    (Q : Place k L) (hQ : Q.restrict k F = P)
    (y : (P.Completion ⊗[F] L)ˣ) (g : L ≃ₐ[F] L) :
    let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F =
        P}, Algebra P.Completion Q'.val.Completion :=
      fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
    ((Additive.toMul (α := Q.Completionˣ)
      (((ffSemilocalUnitsToCoind P hF Q hQ).hom (Additive.ofMul y)).val g) : Q.Completionˣ) :
        Q.Completion) =
      ffSemilocalEquiv (L := L) hF P
        (Algebra.TensorProduct.baseChangeAutHom P.Completion L g y) ⟨Q, hQ⟩ := by
  dsimp only
  rfl

private theorem ffSemilocalUnitsToCoind_bijective [FiniteDimensional F L] [IsGalois F L]
    (hF : IsFunctionField k F) (Q : Place k L) (hQ : Q.restrict k F = P) :
    Function.Bijective (ffSemilocalUnitsToCoind P hF Q hQ).hom := by
  let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F = P}, Algebra P.Completion Q'.val.Completion :=
    fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
  exact TauCeti.resCoindToHom_bijective_of_transport
    (p := fun i : {Q' : Place k L // Q'.restrict k F = P} ↦ i.val)
    (w := ⟨Q, hQ⟩) (M := fun i ↦ i.val.Completionˣ)
    (T := fun g i j h ↦ (Units.mapEquiv (Place.completionCongr i.val j.val (g.restrictScalars k)
      (fun x ↦ by rw [h]; exact Place.valuation_smul_apply g i.val x)).toMulEquiv).toEquiv)
    (ffSemilocalUnitsComponent P hF Q hQ)
    (Additive.toMul.trans
      ((Units.mapEquiv (ffSemilocalEquiv (L := L) hF P).toMulEquiv).trans
        MulEquiv.piUnits).toEquiv)
    (fun g y i j h ↦ Units.ext (ffSemilocalEquiv_baseChangeAutHom hF P g h
      (Additive.toMul (α := (P.Completion ⊗[F] L)ˣ) y).val))
    Additive.toMul (fun _ ↦ Units.ext rfl)
    (fun Q' ↦ by
      obtain ⟨g, hg⟩ := Place.exists_smul_eq_of_restrict_eq (F := F) (Q'.property.trans hQ.symm)
      exact ⟨g, hg.symm⟩)
    (fun g ↦ ⟨⟨g⁻¹ • Q, by rw [Place.restrict_smul, hQ]⟩, by simp⟩)

/-- Coinduction isomorphism for semilocal units `(P.Completion ⊗[F] L)ˣ ≅ Coind_{D_Q}^{G} L_Qˣ`. -/
noncomputable def ffSemilocalUnitsCoindIso [FiniteDimensional F L] [IsGalois F L]
    (hF : IsFunctionField k F) (Q : Place k L) (hQ : Q.restrict k F = P) :
    ffSemilocalUnitsRep L P ≅
      Rep.coind (MulAction.stabilizer (L ≃ₐ[F] L) Q).subtype
        (ffDecompositionUnitsRep P Q hQ) :=
  Rep.mkIso ((ffSemilocalUnitsToCoind P hF Q hQ).hom.ofBijective
    (ffSemilocalUnitsToCoind_bijective P hF Q hQ))

@[simp]
theorem ffSemilocalUnitsCoindIso_hom [FiniteDimensional F L] [IsGalois F L]
    (hF : IsFunctionField k F) (Q : Place k L) (hQ : Q.restrict k F = P) :
    (ffSemilocalUnitsCoindIso P hF Q hQ).hom = ffSemilocalUnitsToCoind P hF Q hQ := by
  rfl

section IntegralUnits

variable (L)

/-- Semilocal integral units: units of `P.Completion ⊗[F] L` whose coordinates all lie in the
local unit group `U(Q.Completion, 0)`. -/
noncomputable def ffSemilocalIntegralUnits [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) : Subgroup (P.Completion ⊗[F] L)ˣ := by
  let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P}, Algebra P.Completion Q.val.Completion :=
    fun Q ↦ P.completionExtensionAlgebra Q.val Q.property
  have _ : ∀ Q : {Q : Place k L // Q.restrict k F = P},
      IsNonarchimedeanLocalField Q.val.Completion :=
    fun Q ↦ isNonarchimedeanLocalField_completion (hF.finite_extension (E := L)) Q.val
  exact ⨅ Q : {Q : Place k L // Q.restrict k F = P},
    (TauCeti.unitFiltration Q.val.Completion 0).comap
      (Units.map ((Pi.evalMonoidHom (fun Q' : {Q' : Place k L // Q'.restrict k F = P} ↦
        Q'.val.Completion) Q).comp (ffSemilocalEquiv (L := L) hF P : _ →* _)))

theorem mem_ffSemilocalIntegralUnits_iff [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) (y : (P.Completion ⊗[F] L)ˣ) :
    y ∈ ffSemilocalIntegralUnits L P hF ↔
      ∀ Q : {Q : Place k L // Q.restrict k F = P},
        let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F = P},
            Algebra P.Completion Q'.val.Completion :=
          fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
        Valued.v (ffSemilocalEquiv (L := L) hF P y Q) = 1 := by
  let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P}, Algebra P.Completion Q.val.Completion :=
    fun Q ↦ P.completionExtensionAlgebra Q.val Q.property
  have _ : ∀ Q : {Q : Place k L // Q.restrict k F = P},
      IsNonarchimedeanLocalField Q.val.Completion :=
    fun Q ↦ isNonarchimedeanLocalField_completion (hF.finite_extension (E := L)) Q.val
  simp only [ffSemilocalIntegralUnits, Subgroup.mem_iInf, Subgroup.mem_comap,
    mem_unitFiltration_zero_completion_iff, Units.coe_map, MonoidHom.coe_comp,
    Function.comp_apply, Pi.evalMonoidHom_apply, MonoidHom.coe_ofClass]

private theorem baseChangeAutHom_mem_ffSemilocalIntegralUnits [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) (g : L ≃ₐ[F] L) {y : (P.Completion ⊗[F] L)ˣ}
    (hy : y ∈ ffSemilocalIntegralUnits L P hF) :
    Units.map (Algebra.TensorProduct.baseChangeAutHom P.Completion L g : _ →* _) y ∈
      ffSemilocalIntegralUnits L P hF := by
  let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P}, Algebra P.Completion Q.val.Completion :=
    fun Q ↦ P.completionExtensionAlgebra Q.val Q.property
  rw [mem_ffSemilocalIntegralUnits_iff] at hy ⊢
  intro Q
  let Q' : {Q' : Place k L // Q'.restrict k F = P} :=
    ⟨g⁻¹ • Q.val, by rw [Place.restrict_smul, Q.property]⟩
  have hQ : Q.val = g • Q'.val := by simp [Q']
  rw [Units.coe_map, MonoidHom.coe_ofClass, ffSemilocalEquiv_baseChangeAutHom hF P g hQ,
    Place.valuation_completionCongr]
  exact hy Q'

/-- Galois action on `ffSemilocalIntegralUnits`. -/
@[instance_reducible]
noncomputable def ffSemilocalIntegralUnitsMulDistribMulAction [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) :
    MulDistribMulAction (L ≃ₐ[F] L) (ffSemilocalIntegralUnits L P hF) := by
  let _ := MulDistribMulAction.compHom (P.Completion ⊗[F] L)ˣ
    (Algebra.TensorProduct.baseChangeAutHom (K := F) P.Completion L)
  let _ : SMul (L ≃ₐ[F] L) (ffSemilocalIntegralUnits L P hF) :=
    ⟨fun g y ↦ ⟨Units.map (Algebra.TensorProduct.baseChangeAutHom P.Completion L g : _ →* _) y.val,
      baseChangeAutHom_mem_ffSemilocalIntegralUnits L P hF g y.property⟩⟩
  exact Subtype.coe_injective.mulDistribMulAction (ffSemilocalIntegralUnits L P hF).subtype
    fun _ _ ↦ rfl

/-- Semilocal integral units as a `ℤ[Aut(L/F)]`-representation. -/
noncomputable abbrev ffSemilocalIntegralUnitsRep [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) : Rep ℤ (L ≃ₐ[F] L) :=
  let _ := ffSemilocalIntegralUnitsMulDistribMulAction L P hF
  Rep.ofMulDistribMulAction (L ≃ₐ[F] L) (ffSemilocalIntegralUnits L P hF)

/-- Inclusion of semilocal integral units into all semilocal units. -/
noncomputable def ffSemilocalIntegralUnitsIncl [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) :
    ffSemilocalIntegralUnitsRep L P hF ⟶ ffSemilocalUnitsRep L P :=
  let _ := ffSemilocalIntegralUnitsMulDistribMulAction L P hF
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (ffSemilocalIntegralUnits L P hF).subtype.toAdditive.toIntLinearMap fun _ _ ↦ rfl

@[simp]
theorem coe_smul_ffSemilocalIntegralUnits [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) (g : L ≃ₐ[F] L) (y : ffSemilocalIntegralUnits L P hF) :
    let _ := ffSemilocalIntegralUnitsMulDistribMulAction L P hF
    ((g • y : ffSemilocalIntegralUnits L P hF) : (P.Completion ⊗[F] L)ˣ) =
      Units.map (Algebra.TensorProduct.baseChangeAutHom P.Completion L g : _ →* _) y.val := by
  rfl

theorem ffSemilocalIntegralUnitsIncl_hom_apply [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) (y : (ffSemilocalIntegralUnitsRep L P hF).V) :
    (ffSemilocalIntegralUnitsIncl L P hF).hom y = Additive.ofMul y.toMul.val := by
  rfl

end IntegralUnits

/-- Local integral units `U(Q.Completion, 0)` as a representation of the stabilizer of `Q`. -/
noncomputable abbrev ffDecompositionIntegralUnitsRep [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) (Q : Place k L) (hQ : Q.restrict k F = P) :
    Rep ℤ (MulAction.stabilizer (L ≃ₐ[F] L) Q) :=
  let _ := P.completionExtensionAlgebra Q hQ
  have _ : IsNonarchimedeanLocalField P.Completion := isNonarchimedeanLocalField_completion hF P
  have _ : IsNonarchimedeanLocalField Q.Completion :=
    isNonarchimedeanLocalField_completion (hF.finite_extension (E := L)) Q
  have _ : ValuativeExtension P.Completion Q.Completion := completionValuativeExtension P Q hQ
  have _ : FiniteDimensional P.Completion Q.Completion := P.finiteDimensional_completion Q hQ
  Rep.res (ffStabilizerDecompositionHom P Q hQ)
    (Rep.ofMulDistribMulAction (Q.Completion ≃ₐ[P.Completion] Q.Completion)
      (TauCeti.unitFiltration Q.Completion 0))

private noncomputable def ffIntegralUnitsComponentHom [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) (Q : Place k L) (hQ : Q.restrict k F = P) :
    let _ : IsNonarchimedeanLocalField Q.Completion :=
      isNonarchimedeanLocalField_completion (hF.finite_extension (E := L)) Q
    ffSemilocalIntegralUnits L P hF →* TauCeti.unitFiltration Q.Completion 0 := by
  let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F = P}, Algebra P.Completion Q'.val.Completion :=
    fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
  have _ : IsNonarchimedeanLocalField Q.Completion :=
    isNonarchimedeanLocalField_completion (hF.finite_extension (E := L)) Q
  let c : (P.Completion ⊗[F] L)ˣ →* Q.Completionˣ :=
    Units.map ((Pi.evalMonoidHom (fun Q' : {Q' : Place k L // Q'.restrict k F = P} ↦
      Q'.val.Completion) ⟨Q, hQ⟩).comp (ffSemilocalEquiv (L := L) hF P : _ →* _))
  refine (c.comp (ffSemilocalIntegralUnits L P hF).subtype).codRestrict _ fun y ↦ ?_
  rw [mem_unitFiltration_zero_completion_iff]
  change Valued.v (ffSemilocalEquiv (L := L) hF P y.val ⟨Q, hQ⟩) = 1
  exact (mem_ffSemilocalIntegralUnits_iff L P hF y.val).mp y.property ⟨Q, hQ⟩

private noncomputable def ffIntegralUnitsComponent [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) (Q : Place k L) (hQ : Q.restrict k F = P) :
    Rep.res (MulAction.stabilizer (L ≃ₐ[F] L) Q).subtype
      (ffSemilocalIntegralUnitsRep L P hF) ⟶ ffDecompositionIntegralUnitsRep P hF Q hQ :=
  let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F = P}, Algebra P.Completion Q'.val.Completion :=
    fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
  let _ : Algebra P.Completion Q.Completion := P.completionExtensionAlgebra Q hQ
  let _ := ffSemilocalIntegralUnitsMulDistribMulAction L P hF
  have _ : IsNonarchimedeanLocalField P.Completion := isNonarchimedeanLocalField_completion hF P
  have _ : IsNonarchimedeanLocalField Q.Completion :=
    isNonarchimedeanLocalField_completion (hF.finite_extension (E := L)) Q
  have _ : ValuativeExtension P.Completion Q.Completion := completionValuativeExtension P Q hQ
  have _ : FiniteDimensional P.Completion Q.Completion := P.finiteDimensional_completion Q hQ
  Rep.ofHom ⟨(ffIntegralUnitsComponentHom P hF Q hQ).toAdditive.toIntLinearMap,
    fun d ↦ LinearMap.ext fun y ↦ Additive.toMul.injective <| Subtype.ext <| Units.ext <| by
      let σ : L ≃ₐ[F] L := d
      have hstab : Q = σ • Q := (MulAction.mem_stabilizer_iff.mp d.property).symm
      have hval : ∀ x : L, Q.valuation ((σ.restrictScalars k) x) = Q.valuation x := fun x ↦ by
        conv_lhs => rw [hstab]
        exact Place.valuation_smul_apply σ Q x
      exact (ffSemilocalEquiv_baseChangeAutHom hF P σ (Q := ⟨Q, hQ⟩) (Q' := ⟨Q, hQ⟩)
        hstab _).trans (completionCongr_eq_completionDecompositionHom P Q hQ
          (MulEquiv.subgroupCongr (Place.stabilizer_eq_decompositionSubgroup (F := F) Q) d) hval _)⟩

private noncomputable def ffSemilocalIntegralUnitsToCoind [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) (Q : Place k L) (hQ : Q.restrict k F = P) :
    ffSemilocalIntegralUnitsRep L P hF ⟶
      Rep.coind (MulAction.stabilizer (L ≃ₐ[F] L) Q).subtype
        (ffDecompositionIntegralUnitsRep P hF Q hQ) :=
  Rep.resCoindToHom _ _ _ (ffIntegralUnitsComponent P hF Q hQ)

private theorem completion_localField_instances [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) (Q : Place k L) (hQ : Q.restrict k F = P) :
    let _ := P.completionExtensionAlgebra Q hQ
    IsNonarchimedeanLocalField P.Completion ∧ IsNonarchimedeanLocalField Q.Completion ∧
      ValuativeExtension P.Completion Q.Completion ∧ FiniteDimensional P.Completion Q.Completion :=
  ⟨isNonarchimedeanLocalField_completion hF P,
    isNonarchimedeanLocalField_completion (hF.finite_extension (E := L)) Q,
    completionValuativeExtension P Q hQ, P.finiteDimensional_completion Q hQ⟩

private theorem ffSemilocalIntegralUnitsToCoind_bijective [Finite k] [FiniteDimensional F L]
    [IsGalois F L] (hF : IsFunctionField k F) (Q : Place k L) (hQ : Q.restrict k F = P) :
    Function.Bijective (ffSemilocalIntegralUnitsToCoind P hF Q hQ).hom := by
  let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F = P}, Algebra P.Completion Q'.val.Completion :=
    fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
  let _ : Algebra P.Completion Q.Completion := P.completionExtensionAlgebra Q hQ
  let _ := ffSemilocalIntegralUnitsMulDistribMulAction L P hF
  obtain ⟨hLocP, hLocQ, hVal, hFin⟩ := completion_localField_instances P hF Q hQ
  let toCoind := ffSemilocalIntegralUnitsToCoind P hF Q hQ
  let coindIncl :
      Rep.coind (MulAction.stabilizer (L ≃ₐ[F] L) Q).subtype
        (ffDecompositionIntegralUnitsRep P hF Q hQ) ⟶
      Rep.coind (MulAction.stabilizer (L ≃ₐ[F] L) Q).subtype
        (ffDecompositionUnitsRep P Q hQ) :=
    Rep.coindMap _ ((Rep.resFunctor (ffStabilizerDecompositionHom P Q hQ)).map
      (TauCeti.unitFiltrationZeroIncl P.Completion Q.Completion))
  have hcoindIncl_apply : ∀ (F' : Rep.coind (MulAction.stabilizer (L ≃ₐ[F] L) Q).subtype
      (ffDecompositionIntegralUnitsRep P hF Q hQ)) (g : L ≃ₐ[F] L),
      (coindIncl.hom F').val g = Additive.ofMul (F'.val g).toMul.val := fun F' g ↦ by
    change (TauCeti.unitFiltrationZeroIncl P.Completion Q.Completion).hom (F'.val g) = _
    exact TauCeti.unitFiltrationZeroIncl_apply P.Completion Q.Completion (F'.val g)
  have hcoindIncl_inj : Function.Injective coindIncl.hom := by
    intro x y h
    apply Subtype.ext
    funext g
    apply Additive.toMul.injective
    apply Subtype.ext
    have hh := congrArg (fun H ↦ Additive.toMul (α := Q.Completionˣ) (H.val g)) h
    have hx := congrArg (Additive.toMul (α := Q.Completionˣ)) (hcoindIncl_apply x g)
    have hy := congrArg (Additive.toMul (α := Q.Completionˣ)) (hcoindIncl_apply y g)
    exact hx.symm.trans (hh.trans hy)
  have hcompat : ∀ y : ffSemilocalIntegralUnits L P hF,
      coindIncl.hom (toCoind.hom (Additive.ofMul y)) =
        (ffSemilocalUnitsToCoind P hF Q hQ).hom (Additive.ofMul y.val) := by
    intro y
    apply Subtype.ext
    funext g
    refine (hcoindIncl_apply _ g).trans ?_
    apply Additive.toMul.injective
    apply Units.ext
    rfl
  have hb : Function.Bijective (ffSemilocalUnitsToCoind P hF Q hQ).hom := by
    have h :=
      (Representation.equivOfIso (ffSemilocalUnitsCoindIso P hF Q hQ)).toLinearEquiv.bijective
    change Function.Bijective (ffSemilocalUnitsCoindIso P hF Q hQ).hom.hom at h
    rwa [ffSemilocalUnitsCoindIso_hom] at h
  constructor
  · intro x y h
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Additive.ofMul.injective
    apply hb.injective
    exact (hcompat x.toMul).symm.trans
      ((congrArg coindIncl.hom h).trans (hcompat y.toMul))
  · intro F'
    obtain ⟨y, hy⟩ := hb.surjective (coindIncl.hom F')
    obtain ⟨u, rfl⟩ : ∃ u : (P.Completion ⊗[F] L)ˣ, Additive.ofMul u = y :=
      ⟨Additive.toMul (α := (P.Completion ⊗[F] L)ˣ) y, rfl⟩
    have hint : u ∈ ffSemilocalIntegralUnits L P hF := by
      rw [mem_ffSemilocalIntegralUnits_iff]
      intro Q'
      obtain ⟨g, hg⟩ := Place.exists_smul_eq_of_restrict_eq (F := F) (Q'.property.trans hQ.symm)
      have hv : Valued.v (ffSemilocalEquiv (L := L) hF P
          (Algebra.TensorProduct.baseChangeAutHom P.Completion L g u) ⟨Q, hQ⟩) = 1 := by
        rw [← ffSemilocalUnitsToCoind_apply P hF Q hQ u g]
        let val : Additive Q.Completionˣ → ℤᵐ⁰ := fun z ↦ Valued.v (z.toMul : Q.Completion)
        have heq := congrArg (fun H ↦ val (H.val g)) hy
        exact heq.trans ((congrArg val (hcoindIncl_apply F' g)).trans
          ((mem_unitFiltration_zero_completion_iff Q).mp (F'.val g).toMul.property))
      rwa [ffSemilocalEquiv_baseChangeAutHom hF P g hg.symm,
        Place.valuation_completionCongr] at hv
    refine ⟨Additive.ofMul ⟨u, hint⟩, hcoindIncl_inj ?_⟩
    exact (hcompat ⟨u, hint⟩).trans hy

/-- Coinduction isomorphism for semilocal integral units
`∏_{Q ∣ P} 𝒪_Qˣ ≅ Coind_{D_Q}^{G} U(L_Q, 0)`. -/
noncomputable def ffSemilocalIntegralUnitsCoindIso [Finite k] [FiniteDimensional F L]
    [IsGalois F L] (hF : IsFunctionField k F) (Q : Place k L) (hQ : Q.restrict k F = P) :
    ffSemilocalIntegralUnitsRep L P hF ≅
      Rep.coind (MulAction.stabilizer (L ≃ₐ[F] L) Q).subtype
        (ffDecompositionIntegralUnitsRep P hF Q hQ) :=
  Rep.mkIso ((ffSemilocalIntegralUnitsToCoind P hF Q hQ).hom.ofBijective
    (ffSemilocalIntegralUnitsToCoind_bijective P hF Q hQ))

theorem ffSemilocalIntegralUnitsCoindIso_hom_apply [Finite k] [FiniteDimensional F L]
    [IsGalois F L] (hF : IsFunctionField k F) (Q : Place k L) (hQ : Q.restrict k F = P)
    (y : ffSemilocalIntegralUnits L P hF) (g : L ≃ₐ[F] L) :
    let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F = P},
        Algebra P.Completion Q'.val.Completion :=
      fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
    have _ : IsNonarchimedeanLocalField Q.Completion :=
      isNonarchimedeanLocalField_completion (hF.finite_extension (E := L)) Q
    ((Additive.toMul (α := TauCeti.unitFiltration Q.Completion 0)
      (((ffSemilocalIntegralUnitsCoindIso P hF Q hQ).hom.hom (Additive.ofMul y)).val g) :
        Q.Completionˣ) : Q.Completion) =
      ffSemilocalEquiv (L := L) hF P
        (Algebra.TensorProduct.baseChangeAutHom P.Completion L g y.val) ⟨Q, hQ⟩ := by
  rfl

/-- **Shapiro isomorphism for semilocal units** in every Tate degree for cyclic `L / F`. -/
@[expose] noncomputable def ffSemilocalUnitsTateCohomologyIso [FiniteDimensional F L]
    [IsGalois F L] [IsCyclic (L ≃ₐ[F] L)] (hF : IsFunctionField k F)
    (Q : Place k L) (hQ : Q.restrict k F = P) (n : ℤ) :
    let _ := P.completionExtensionAlgebra Q hQ
    have _ : FiniteDimensional P.Completion Q.Completion := P.finiteDimensional_completion Q hQ
    tateCohomology (ffSemilocalUnitsRep L P) n ≅
      tateCohomology (Rep.ofAlgebraAutOnUnits P.Completion Q.Completion) n := by
  let _ := P.completionExtensionAlgebra Q hQ
  have _ : FiniteDimensional P.Completion Q.Completion := P.finiteDimensional_completion Q hQ
  have _ : Fintype (MulAction.stabilizer (L ≃ₐ[F] L) Q) := Fintype.ofFinite _
  let B := Rep.ofAlgebraAutOnUnits P.Completion Q.Completion
  exact (tateCohomologyFunctor n).mapIso (ffSemilocalUnitsCoindIso P hF Q hQ) ≪≫
    TauCeti.TateCohomology.coindIso (MulAction.stabilizer (L ≃ₐ[F] L) Q) _ n ≪≫
    (TauCeti.TateCohomology.resIso (ffStabilizerDecompositionEquiv P Q hQ) n).app B

/-- **Herbrand quotient of the semilocal units**: for cyclic `L / F`,
`h((P.Completion ⊗[F] L)ˣ) = e(Q ∣ P) · f(Q ∣ P) = [L_Q : F_P]`. -/
theorem herbrandQuotient_ffSemilocalUnitsRep [Finite k] [FiniteDimensional F L]
    [IsGalois F L] [IsCyclic (L ≃ₐ[F] L)] (hF : IsFunctionField k F)
    (Q : Place k L) (hQ : Q.restrict k F = P) :
    TateCohomology.herbrandQuotient (ffSemilocalUnitsRep L P) =
      ((Place.ramificationIdx F Q * Place.relativeDegree k F Q : ℕ) : ℚ) := by
  let _ := P.completionExtensionAlgebra Q hQ
  obtain ⟨hLocP, hLocQ, hVal, hFin⟩ := completion_localField_instances P hF Q hQ
  have _ : IsGalois P.Completion Q.Completion := isGalois_completion P Q hQ
  have _ : IsCyclic (Q.Completion ≃ₐ[P.Completion] Q.Completion) :=
    isCyclic_of_surjective _ (ffStabilizerDecompositionHom_bijective P Q hQ).2
  have _ : Fintype (MulAction.stabilizer (L ≃ₐ[F] L) Q) := Fintype.ofFinite _
  rw [TateCohomology.herbrandQuotient_eq_of_iso (ffSemilocalUnitsCoindIso P hF Q hQ),
    TateCohomology.herbrandQuotient_coind,
    TateCohomology.herbrandQuotient_res_of_bijective
      (ffStabilizerDecompositionHom_bijective P Q hQ),
    ← P.finrank_completion Q hQ]
  exact TauCeti.herbrandQuotient_units_eq_finrank P.Completion Q.Completion

/-- **Unramified semilocal integral units have vanishing Tate cohomology** in all degrees for
cyclic `L / F`. -/
theorem isZero_tateCohomology_ffSemilocalIntegralUnitsRep [Finite k] [FiniteDimensional F L]
    [IsGalois F L] [IsCyclic (L ≃ₐ[F] L)] (hF : IsFunctionField k F)
    (Q : Place k L) (hQ : Q.restrict k F = P) (hunram : Place.ramificationIdx F Q = 1) (n : ℤ) :
    IsZero (tateCohomology (ffSemilocalIntegralUnitsRep L P hF) n) := by
  let _ := P.completionExtensionAlgebra Q hQ
  obtain ⟨hLocP, hLocQ, hVal, hFin⟩ := completion_localField_instances P hF Q hQ
  have _ : IsGalois P.Completion Q.Completion := isGalois_completion P Q hQ
  have _ : TauCeti.IsUnramified P.Completion Q.Completion :=
    (isUnramified_completion_iff P Q hQ).mpr hunram
  have _ : Fintype (MulAction.stabilizer (L ≃ₐ[F] L) Q) := Fintype.ofFinite _
  let B := Rep.ofMulDistribMulAction (Q.Completion ≃ₐ[P.Completion] Q.Completion)
    (TauCeti.unitFiltration Q.Completion 0)
  have hB : IsZero (tateCohomology B n) :=
    TauCeti.TateCohomology.isZero_tateCohomology_unitFiltration_zero_of_isUnramified n
  exact hB.of_iso <|
    (tateCohomologyFunctor n).mapIso (ffSemilocalIntegralUnitsCoindIso P hF Q hQ) ≪≫
      TauCeti.TateCohomology.coindIso (MulAction.stabilizer (L ≃ₐ[F] L) Q) _ n ≪≫
      (TauCeti.TateCohomology.resIso (ffStabilizerDecompositionEquiv P Q hQ) n).app B

/-- **Unramified semilocal integral units have vanishing positive Tate cohomology** for any finite
Galois extension `L / F`. -/
theorem isZero_tateCohomology_ffSemilocalIntegralUnitsRep_of_neZero [Finite k]
    [FiniteDimensional F L] [IsGalois F L] (hF : IsFunctionField k F)
    (Q : Place k L) (hQ : Q.restrict k F = P) (hunram : Place.ramificationIdx F Q = 1)
    (n : ℕ) [NeZero n] :
    IsZero (tateCohomology (ffSemilocalIntegralUnitsRep L P hF) n) := by
  let _ := P.completionExtensionAlgebra Q hQ
  obtain ⟨hLocP, hLocQ, hVal, hFin⟩ := completion_localField_instances P hF Q hQ
  have _ : IsGalois P.Completion Q.Completion := isGalois_completion P Q hQ
  have _ : TauCeti.IsUnramified P.Completion Q.Completion :=
    (isUnramified_completion_iff P Q hQ).mpr hunram
  have _ : Fintype (MulAction.stabilizer (L ≃ₐ[F] L) Q) := Fintype.ofFinite _
  let B := Rep.ofMulDistribMulAction (Q.Completion ≃ₐ[P.Completion] Q.Completion)
    (TauCeti.unitFiltration Q.Completion 0)
  have hB : IsZero (tateCohomology B n) :=
    TauCeti.TateCohomology.isZero_tateCohomology_unitFiltration_zero_of_isUnramified n
  exact hB.of_iso <|
    (tateCohomologyFunctor n).mapIso (ffSemilocalIntegralUnitsCoindIso P hF Q hQ) ≪≫
      TauCeti.TateCohomology.coindIsoPos (MulAction.stabilizer (L ≃ₐ[F] L) Q) _ n ≪≫
      (TauCeti.TateCohomology.resIso (ffStabilizerDecompositionEquiv P Q hQ) n).app B

/-- **Local Hilbert 90 for semilocal units**: `Ĥ¹(Gal(L/F), (P.Completion ⊗[F] L)ˣ) = 0`. -/
theorem isZero_tateCohomology_one_ffSemilocalUnitsRep [FiniteDimensional F L]
    [IsGalois F L] (hF : IsFunctionField k F) :
    IsZero (tateCohomology (ffSemilocalUnitsRep L P) 1) := by
  obtain ⟨Q, hQ⟩ := Place.restrict_surjective_of_finiteDimensional (k' := k)
    hF (hF.finite_extension (E := L)) P
  let _ := P.completionExtensionAlgebra Q hQ
  have _ : FiniteDimensional P.Completion Q.Completion := P.finiteDimensional_completion Q hQ
  have _ : IsGalois P.Completion Q.Completion := isGalois_completion P Q hQ
  have _ : Fintype (MulAction.stabilizer (L ≃ₐ[F] L) Q) := Fintype.ofFinite _
  let A := Rep.ofAlgebraAutOnUnits P.Completion Q.Completion
  have hA : IsZero (groupCohomology A 1) := ModuleCat.isZero_of_subsingleton _
  exact hA.of_iso <|
    (tateCohomologyFunctor 1).mapIso (ffSemilocalUnitsCoindIso P hF Q hQ) ≪≫
      TauCeti.TateCohomology.coindIsoPos (MulAction.stabilizer (L ≃ₐ[F] L) Q) _ 1 ≪≫
      (TauCeti.TateCohomology.resIso (ffStabilizerDecompositionEquiv P Q hQ) 1).app A ≪≫
      (_root_.TateCohomology.isoGroupCohomology 1).app A

end Coinduction

end SemilocalRep

end

end TauCeti.FunctionField
