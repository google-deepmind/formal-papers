module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldAction
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldSemilocal

import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldLocal
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
import TauCeti.FieldTheory.GaloisCohomology.Cyclic
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
import TauCeti.NumberTheory.LocalField.Norm.Unramified.Basic

/-!
# Prime-Degree Local-to-Global Splitting for Function-Field Ideles

Constructs global idele norms after a finite constant-field base change of a prime-degree Galois
extension of global function fields, using unramified local norm surjectivity away from a finite
set of bad places and the local Brauer-group base-change vanishing theorem at the bad places.

## Main declarations

* `TauCeti.FunctionField.exists_ffIdeleNorm_eq_ffIdeleExtension_prime`: after adjoining enough
  roots of unity in a constant-field base change `F' / F`, every idele of `F` becomes a norm from
  the compositum `L' = L · F'`.
-/

public noncomputable section

open TauCeti TauCeti.ClassFieldTheory
open scoped RestrictedProduct ValuativeRel

namespace TauCeti.FunctionField

variable {Fq : Type} [Field Fq] [Finite Fq]

private theorem exists_norm_eq_of_isUnramified_completion
    {F' L' : Type} [Field F'] [Field L'] [Algebra Fq F'] [Algebra Fq L']
    [Algebra F' L'] [IsScalarTower Fq F' L'] [FiniteDimensional F' L']
    (hF' : IsFunctionField Fq F') (P' : Place Fq F') (Q' : Place Fq L')
    (hQ' : Q'.restrict Fq F' = P') (hram : Q'.ramificationIdx F' = 1)
    (u' : P'.Completionˣ) (hu' : Valued.v (u' : P'.Completion) = 1) :
    let _ := P'.completionExtensionAlgebra Q' hQ'
    ∃ v : Q'.Completionˣ, Algebra.norm P'.Completion (v : Q'.Completion) = u' ∧
      (v : Q'.Completion) ∈ Q'.completionPlace.integers ∧
      ((v⁻¹ : Q'.Completionˣ) : Q'.Completion) ∈ Q'.completionPlace.integers := by
  let _ := P'.completionExtensionAlgebra Q' hQ'
  have _ : IsNonarchimedeanLocalField P'.Completion := isNonarchimedeanLocalField_completion hF' P'
  have _ : IsNonarchimedeanLocalField Q'.Completion :=
    isNonarchimedeanLocalField_completion (hF'.finite_extension (E := L')) Q'
  have _ : ValuativeExtension P'.Completion Q'.Completion := completionValuativeExtension P' Q' hQ'
  have _ : FiniteDimensional P'.Completion Q'.Completion := P'.finiteDimensional_completion Q' hQ'
  have _ : TauCeti.IsUnramified P'.Completion Q'.Completion :=
    (isUnramified_completion_iff P' Q' hQ').2 hram
  have hmem : u' ∈ TauCeti.unitFiltration P'.Completion 0 :=
    (mem_unitFiltration_zero_completion_iff P').2 hu'
  rw [← TauCeti.map_normUnits_unitFiltration P'.Completion Q'.Completion 0] at hmem
  obtain ⟨v, hv, hnv⟩ := hmem
  have hv1 : Valued.v (v : Q'.Completion) = 1 :=
    (mem_unitFiltration_zero_completion_iff Q').1 hv
  refine ⟨v, by simpa using congrArg Units.val hnv, ?_, ?_⟩
  · rw [Q'.completionPlace.mem_integers_iff, Q'.completionPlace_valuation, hv1]
  · rw [Q'.completionPlace.mem_integers_iff, Q'.completionPlace_valuation, Units.val_inv_eq_inv_val,
      map_inv₀, hv1, inv_one]

private theorem exists_norm_eq_of_brauer_baseChange
    {K_loc L_loc F_loc M_loc : Type}
    [Field K_loc] [ValuativeRel K_loc] [TopologicalSpace K_loc] [IsNonarchimedeanLocalField K_loc]
    [Field L_loc] [Field F_loc] [Field M_loc]
    [Algebra K_loc F_loc] [Algebra K_loc L_loc] [Algebra F_loc M_loc] [Algebra K_loc M_loc]
    [Algebra L_loc M_loc] [IsScalarTower K_loc F_loc M_loc] [IsScalarTower K_loc L_loc M_loc]
    [FiniteDimensional K_loc L_loc] [IsGalois K_loc L_loc]
    [FiniteDimensional F_loc M_loc] [IsGalois F_loc M_loc]
    {p : ℕ} (hp : p.Prime)
    (hfinL : Module.finrank K_loc L_loc = p) (hfinM : Module.finrank F_loc M_loc = p)
    (hinj : Function.Injective ((AlgEquiv.restrictNormalHom L_loc).comp
      (AlgEquiv.restrictScalarsHom K_loc : (M_loc ≃ₐ[F_loc] M_loc) →* (M_loc ≃ₐ[K_loc] M_loc))))
    {ζ : F_loc} (hζ : IsPrimitiveRoot ζ (Nat.card 𝓀[K_loc] ^ p - 1))
    (a : K_locˣ) :
    Units.map (algebraMap K_loc F_loc : K_loc →* F_loc) a ∈ TauCeti.normGroup F_loc M_loc := by
  have _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (M_loc ≃ₐ[F_loc] M_loc) := Fintype.ofFinite _
  let _ : Fintype (L_loc ≃ₐ[K_loc] L_loc) := Fintype.ofFinite _
  have hcardM : Nat.card (M_loc ≃ₐ[F_loc] M_loc) = p := by
    rw [IsGalois.card_aut_eq_finrank, hfinM]
  have hcardL : Nat.card (L_loc ≃ₐ[K_loc] L_loc) = p := by
    rw [IsGalois.card_aut_eq_finrank, hfinL]
  have _ : IsCyclic (M_loc ≃ₐ[F_loc] M_loc) := isCyclic_of_prime_card hcardM
  obtain ⟨τ', hτ'⟩ := IsCyclic.exists_generator (α := M_loc ≃ₐ[F_loc] M_loc)
  let resHom : (M_loc ≃ₐ[F_loc] M_loc) →* (L_loc ≃ₐ[K_loc] L_loc) :=
    (AlgEquiv.restrictNormalHom L_loc).comp (AlgEquiv.restrictScalarsHom K_loc)
  have hbij : Function.Bijective resHom :=
    (Fintype.bijective_iff_injective_and_card resHom).2 ⟨hinj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardM, hcardL]⟩
  let τ : L_loc ≃ₐ[K_loc] L_loc := resHom τ'
  have hτ : ∀ σ : L_loc ≃ₐ[K_loc] L_loc, σ ∈ Subgroup.zpowers τ := fun σ ↦ by
    obtain ⟨σ', rfl⟩ := hbij.2 σ
    obtain ⟨k, hk⟩ := hτ' σ'
    dsimp only at hk; exact ⟨k, by dsimp only; rw [← map_zpow, hk]⟩
  let y := TauCeti.cyclicClass hτ (Additive.ofMul a)
  have htor : p • relBrInfl K_loc L_loc IsSepClosed.lift y = 0 := by
    rw [← map_nsmul, ← hcardL, groupCohomology.natCard_nsmul_eq_zero, map_zero]
  have h0 : brBaseChange K_loc F_loc (relBrInfl K_loc L_loc IsSepClosed.lift y) = 0 :=
    brBaseChange_eq_zero_of_isPrimitiveRoot hp.ne_zero hζ _ htor
  rw [brBaseChange_relBrInfl K_loc F_loc L_loc M_loc IsSepClosed.lift IsSepClosed.lift y,
    TauCeti.map_cyclicClass_baseChange hτ hτ' 1 (by rw [pow_one]; rfl) a,
    one_mul, hfinM, hfinL, Nat.div_self hp.pos, pow_one] at h0
  exact (TauCeti.cyclicClass_eq_zero_iff hτ').1
    (relBrInfl_injective F_loc M_loc IsSepClosed.lift (h0.trans (map_zero _).symm))

omit [Finite Fq] in
private theorem isScalarTower_completion {F₁ F₂ F₃ : Type} [Field F₁] [Field F₂] [Field F₃]
    [Algebra Fq F₁] [Algebra Fq F₂] [Algebra Fq F₃] [Algebra F₁ F₂] [Algebra F₂ F₃] [Algebra F₁ F₃]
    [IsScalarTower Fq F₁ F₂] [IsScalarTower Fq F₂ F₃] [IsScalarTower Fq F₁ F₃]
    [IsScalarTower F₁ F₂ F₃] [Algebra.IsIntegral F₁ F₂] [Algebra.IsIntegral F₂ F₃]
    [Algebra.IsIntegral F₁ F₃] (P₁ : Place Fq F₁) (P₂ : Place Fq F₂) (P₃ : Place Fq F₃)
    (h₁₂ : P₂.restrict Fq F₁ = P₁) (h₂₃ : P₃.restrict Fq F₂ = P₂)
    (h₁₃ : P₃.restrict Fq F₁ = P₁) :
    let _ := P₁.completionExtensionAlgebra P₂ h₁₂
    let _ := P₂.completionExtensionAlgebra P₃ h₂₃
    let _ := P₁.completionExtensionAlgebra P₃ h₁₃
    IsScalarTower P₁.Completion P₂.Completion P₃.Completion := by
  let _ := P₁.completionExtensionAlgebra P₂ h₁₂
  let _ := P₂.completionExtensionAlgebra P₃ h₂₃
  let _ := P₁.completionExtensionAlgebra P₃ h₁₃
  exact IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [P₁.algebraMap_completionExtensionAlgebra P₃ h₁₃,
      P₂.algebraMap_completionExtensionAlgebra P₃ h₂₃,
      P₁.algebraMap_completionExtensionAlgebra P₂ h₁₂]
    exact (congrFun (congrArg DFunLike.coe
      (Place.completionExtension_comp (P := P₁) (P' := P₂) (P'' := P₃) h₁₂ h₂₃)) x).symm

omit [Finite Fq] in
private theorem local_completion_finrank_and_restrict_injective
    {F L F' L' : Type} [Field F] [Field L] [Field F'] [Field L']
    [Algebra Fq F] [Algebra Fq L] [Algebra Fq F'] [Algebra Fq L']
    [Algebra F L] [Algebra F F'] [Algebra F' L'] [Algebra F L'] [Algebra L L']
    [IsScalarTower Fq F L] [IsScalarTower Fq F F'] [IsScalarTower Fq F' L']
    [IsScalarTower Fq L L'] [IsScalarTower Fq F L'] [IsScalarTower F F' L'] [IsScalarTower F L L']
    [FiniteDimensional F L] [FiniteDimensional F F'] [FiniteDimensional F' L']
    [FiniteDimensional L L'] [IsGalois F L] [IsGalois F' L']
    (hspan : Submodule.span F' (Set.range (algebraMap L L')) = ⊤)
    (P : Place Fq F) (Q₀ : Place Fq L) (P' : Place Fq F') (Q₀' : Place Fq L')
    (hP' : P'.restrict Fq F = P) (hQ₀ : Q₀.restrict Fq F = P)
    (hQ₀'F' : Q₀'.restrict Fq F' = P') (hQ₀'L : Q₀'.restrict Fq L = Q₀)
    {p : ℕ} (hp : p.Prime)
    (hfinM : let _ := P'.completionExtensionAlgebra Q₀' hQ₀'F';
      Module.finrank P'.Completion Q₀'.Completion = p)
    (hfinL_dvd : let _ := P.completionExtensionAlgebra Q₀ hQ₀;
      Module.finrank P.Completion Q₀.Completion ∣ p) :
    (let _ := P.completionExtensionAlgebra Q₀ hQ₀;
      Module.finrank P.Completion Q₀.Completion = p) ∧
    (let _ := P'.completionExtensionAlgebra Q₀' hQ₀'F';
      ∀ σ' : Q₀'.Completion ≃ₐ[P'.Completion] Q₀'.Completion,
        (∀ w : Q₀.Completion, σ' (Q₀.completionExtension Q₀' hQ₀'L w) =
          Q₀.completionExtension Q₀' hQ₀'L w) → σ' = 1) := by
  classical
  have _ : FiniteDimensional F L' := Module.Finite.trans F' L'
  let _ := P.completionExtensionAlgebra P' hP'
  let _ := P.completionExtensionAlgebra Q₀ hQ₀
  let _ := P'.completionExtensionAlgebra Q₀' hQ₀'F'
  let _ := Q₀.completionExtensionAlgebra Q₀' hQ₀'L
  have hQ₀'P : Q₀'.restrict Fq F = P := by
    rw [← Place.restrict_restrict (k₁ := Fq) (F₁ := F'), hQ₀'F', hP']
  let _ := P.completionExtensionAlgebra Q₀' hQ₀'P
  have _ : IsScalarTower P.Completion P'.Completion Q₀'.Completion :=
    isScalarTower_completion P P' Q₀' hP' hQ₀'F' hQ₀'P
  have _ : IsScalarTower P.Completion Q₀.Completion Q₀'.Completion :=
    isScalarTower_completion P Q₀ Q₀' hQ₀ hQ₀'L hQ₀'P
  have _ : FiniteDimensional P.Completion Q₀.Completion := P.finiteDimensional_completion Q₀ hQ₀
  have _ : IsGalois P.Completion Q₀.Completion := isGalois_completion P Q₀ hQ₀
  have _ : FiniteDimensional P'.Completion Q₀'.Completion :=
    P'.finiteDimensional_completion Q₀' hQ₀'F'
  have _ : IsGalois P'.Completion Q₀'.Completion := isGalois_completion P' Q₀' hQ₀'F'
  have hspan_comp : Submodule.span P'.Completion
      (Set.range (algebraMap Q₀.Completion Q₀'.Completion)) = ⊤ := by
    refine eq_top_iff.2 fun y _ ↦ ?_
    let _ : Algebra F' Q₀'.Completion :=
      (Q₀'.completionEmbedding.toRingHom.comp (algebraMap F' L')).toAlgebra
    obtain ⟨t, ht⟩ := ffSemilocalHom_surjective (k := Fq) (F := F') (L := L') P'
      (fun R ↦ if h : R = ⟨Q₀', hQ₀'F'⟩ then h ▸ y else 0)
    have hty : ffSemilocalHom P' t ⟨Q₀', hQ₀'F'⟩ = y := by
      have := congrFun ht ⟨Q₀', hQ₀'F'⟩; simpa using this
    rw [← hty]
    refine TensorProduct.inductionOn t (fun c l ↦ ?_) (fun t₁ t₂ h₁ h₂ ↦ by
      rw [map_add, Pi.add_apply]; exact Submodule.add_mem _ h₁ h₂)
    rw [ffSemilocalHom_tmul]
    have hl : l ∈ Submodule.span F' (Set.range (algebraMap L L')) := hspan ▸ Submodule.mem_top
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x₁ x₂ _ _ h₁ h₂ ↦ by rw [map_add, mul_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun r x _ hx ↦ ?_) hl
    · obtain ⟨u, rfl⟩ := hx
      have h1 : P'.completionExtension Q₀' hQ₀'F' c * Q₀'.completionEmbedding (algebraMap L L' u) =
          c • algebraMap Q₀.Completion Q₀'.Completion (Q₀.completionEmbedding u) := by
        rw [Algebra.smul_def, P'.algebraMap_completionExtensionAlgebra Q₀' hQ₀'F',
          Q₀.algebraMap_completionExtensionAlgebra Q₀' hQ₀'L,
          Place.completionExtension_completionEmbedding]
      rw [h1]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨Q₀.completionEmbedding u, rfl⟩)
    · have h2 : P'.completionExtension Q₀' hQ₀'F' c * Q₀'.completionEmbedding (r • x) =
          P'.completionEmbedding r •
            (P'.completionExtension Q₀' hQ₀'F' c * Q₀'.completionEmbedding x) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul,
          ← Place.completionExtension_completionEmbedding (P := P') (P' := Q₀') (hP := hQ₀'F') r,
          P'.algebraMap_completionExtensionAlgebra Q₀' hQ₀'F']
        ring
      rw [h2]; exact Submodule.smul_mem _ _ hx
  refine ⟨?_, ?_⟩
  · rcases (Nat.dvd_prime hp).1 hfinL_dvd with h1 | hp_eq
    · exfalso
      have hsurj : Function.Surjective (algebraMap P.Completion Q₀.Completion) := by
        have htop : LinearMap.range (Algebra.linearMap P.Completion Q₀.Completion) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by
            rw [LinearMap.finrank_range_of_inj (f := Algebra.linearMap P.Completion Q₀.Completion)
              (algebraMap P.Completion Q₀.Completion).injective, Module.finrank_self, h1])
        intro z; exact LinearMap.mem_range.1 (htop ▸ Submodule.mem_top (x := z))
      have hsub : Submodule.span P'.Completion
          (Set.range (algebraMap Q₀.Completion Q₀'.Completion)) ≤
          LinearMap.range (Algebra.linearMap P'.Completion Q₀'.Completion) := by
        rw [Submodule.span_le]; rintro _ ⟨z, rfl⟩; obtain ⟨c, rfl⟩ := hsurj z
        refine ⟨algebraMap P.Completion P'.Completion c, ?_⟩
        change algebraMap P'.Completion Q₀'.Completion (algebraMap P.Completion P'.Completion c) = _
        rw [← IsScalarTower.algebraMap_apply P.Completion P'.Completion Q₀'.Completion,
          IsScalarTower.algebraMap_apply P.Completion Q₀.Completion Q₀'.Completion]
      rw [hspan_comp, top_le_iff] at hsub
      have hfin1 : Module.finrank P'.Completion Q₀'.Completion = 1 := by
        rw [← Module.finrank_self P'.Completion,
          ← LinearMap.finrank_range_of_inj (f := Algebra.linearMap P'.Completion Q₀'.Completion)
            (algebraMap P'.Completion Q₀'.Completion).injective, hsub, finrank_top]
      exact hp.ne_one (hfinM.symm.trans hfin1)
    · exact hp_eq
  · dsimp only
    intro σ' hσ'
    refine AlgEquiv.ext fun y ↦ ?_
    have hy : y ∈ Submodule.span P'.Completion
        (Set.range (algebraMap Q₀.Completion Q₀'.Completion)) := hspan_comp ▸ Submodule.mem_top
    refine Submodule.span_induction (fun z hz ↦ ?_) (map_zero σ')
      (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, map_add])
      (fun c z _ hz ↦ by rw [map_smul, map_smul, hz]) hy
    obtain ⟨w, rfl⟩ := hz
    rw [Q₀.algebraMap_completionExtensionAlgebra Q₀' hQ₀'L]; exact hσ' w

/-- After a constant-field base change `F' / F` containing sufficiently many roots of unity,
every idele `a` of `F` that is integral outside `S` becomes a norm from the compositum `L'`. -/
theorem exists_ffIdeleNorm_eq_ffIdeleExtension_prime
    {F L F' L' : Type} [Field F] [Field L] [Field F'] [Field L']
    [Algebra Fq F] [Algebra Fq L] [Algebra Fq F'] [Algebra Fq L']
    [Algebra F L] [Algebra F F'] [Algebra F' L'] [Algebra F L'] [Algebra L L']
    [IsScalarTower Fq F L] [IsScalarTower Fq F F'] [IsScalarTower Fq F' L']
    [IsScalarTower Fq L L'] [IsScalarTower Fq F L'] [IsScalarTower F F' L'] [IsScalarTower F L L']
    [FiniteDimensional F L] [FiniteDimensional F F'] [FiniteDimensional F' L']
    [FiniteDimensional L L'] [IsGalois F L] [IsGalois F' L']
    (hF : IsFunctionField Fq F)
    {p : ℕ} (hp : p.Prime) (hfinFL : Module.finrank F L = p) (hfinF'L' : Module.finrank F' L' = p)
    (hspan : Submodule.span F' (Set.range (algebraMap L L')) = ⊤)
    (hL'_ram : ∀ Q' : Place Fq L', Q'.ramificationIdx L = 1)
    (S : Finset (Place Fq F))
    (hS_ram : ∀ Q : Place Fq L, Q.restrict Fq F ∉ S → Q.ramificationIdx F = 1)
    (hS_root : ∀ P ∈ S, ∃ ζ : F', IsPrimitiveRoot ζ (Nat.card Fq ^ (P.degree * p) - 1))
    (a : FunctionFieldIdeleGroup Fq F)
    (hS_int : ∀ P ∉ S, (a : FunctionFieldAdeleRing Fq F) P ∈ P.completionPlace.integers ∧
      ((a⁻¹ : FunctionFieldIdeleGroup Fq F) : FunctionFieldAdeleRing Fq F) P ∈
        P.completionPlace.integers) :
    ∃ b : FunctionFieldIdeleGroup Fq L',
      ffIdeleNorm Fq F' L' (hF.finite_extension (E := F')) b = ffIdeleExtension Fq F F' a := by
  classical
  have _ : FiniteDimensional F L' := Module.Finite.trans F' L'
  have hF' : IsFunctionField Fq F' := hF.finite_extension (E := F')
  have hL' : IsFunctionField Fq L' := hF'.finite_extension (E := L')
  choose Q₀' hQ₀' using fun P' : Place Fq F' ↦
    Place.restrict_surjective_of_finiteDimensional hF' hL' P'
  dsimp only at hQ₀'
  have hlocal : ∀ P' : Place Fq F',
      ∃ u : (Q₀' P').Completionˣ,
        (let _ := P'.completionExtensionAlgebra (Q₀' P') (hQ₀' P');
         Algebra.norm P'.Completion (u : (Q₀' P').Completion) =
           (ffIdeleExtension Fq F F' a : FunctionFieldAdeleRing Fq F') P') ∧
        (P'.restrict Fq F ∉ S →
          (u : (Q₀' P').Completion) ∈ (Q₀' P').completionPlace.integers ∧
          ((u⁻¹ : (Q₀' P').Completionˣ) : (Q₀' P').Completion) ∈
            (Q₀' P').completionPlace.integers) := fun P' ↦ by
    let P := P'.restrict Fq F
    let Q₀ := (Q₀' P').restrict Fq L
    have hQ₀P : Q₀.restrict Fq F = P := by
      rw [Place.restrict_restrict, ← Place.restrict_restrict (k₁ := Fq) (F₁ := F'), hQ₀' P']
    let aP : P.Completionˣ := Units.mk0 ((a : FunctionFieldAdeleRing Fq F) P) (by
      intro h0
      have h1 := congrFun (congrArg DFunLike.coe a.val_inv) P
      rw [RestrictedProduct.mul_apply, RestrictedProduct.one_apply, h0, zero_mul] at h1
      exact zero_ne_one h1)
    let aP' : P'.Completionˣ :=
      Units.map (P.completionExtension P' rfl : P.Completion →* P'.Completion) aP
    have haP'_val : (aP' : P'.Completion) =
        (ffIdeleExtension Fq F F' a : FunctionFieldAdeleRing Fq F') P' := by
      rw [coe_ffIdeleExtension, ffAdeleExtension_apply]; rfl
    by_cases hPS : P ∈ S
    · let _ := P'.completionExtensionAlgebra (Q₀' P') (hQ₀' P')
      have _ : FiniteDimensional P'.Completion (Q₀' P').Completion :=
        P'.finiteDimensional_completion (Q₀' P') (hQ₀' P')
      have hdvdM : Module.finrank P'.Completion (Q₀' P').Completion ∣ p := by
        rw [← hfinF'L', ← IsGalois.card_aut_eq_finrank (F := F') (E := L'),
          ← card_decompositionSubgroup_eq_finrank_completion P' (Q₀' P') (hQ₀' P')]
        exact Subgroup.card_subgroup_dvd_card _
      rcases (Nat.dvd_prime hp).1 hdvdM with h1 | hpM
      · refine ⟨Units.map (algebraMap P'.Completion (Q₀' P').Completion :
            P'.Completion →* (Q₀' P').Completion) aP', ?_, fun hnot ↦ (hnot hPS).elim⟩
        simp only [Units.coe_map, MonoidHom.coe_ofClass, Algebra.norm_algebraMap, h1, pow_one,
          haP'_val]
      · let _ := P.completionExtensionAlgebra P' rfl
        let _ := P.completionExtensionAlgebra Q₀ hQ₀P
        let _ := Q₀.completionExtensionAlgebra (Q₀' P') rfl
        have hQ₀'P : (Q₀' P').restrict Fq F = P := by
          rw [← Place.restrict_restrict (k₁ := Fq) (F₁ := F'), hQ₀' P']
        let _ := P.completionExtensionAlgebra (Q₀' P') hQ₀'P
        have _ : IsScalarTower P.Completion P'.Completion (Q₀' P').Completion :=
          isScalarTower_completion P P' (Q₀' P') rfl (hQ₀' P') hQ₀'P
        have _ : IsScalarTower P.Completion Q₀.Completion (Q₀' P').Completion :=
          isScalarTower_completion P Q₀ (Q₀' P') hQ₀P rfl hQ₀'P
        have _ : FiniteDimensional P.Completion Q₀.Completion :=
          P.finiteDimensional_completion Q₀ hQ₀P
        have _ : IsGalois P.Completion Q₀.Completion := isGalois_completion P Q₀ hQ₀P
        have _ : IsGalois P'.Completion (Q₀' P').Completion :=
          isGalois_completion P' (Q₀' P') (hQ₀' P')
        have _ : IsNonarchimedeanLocalField P.Completion :=
          isNonarchimedeanLocalField_completion hF P
        have hdvdL : Module.finrank P.Completion Q₀.Completion ∣ p := by
          rw [← hfinFL, ← IsGalois.card_aut_eq_finrank (F := F) (E := L),
            ← card_decompositionSubgroup_eq_finrank_completion P Q₀ hQ₀P]
          exact Subgroup.card_subgroup_dvd_card _
        obtain ⟨hfinL, hfix⟩ := local_completion_finrank_and_restrict_injective hspan P Q₀ P'
          (Q₀' P') rfl hQ₀P (hQ₀' P') rfl hp hpM hdvdL
        have hinj : Function.Injective ((AlgEquiv.restrictNormalHom Q₀.Completion).comp
            (AlgEquiv.restrictScalarsHom P.Completion :
              ((Q₀' P').Completion ≃ₐ[P'.Completion] (Q₀' P').Completion) →*
                ((Q₀' P').Completion ≃ₐ[P.Completion] (Q₀' P').Completion))) :=
          (injective_iff_map_eq_one _).2 fun σ' hσ' ↦ hfix σ' fun w ↦ by
            have hcomm := AlgEquiv.restrictNormal_commutes
              (σ'.restrictScalars P.Completion) Q₀.Completion w
            have h1 : (σ'.restrictScalars P.Completion).restrictNormal Q₀.Completion = 1 := hσ'
            rw [h1, AlgEquiv.one_apply,
              Q₀.algebraMap_completionExtensionAlgebra (Q₀' P') rfl] at hcomm
            exact hcomm.symm
        obtain ⟨ζ, hζ⟩ := hS_root P hPS
        have hζ' :
            IsPrimitiveRoot (P'.completionEmbedding ζ) (Nat.card 𝓀[P.Completion] ^ p - 1) := by
          rw [natCard_residueField_completion hF P, ← pow_mul]
          exact hζ.map_of_injective P'.completionEmbedding.injective
        obtain ⟨v, hv⟩ := TauCeti.mem_normGroup_iff.1
          (exists_norm_eq_of_brauer_baseChange (K_loc := P.Completion)
            (L_loc := Q₀.Completion) (F_loc := P'.Completion) (M_loc := (Q₀' P').Completion)
            hp hfinL hpM hinj hζ' aP)
        refine ⟨v, ?_, fun hnot ↦ (hnot hPS).elim⟩
        simpa [aP', haP'_val, P.algebraMap_completionExtensionAlgebra P' rfl] using hv
    · have hint := hS_int P hPS
      have haP1 : Valued.v (aP : P.Completion) = 1 := by
        have hle : Valued.v (aP : P.Completion) ≤ 1 := by
          rw [← P.completionPlace_valuation, ← P.completionPlace.mem_integers_iff]; exact hint.1
        have hinv : (Valued.v (aP : P.Completion))⁻¹ ≤ 1 := by
          have h1 : ((a⁻¹ : FunctionFieldIdeleGroup Fq F) : FunctionFieldAdeleRing Fq F) P =
              (aP : P.Completion)⁻¹ := by
            have hmul := congrFun (congrArg DFunLike.coe a.inv_val) P
            rw [RestrictedProduct.mul_apply, RestrictedProduct.one_apply] at hmul
            exact eq_inv_of_mul_eq_one_left hmul
          rw [← map_inv₀, ← h1, ← P.completionPlace_valuation, ← P.completionPlace.mem_integers_iff]
          exact hint.2
        exact le_antisymm hle ((inv_le_one_iff₀.1 hinv).resolve_left (by simp [aP.ne_zero]))
      have haP'1 : Valued.v (aP' : P'.Completion) = 1 := by
        change Valued.v (P.completionExtension P' rfl aP) = 1
        rw [P.valuation_completionExtension, haP1, one_pow]
      have hram : (Q₀' P').ramificationIdx F' = 1 :=
        ((Place.ramificationIdx_eq_one_iff_ramificationIdx_eq_one_and_restrict
          (F₀ := F) (k₁ := Fq) (F₁ := F') (Q₀' P')).1
          ((Place.ramificationIdx_eq_one_iff_ramificationIdx_eq_one_and_restrict
            (F₀ := F) (k₁ := Fq) (F₁ := L) (Q₀' P')).2
            ⟨hL'_ram (Q₀' P'), hS_ram Q₀ (hQ₀P.symm ▸ hPS)⟩)).1
      obtain ⟨v, hnv, hv1, hv2⟩ :=
        exists_norm_eq_of_isUnramified_completion hF' P' (Q₀' P') (hQ₀' P') hram aP' haP'1
      exact ⟨v, hnv.trans haP'_val, fun _ ↦ ⟨hv1, hv2⟩⟩
  choose u_ch hu_norm hu_int using hlocal
  have hQ₀_inj : Function.Injective Q₀' := fun P₁ P₂ h ↦ by rw [← hQ₀' P₁, ← hQ₀' P₂, h]
  let bVal : ∀ Q' : Place Fq L', Q'.Completionˣ := fun Q' ↦
    if h : ∃ P', Q₀' P' = Q' then h.choose_spec ▸ u_ch h.choose else 1
  have hbVal_eq (P' : Place Fq F') : bVal (Q₀' P') = u_ch P' := by
    have hex : ∃ P₁, Q₀' P₁ = Q₀' P' := ⟨P', rfl⟩
    dsimp only [bVal]; rw [dite_eq_left hex]
    have hch : hex.choose = P' := hQ₀_inj hex.choose_spec
    generalize hex.choose_spec = hspec; generalize hex.choose = P₁ at hch hspec ⊢
    subst hch; rfl
  have hbVal_ne {P' : Place Fq F'} {Q' : Place Fq L'} (hQF : Q'.restrict Fq F' = P')
      (hne : Q' ≠ Q₀' P') : bVal Q' = 1 := by
    dsimp only [bVal]; refine dite_eq_right ?_
    rintro ⟨P₁, rfl⟩; exact hne (congrArg Q₀' (by rw [← hQF, hQ₀' P₁]))
  have hbad_fin : {Q' : Place Fq L' | Q'.restrict Fq F ∉ S}ᶜ.Finite := by
    have hsub : {Q' : Place Fq L' | Q'.restrict Fq F ∉ S}ᶜ =
        ⋃ P ∈ (S : Set (Place Fq F)), {Q' : Place Fq L' | Q'.restrict Fq F = P} := by ext Q'; simp
    rw [hsub]
    exact S.finite_toSet.biUnion fun P _ ↦ Place.finite_setOf_restrict_eq (k := Fq) (F := F) P
  have hb_int (Q' : Place Fq L') (hQ' : Q'.restrict Fq F ∉ S) :
      (bVal Q' : Q'.Completion) ∈ Q'.completionPlace.integers ∧
        (((bVal Q')⁻¹ : Q'.Completionˣ) : Q'.Completion) ∈ Q'.completionPlace.integers := by
    by_cases h : ∃ P', Q₀' P' = Q'
    · obtain ⟨P', rfl⟩ := h; rw [hbVal_eq P']
      exact hu_int P' (by rwa [← hQ₀' P', Place.restrict_restrict])
    · rw [show bVal Q' = 1 from dite_eq_right h, inv_one, Units.val_one]
      exact ⟨OneMemClass.one_mem _, OneMemClass.one_mem _⟩
  let b1 : FunctionFieldAdeleRing Fq L' :=
    ⟨fun Q' ↦ (bVal Q' : Q'.Completion),
      Filter.eventually_cofinite.2 (hbad_fin.subset fun Q' hQ' hmem ↦ hQ' (hb_int Q' hmem).1)⟩
  let b2 : FunctionFieldAdeleRing Fq L' :=
    ⟨fun Q' ↦ (((bVal Q')⁻¹ : Q'.Completionˣ) : Q'.Completion),
      Filter.eventually_cofinite.2 (hbad_fin.subset fun Q' hQ' hmem ↦ hQ' (hb_int Q' hmem).2)⟩
  let b : FunctionFieldIdeleGroup Fq L' :=
    Units.mk b1 b2 (by ext Q'; exact (bVal Q').val_inv) (by ext Q'; exact (bVal Q').inv_val)
  refine ⟨b, Units.ext ?_⟩
  ext P'
  rw [coe_ffIdeleNorm]
  change (ffAdeleNorm Fq F' L' hF' b.val) P' = _
  rw [ffAdeleNorm_apply, finprod_eq_single _ ⟨Q₀' P', hQ₀' P'⟩]
  · change (let _ := P'.completionExtensionAlgebra (Q₀' P') (hQ₀' P');
      Algebra.norm P'.Completion (bVal (Q₀' P') : (Q₀' P').Completion)) = _
    rw [hbVal_eq P']; exact hu_norm P'
  · rintro ⟨Q', hQ'⟩ hne
    change (let _ := P'.completionExtensionAlgebra Q' hQ';
      Algebra.norm P'.Completion (bVal Q' : Q'.Completion)) = 1
    rw [hbVal_ne hQ' (fun h ↦ hne (Subtype.ext h)), Units.val_one]
    let _ := P'.completionExtensionAlgebra Q' hQ'
    exact map_one (Algebra.norm P'.Completion)

end TauCeti.FunctionField
