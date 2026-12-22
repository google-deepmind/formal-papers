module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.BrauerArtin

import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import TauCeti.Analysis.Analytic.Order
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# Heilbronn Character, Aramata–Brauer Theorem, and Heilbronn–Stark Descent

Pure-proof under standard Lean axioms of Heilbronn's character theory (1973), the Aramata–Brauer
theorem on analytic
orders of Dedekind zeta functions in Galois extensions, and Stark's (1974) / Heilbronn–Stark
quadratic subfield descent for simple real zeros of `dedekindZetaC L`, conditional only on the
global analytic continuation of `dedekindZetaC` and primitive Hecke `L`-functions `heckeLFunctionC`.

## Main definitions

- `TauCeti.LFunctions.heilbronnChar`: Heilbronn's virtual character `θ_G : ClassFunction ℂ Gal(L/F)`
  at `β₁ ∈ (0, 1)`, constructed via Brauer monomial induction (`BrauerArtin`).

## Main results

- `TauCeti.LFunctions.characterPairing_heilbronnChar_ind`:
  `⟨θ_G, Ind_H^G χ⟩ = subCharOrd F L β₁ H χ`.
- `TauCeti.LFunctions.heilbronnChar_apply_eq_sum_zpowers`:
  `θ_G(g) = ∑ χ : ⟨g⟩ →* ℂˣ, subCharOrd F L β₁ ⟨g⟩ χ * χ(g)`.
- `TauCeti.LFunctions.heilbronnChar_one`:
  `θ_G(1) = analyticOrderNatAt (dedekindZetaC L) β₁`.
- `TauCeti.LFunctions.norm_heilbronnChar_le`:
  `‖θ_G(g)‖ ≤ analyticOrderNatAt (dedekindZetaC L) β₁`.
- `TauCeti.LFunctions.aramataBrauer_analyticOrderNatAt_le`:
  `analyticOrderNatAt (dedekindZetaC E) β₁ ≤ analyticOrderNatAt (dedekindZetaC L) β₁`.
- `TauCeti.LFunctions.heilbronnStark_quadratic_subfield_descent` and
  `TauCeti.LFunctions.heilbronnStark_quadratic_subfield_descent_univ`:
  a simple real zero `β₁ ∈ (0, 1)` of `dedekindZetaC L` descends to an intermediate field `E` with
  `[E : F] ≤ 2` and `∀ K : IntermediateField F L, dedekindZetaC K β₁ = 0 ↔ E ≤ K`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain _root_.NumberField Set
open scoped BigOperators NumberField Pointwise Topology

namespace TauCeti.LFunctions

/-! ### 1. Heilbronn's Virtual Character `θ_G` -/

section HeilbronnChar

variable (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra F L] [IsGalois F L]

/-- Chosen Brauer monomial presentation of the `i`-th irreducible character of `Gal(L/F)`. -/
private def irrMonomialCoeffs (i : Fin (Nat.card (ConjClasses Gal(L/F)))) :
    (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ :=
  (mem_range_monomialIndHom_of_mem_virtualCharacters
    (TauCeti.irreducibleCharacter_mem_virtualCharacters (G := Gal(L/F)) i)).choose

omit [IsGalois F L] in
private theorem monomialIndHom_irrMonomialCoeffs (i : Fin (Nat.card (ConjClasses Gal(L/F)))) :
    monomialIndHom Gal(L/F) (irrMonomialCoeffs F L i) =
      TauCeti.irreducibleCharacter ℂ i :=
  (mem_range_monomialIndHom_of_mem_virtualCharacters
    (TauCeti.irreducibleCharacter_mem_virtualCharacters (G := Gal(L/F)) i)).choose_spec

/-- The integer multiplicity `n(χ_i, β₁)` of the `i`-th irreducible character in Heilbronn's
virtual character at `β₁`. -/
private def heilbronnCoeff (β₁ : ℝ) (i : Fin (Nat.card (ConjClasses Gal(L/F)))) : ℤ :=
  ∑ p ∈ (irrMonomialCoeffs F L i).support,
    irrMonomialCoeffs F L i p * (subCharOrd F L β₁ p.1 p.2 : ℤ)

/-- **Heilbronn's virtual character `θ_G`** attached to `L/F` at `β₁ ∈ (0, 1)`:
`θ_G = ∑ i, n(χ_i, β₁) · χ_i`, where `n(χ_i, β₁) ∈ ℤ` is the Artin vanishing order of `χ_i`
defined via Brauer's induction theorem and monomiality of elementary groups. -/
def heilbronnChar (β₁ : ℝ) : TauCeti.ClassFunction ℂ Gal(L/F) :=
  ∑ i : Fin (Nat.card (ConjClasses Gal(L/F))),
    (heilbronnCoeff F L β₁ i : ℂ) •
      TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation ℂ i)

private theorem coe_heilbronnChar (β₁ : ℝ) :
    ((heilbronnChar F L β₁ : TauCeti.ClassFunction ℂ Gal(L/F)) : Gal(L/F) → ℂ) =
      ∑ i : Fin (Nat.card (ConjClasses Gal(L/F))),
        (heilbronnCoeff F L β₁ i : ℂ) • TauCeti.irreducibleCharacter ℂ i := by
  change ((∑ i : Fin (Nat.card (ConjClasses Gal(L/F))),
    (heilbronnCoeff F L β₁ i : ℂ) •
      TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation ℂ i) :
      TauCeti.ClassFunction ℂ Gal(L/F)) : Gal(L/F) → ℂ) = _
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SetLike.val_smul]
  congr 1
  funext g
  rw [TauCeti.ClassFunction.ofCharacter_apply, TauCeti.character_irreducibleRepresentation]

@[simp]
theorem heilbronnChar_mem_virtualCharacters (β₁ : ℝ) :
    ((heilbronnChar F L β₁ : TauCeti.ClassFunction ℂ Gal(L/F)) : Gal(L/F) → ℂ) ∈
      TauCeti.virtualCharacters ℂ Gal(L/F) :=
  TauCeti.mem_virtualCharacters_iff.mpr ⟨heilbronnCoeff F L β₁, coe_heilbronnChar F L β₁⟩

/-- **Heilbronn's pairing identity**: for every subgroup `H ≤ Gal(L/F)` and every linear character
`χ : H →* ℂˣ`, `⟨θ_G, Ind_H^G χ⟩_G = subCharOrd F L β₁ H χ`. -/
theorem characterPairing_heilbronnChar_ind
    (hζ_ana : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (hL_diff : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (hL_eq : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    {β₁ : ℝ} (hβ0 : 0 < β₁) (hβ1 : β₁ < 1)
    [Fintype Gal(L/F)] (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) :
    TauCeti.ClassFunction.characterPairing (heilbronnChar F L β₁)
        (Subgroup.indClassFunction H (linearClassFunction χ)) =
      (subCharOrd F L β₁ H χ : ℂ) := by
  classical
  have hmem := indClassFun_linear_mem_virtualCharacters H χ
  obtain ⟨d, hd⟩ := TauCeti.mem_virtualCharacters_iff.mp hmem
  have hd_cf : ((Subgroup.indClassFunction H (linearClassFunction χ) :
      TauCeti.ClassFunction ℂ Gal(L/F)) : Gal(L/F) → ℂ) =
      ∑ i, (d i : ℂ) • TauCeti.irreducibleCharacter ℂ i := by
    rw [← hd]
    funext g
    rw [Subgroup.indClassFunction_apply]
    congr 1
    exact funext (linearClassFunction_apply χ)
  rw [TauCeti.characterPairing_eq_intCast_sum (coe_heilbronnChar F L β₁) hd_cf]
  let c : (Σ H' : Subgroup Gal(L/F), H' →* ℂˣ) →₀ ℤ :=
    Finsupp.single ⟨H, χ⟩ 1 -
      ∑ i : Fin (Nat.card (ConjClasses Gal(L/F))), d i • irrMonomialCoeffs F L i
  have hc0 : monomialIndHom Gal(L/F) c = 0 := by
    simp only [c, map_sub, map_sum, map_zsmul, monomialIndHom_single,
      monomialIndHom_irrMonomialCoeffs]
    rw [hd]
    have hsum : (∑ i : Fin (Nat.card (ConjClasses Gal(L/F))),
        d i • TauCeti.irreducibleCharacter ℂ i) =
        ∑ i, (d i : ℂ) • TauCeti.irreducibleCharacter ℂ i :=
      Finset.sum_congr rfl fun i _ ↦ (Int.cast_smul_eq_zsmul ℂ (d i) _).symm
    rw [hsum, sub_self]
  let Ψ : ((Σ H' : Subgroup Gal(L/F), H' →* ℂˣ) →₀ ℤ) →+ ℤ :=
    (Finsupp.linearCombination ℤ
      (fun p : (Σ H' : Subgroup Gal(L/F), H' →* ℂˣ) ↦
        (subCharOrd F L β₁ p.1 p.2 : ℤ))).toAddMonoidHom
  have hΨ_apply (x : (Σ H' : Subgroup Gal(L/F), H' →* ℂˣ) →₀ ℤ) :
      Ψ x = ∑ p ∈ x.support, x p * (subCharOrd F L β₁ p.1 p.2 : ℤ) := by
    change (Finsupp.linearCombination ℤ _ x) = _
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
  have hΨ0 : Ψ c = 0 := by
    rw [hΨ_apply]
    exact sum_subCharOrd_eq_zero_of_monomialIndHom_eq_zero F L hζ_ana hL_diff hL_eq hβ0 hβ1 c hc0
  have hΨc : Ψ c = (subCharOrd F L β₁ H χ : ℤ) -
      ∑ i : Fin (Nat.card (ConjClasses Gal(L/F))), d i * heilbronnCoeff F L β₁ i := by
    have h1 : Ψ (Finsupp.single ⟨H, χ⟩ 1) = (subCharOrd F L β₁ H χ : ℤ) := by
      rw [hΨ_apply]; simp
    have h2 : ∀ i, Ψ (irrMonomialCoeffs F L i) = heilbronnCoeff F L β₁ i := fun i ↦ by
      rw [hΨ_apply, heilbronnCoeff]
    simp only [c, map_sub, map_sum, map_zsmul, zsmul_eq_mul, Int.cast_id, h1, h2]
  have heq_int : ∑ i, heilbronnCoeff F L β₁ i * d i = (subCharOrd F L β₁ H χ : ℤ) := by
    have hsub : (subCharOrd F L β₁ H χ : ℤ) = ∑ i, d i * heilbronnCoeff F L β₁ i :=
      sub_eq_zero.mp (hΨc.symm.trans hΨ0)
    rw [hsub]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [heq_int, Int.cast_natCast]

/-- **Takagi–Artin factorization for cyclic subgroups `⟨g⟩ ≤ Gal(L/F)`**:
`∑ χ : ⟨g⟩ →* ℂˣ, subCharOrd F L β₁ ⟨g⟩ χ = analyticOrderNatAt (dedekindZetaC L) β₁`. -/
theorem sum_subCharOrd_zpowers_eq
    (hζ_ana : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (hζ_eq : ∀ (K : Type) [Field K] [NumberField K] {s : ℂ},
      1 < s.re → dedekindZetaC K s = NumberField.dedekindZeta K s)
    (hL_diff : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (hL_eq : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    {β₁ : ℝ} (hβ1 : β₁ < 1) (g : Gal(L/F)) :
    ∑ χ : Subgroup.zpowers g →* ℂˣ, subCharOrd F L β₁ (Subgroup.zpowers g) χ =
      analyticOrderNatAt (dedekindZetaC L) (β₁ : ℂ) := by
  classical
  set C := Subgroup.zpowers g
  set K_C := IntermediateField.fixedField C
  have hβne1 : (β₁ : ℂ) ≠ 1 := fun h ↦ hβ1.ne (Complex.ofReal_inj.mp (by simpa using h))
  let _ : IsGalois K_C L := IsGalois.of_fixed_field L C
  let _ : IsCyclic Gal(L/K_C) :=
    isCyclic_of_surjective (IntermediateField.subgroupEquivAlgEquiv C)
      (IntermediateField.subgroupEquivAlgEquiv C).surjective
  let _ : IsAbelianGalois K_C L := IsAbelianGalois.of_isCyclic K_C L
  have hprod_ana : AnalyticOnNhd ℂ
      (fun z ↦ ∏ χ : C →* ℂˣ, subCharL F L C χ z) {(1 : ℂ)}ᶜ := fun z hz ↦
    Finset.analyticAt_fun_prod _ fun χ _ ↦ subCharL_analyticOnNhd F L hζ_ana hL_diff C χ z hz
  have hev : dedekindZetaC L =ᶠ[𝓝 (2 : ℂ)] fun z ↦ ∏ χ : C →* ℂˣ, subCharL F L C χ z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    rw [hζ_eq L hz, ClassFieldTheory.dedekindZeta_eq_prod_LSeries_primitiveArtinCharacter K_C L hz]
    let eC : (C →* ℂˣ) ≃ (Gal(L/K_C) →* ℂˣ) :=
      { toFun := fun χ ↦ χ.comp (IntermediateField.subgroupEquivAlgEquiv C).symm.toMonoidHom
        invFun := fun ψ ↦ ψ.comp (IntermediateField.subgroupEquivAlgEquiv C).toMonoidHom
        left_inv := fun χ ↦ by apply MonoidHom.ext; intro h; simp
        right_inv := fun ψ ↦ by apply MonoidHom.ext; intro τ; simp }
    rw [← eC.prod_comp]
    refine Finset.prod_congr rfl fun χ _ ↦ ?_
    rw [subCharL_eq_abelianHeckeL_of_isAbelianGalois F L C χ, abelianHeckeL_def, hL_eq _ hz]
    rfl
  have hglobal : EqOn (dedekindZetaC L) (fun z ↦ ∏ χ : C →* ℂˣ, subCharL F L C χ z)
      {(1 : ℂ)}ᶜ :=
    (hζ_ana L).eqOn_of_preconnected_of_eventuallyEq hprod_ana isPreconnected_compl_one
      (by norm_num : (2 : ℂ) ∈ {(1 : ℂ)}ᶜ) hev
  have hevβ : dedekindZetaC L =ᶠ[𝓝 (β₁ : ℂ)] fun z ↦ ∏ χ : C →* ℂˣ, subCharL F L C χ z :=
    Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hβne1) hglobal
  rw [TauCeti.analyticOrderNatAt_congr hevβ]
  simp_rw [subCharOrd_def]
  refine (analyticOrderNatAt_finsetProd Finset.univ (fun χ ↦ subCharL F L C χ) (β₁ : ℂ)
    (fun χ _ ↦ subCharL_analyticOnNhd F L hζ_ana hL_diff C χ (β₁ : ℂ) hβne1)
    (fun χ _ ↦ analyticOrderAt_ne_top_of_apply_two_ne_zero
      (subCharL_analyticOnNhd F L hζ_ana hL_diff C χ)
      (subCharL_two_ne_zero F L hL_eq C χ) hβ1)).symm

/-- **Heilbronn's character evaluation on elements**: for every `g ∈ Gal(L/F)`,
`θ_G(g) = ∑ χ : ⟨g⟩ →* ℂˣ, subCharOrd F L β₁ ⟨g⟩ χ * χ(g)`. -/
theorem heilbronnChar_apply_eq_sum_zpowers
    (hζ_ana : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (hL_diff : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (hL_eq : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    {β₁ : ℝ} (hβ0 : 0 < β₁) (hβ1 : β₁ < 1) (g : Gal(L/F)) :
    (heilbronnChar F L β₁ : Gal(L/F) → ℂ) g =
      ∑ χ : Subgroup.zpowers g →* ℂˣ,
        (subCharOrd F L β₁ (Subgroup.zpowers g) χ : ℂ) *
          (χ ⟨g, Subgroup.mem_zpowers g⟩ : ℂ) := by
  classical
  let _ : Fintype Gal(L/F) := Fintype.ofFinite _
  set C := Subgroup.zpowers g
  let _ : CommGroup C :=
    { mul_comm := fun a b ↦ by
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp a.property
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp b.property
        apply Subtype.ext
        change (a : Gal(L/F)) * b = b * a
        rw [← hm, ← hn, ← zpow_add, ← zpow_add, add_comm] }
  have hG : IsUnit (Nat.card Gal(L/F) : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hC : (Nat.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hpair (χ : C →* ℂˣ) :
      (subCharOrd F L β₁ C χ : ℂ) =
        (Nat.card C : ℂ)⁻¹ *
          ∑ h : C, (χ h : ℂ) * (heilbronnChar F L β₁ : Gal(L/F) → ℂ) (h : Gal(L/F))⁻¹ := by
    rw [← characterPairing_heilbronnChar_ind F L hζ_ana hL_diff hL_eq hβ0 hβ1 C χ,
      TauCeti.ClassFunction.characterPairing_symm,
      TauCeti.characterPairing_ind hG,
      TauCeti.ClassFunction.characterPairing_apply]
    simp only [linearClassFunction_apply, TauCeti.ClassFunction.comap_apply,
      Subgroup.coe_subtype, Subgroup.coe_inv]
  have hsum :
      ∑ χ : C →* ℂˣ, (subCharOrd F L β₁ C χ : ℂ) * (χ ⟨g, Subgroup.mem_zpowers g⟩ : ℂ) =
        (Nat.card C : ℂ)⁻¹ *
          ∑ h : C, (heilbronnChar F L β₁ : Gal(L/F) → ℂ) (h : Gal(L/F))⁻¹ *
            ∑ χ : C →* ℂˣ, (χ (h * ⟨g, Subgroup.mem_zpowers g⟩) : ℂ) := by
    simp_rw [hpair, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [map_mul, Units.val_mul]
    ring
  rw [hsum]
  have horth (h : C) :
      ∑ χ : C →* ℂˣ, (χ (h * ⟨g, Subgroup.mem_zpowers g⟩) : ℂ) =
        if h = ⟨g, Subgroup.mem_zpowers g⟩⁻¹ then (Nat.card C : ℂ) else 0 := by
    rw [CommGroup.sum_monoidHom_apply_eq_ite]
    simp [mul_eq_one_iff_eq_inv]
  simp_rw [horth]
  have hsimp : ∑ h : C, (heilbronnChar F L β₁ : Gal(L/F) → ℂ) (h : Gal(L/F))⁻¹ *
      (if h = ⟨g, Subgroup.mem_zpowers g⟩⁻¹ then (Nat.card C : ℂ) else 0) =
      (heilbronnChar F L β₁ : Gal(L/F) → ℂ) g * (Nat.card C : ℂ) := by
    simp
  rw [hsimp]
  field_simp [hC]

/-- **Heilbronn's character at the identity**:
`θ_G(1) = analyticOrderNatAt (dedekindZetaC L) β₁`. -/
@[simp]
theorem heilbronnChar_one
    (hζ_ana : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (hζ_eq : ∀ (K : Type) [Field K] [NumberField K] {s : ℂ},
      1 < s.re → dedekindZetaC K s = NumberField.dedekindZeta K s)
    (hL_diff : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (hL_eq : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    {β₁ : ℝ} (hβ0 : 0 < β₁) (hβ1 : β₁ < 1) :
    (heilbronnChar F L β₁ : Gal(L/F) → ℂ) 1 =
      (analyticOrderNatAt (dedekindZetaC L) (β₁ : ℂ) : ℂ) := by
  rw [heilbronnChar_apply_eq_sum_zpowers F L hζ_ana hL_diff hL_eq hβ0 hβ1 1]
  have h1 : ∀ χ : Subgroup.zpowers (1 : Gal(L/F)) →* ℂˣ,
      (χ ⟨1, Subgroup.mem_zpowers 1⟩ : ℂ) = 1 := fun χ ↦ by
    change (χ 1 : ℂ) = 1; simp
  simp_rw [h1, mul_one, ← Nat.cast_sum]
  rw [sum_subCharOrd_zpowers_eq F L hζ_ana hζ_eq hL_diff hL_eq hβ1 1]

/-- **Heilbronn's pointwise norm bound**: `‖θ_G(g)‖ ≤ analyticOrderNatAt (dedekindZetaC L) β₁`
for every `g ∈ Gal(L/F)`. -/
theorem norm_heilbronnChar_le
    (hζ_ana : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (hζ_eq : ∀ (K : Type) [Field K] [NumberField K] {s : ℂ},
      1 < s.re → dedekindZetaC K s = NumberField.dedekindZeta K s)
    (hL_diff : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (hL_eq : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    {β₁ : ℝ} (hβ0 : 0 < β₁) (hβ1 : β₁ < 1) (g : Gal(L/F)) :
    ‖(heilbronnChar F L β₁ : Gal(L/F) → ℂ) g‖ ≤
      (analyticOrderNatAt (dedekindZetaC L) (β₁ : ℂ) : ℝ) := by
  classical
  rw [heilbronnChar_apply_eq_sum_zpowers F L hζ_ana hL_diff hL_eq hβ0 hβ1 g]
  refine (norm_sum_le _ _).trans ?_
  have hterm (χ : Subgroup.zpowers g →* ℂˣ) :
      ‖(subCharOrd F L β₁ (Subgroup.zpowers g) χ : ℂ) *
        (χ ⟨g, Subgroup.mem_zpowers g⟩ : ℂ)‖ =
        (subCharOrd F L β₁ (Subgroup.zpowers g) χ : ℝ) := by
    rw [norm_mul, Complex.norm_natCast, norm_monoidHom_units_eq_one, mul_one]
  simp_rw [hterm, ← Nat.cast_sum]
  rw [sum_subCharOrd_zpowers_eq F L hζ_ana hζ_eq hL_diff hL_eq hβ1 g]

end HeilbronnChar

/-! ### 2. Aramata–Brauer Theorem and Heilbronn–Stark Quadratic Subfield Descent -/

section AramataBrauerAndDescent

private theorem exists_unique_eq_one_of_sum_eq_one {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hs : ∑ i ∈ s, f i = 1) : ∃ i₀ ∈ s, f i₀ = 1 ∧ ∀ j ∈ s, j ≠ i₀ → f j = 0 := by
  classical
  have hne : ∃ i₀ ∈ s, f i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i ∈ s, f i = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨i₀, hi₀, hf0⟩ := hne
  have hsplit : f i₀ + ∑ j ∈ s.erase i₀, f j = 1 := by
    rw [Finset.add_sum_erase s f hi₀, hs]
  have hf1 : f i₀ = 1 := by omega
  have hrest0 : ∑ j ∈ s.erase i₀, f j = 0 := by omega
  refine ⟨i₀, hi₀, hf1, fun j hj hne ↦ ?_⟩
  exact Finset.sum_eq_zero_iff.mp hrest0 j (Finset.mem_erase.mpr ⟨hne, hj⟩)

variable (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra F L] [IsGalois F L]

/-- **Aramata–Brauer theorem (fixed-field form)**: for any subgroup `H ≤ Gal(L/F)` and
`β₁ ∈ (0, 1)`, `ord_{β₁}(ζ_{L^H}) ≤ ord_{β₁}(ζ_L)`. -/
theorem aramataBrauer_analyticOrderNatAt_fixedField_le
    (hζ_ana : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (hζ_eq : ∀ (K : Type) [Field K] [NumberField K] {s : ℂ},
      1 < s.re → dedekindZetaC K s = NumberField.dedekindZeta K s)
    (hL_diff : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (hL_eq : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    {β₁ : ℝ} (hβ0 : 0 < β₁) (hβ1 : β₁ < 1) (H : Subgroup Gal(L/F)) :
    analyticOrderNatAt (dedekindZetaC (IntermediateField.fixedField H)) (β₁ : ℂ) ≤
      analyticOrderNatAt (dedekindZetaC L) (β₁ : ℂ) := by
  classical
  let _ : Fintype Gal(L/F) := Fintype.ofFinite _
  have hG : IsUnit (Nat.card Gal(L/F) : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have havg : (analyticOrderNatAt (dedekindZetaC (IntermediateField.fixedField H)) (β₁ : ℂ) : ℂ) =
      (Nat.card H : ℂ)⁻¹ *
        ∑ h : H, (heilbronnChar F L β₁ : Gal(L/F) → ℂ) (h : Gal(L/F))⁻¹ := by
    rw [← subCharOrd_one F L β₁ H,
      ← characterPairing_heilbronnChar_ind F L hζ_ana hL_diff hL_eq hβ0 hβ1 H 1,
      TauCeti.ClassFunction.characterPairing_symm,
      TauCeti.characterPairing_ind hG,
      TauCeti.ClassFunction.characterPairing_apply]
    simp [linearClassFunction_apply]
  have hreal : (analyticOrderNatAt (dedekindZetaC (IntermediateField.fixedField H)) (β₁ : ℂ) : ℝ) ≤
      (analyticOrderNatAt (dedekindZetaC L) (β₁ : ℂ) : ℝ) := by
    have hnorm := congrArg (‖·‖) havg
    rw [Complex.norm_natCast, norm_mul, norm_inv, Complex.norm_natCast] at hnorm
    rw [hnorm]
    have hpos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    calc (Nat.card H : ℝ)⁻¹ *
          ‖∑ h : H, (heilbronnChar F L β₁ : Gal(L/F) → ℂ) (h : Gal(L/F))⁻¹‖
        ≤ (Nat.card H : ℝ)⁻¹ *
            ∑ h : H, ‖(heilbronnChar F L β₁ : Gal(L/F) → ℂ) (h : Gal(L/F))⁻¹‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (Nat.card H : ℝ)⁻¹ *
            ∑ _h : H, (analyticOrderNatAt (dedekindZetaC L) (β₁ : ℂ) : ℝ) := by
          gcongr with h _
          exact norm_heilbronnChar_le F L hζ_ana hζ_eq hL_diff hL_eq hβ0 hβ1 _
      _ = (analyticOrderNatAt (dedekindZetaC L) (β₁ : ℂ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
            inv_mul_cancel_left₀ hpos.ne']
  exact_mod_cast hreal

/-- **Aramata–Brauer theorem (intermediate-field form)**: for any intermediate field `E` of a
finite Galois extension `L/F` and `β₁ ∈ (0, 1)`, `ord_{β₁}(ζ_E) ≤ ord_{β₁}(ζ_L)`. -/
theorem aramataBrauer_analyticOrderNatAt_le
    (hζ_ana : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (hζ_eq : ∀ (K : Type) [Field K] [NumberField K] {s : ℂ},
      1 < s.re → dedekindZetaC K s = NumberField.dedekindZeta K s)
    (hL_diff : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (hL_eq : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    {β₁ : ℝ} (hβ0 : 0 < β₁) (hβ1 : β₁ < 1) (E : IntermediateField F L) :
    analyticOrderNatAt (dedekindZetaC E) (β₁ : ℂ) ≤
      analyticOrderNatAt (dedekindZetaC L) (β₁ : ℂ) := by
  have heq : dedekindZetaC E = dedekindZetaC (IntermediateField.fixedField E.fixingSubgroup) :=
    dedekindZetaC_eq_of_ringEquiv
      (IntermediateField.equivOfEq (IsGalois.fixedField_fixingSubgroup E).symm).toRingEquiv
  rw [heq]
  exact aramataBrauer_analyticOrderNatAt_fixedField_le F L hζ_ana hζ_eq hL_diff hL_eq hβ0 hβ1
    E.fixingSubgroup

/-- **Heilbronn–Stark quadratic subfield descent with full subfield characterization**:
if `β₁ ∈ (0, 1)` is a simple zero of `dedekindZetaC L`, then there exists an intermediate field
`E : IntermediateField F L` with `[E : F] ≤ 2` such that for every intermediate field `K` of `L/F`,
`dedekindZetaC K β₁ = 0 ↔ E ≤ K` (and in particular `dedekindZetaC E β₁ = 0`). -/
theorem heilbronnStark_quadratic_subfield_descent
    (hζ_ana : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (hζ_eq : ∀ (K : Type) [Field K] [NumberField K] {s : ℂ},
      1 < s.re → dedekindZetaC K s = NumberField.dedekindZeta K s)
    (hL_diff : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (hL_eq : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    {β₁ : ℝ} (hβ0 : 0 < β₁) (hβ1 : β₁ < 1)
    (hzL : dedekindZetaC L (β₁ : ℂ) = 0) (hsimple : deriv (dedekindZetaC L) (β₁ : ℂ) ≠ 0) :
    ∃ E : IntermediateField F L, Module.finrank F E ≤ 2 ∧ dedekindZetaC E (β₁ : ℂ) = 0 ∧
      ∀ K : IntermediateField F L, dedekindZetaC K (β₁ : ℂ) = 0 ↔ E ≤ K := by
  classical
  let _ : Fintype Gal(L/F) := Fintype.ofFinite _
  have hβne1 : (β₁ : ℂ) ≠ 1 := fun h ↦ hβ1.ne (Complex.ofReal_inj.mp (by simpa using h))
  have hG : IsUnit (Nat.card Gal(L/F) : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hordL : analyticOrderNatAt (dedekindZetaC L) (β₁ : ℂ) = 1 := by
    rw [analyticOrderNatAt,
      (hζ_ana L (β₁ : ℂ) hβne1).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzL hsimple,
      ENat.toNat_one]
  -- Step 1: On every element `g ∈ G`, `‖θ_G(g)‖ = 1` because the cyclic sum of orders is `1`.
  have hnorm_one (g : Gal(L/F)) : ‖(heilbronnChar F L β₁ : Gal(L/F) → ℂ) g‖ = 1 := by
    set C := Subgroup.zpowers g
    have hsum1 : ∑ χ : C →* ℂˣ, subCharOrd F L β₁ C χ = 1 :=
      (sum_subCharOrd_zpowers_eq F L hζ_ana hζ_eq hL_diff hL_eq hβ1 g).trans hordL
    obtain ⟨χ₀, -, hχ₀1, hrest⟩ :=
      exists_unique_eq_one_of_sum_eq_one Finset.univ (fun χ : C →* ℂˣ ↦ subCharOrd F L β₁ C χ) hsum1
    rw [heilbronnChar_apply_eq_sum_zpowers F L hζ_ana hL_diff hL_eq hβ0 hβ1 g,
      Finset.sum_eq_single χ₀
        (fun χ _ hne ↦ by rw [hrest χ (Finset.mem_univ χ) hne, Nat.cast_zero, zero_mul])
        (fun hnot ↦ absurd (Finset.mem_univ χ₀) hnot),
      hχ₀1, Nat.cast_one, one_mul]
    exact norm_monoidHom_units_eq_one χ₀ ⟨g, Subgroup.mem_zpowers g⟩
  -- Step 2: `⟨θ_G, θ_G⟩ = 1` and `θ_G(1) = 1`, so `θ_G` is an irreducible character of degree `1`.
  have hpair_self : TauCeti.ClassFunction.characterPairing (heilbronnChar F L β₁)
      (heilbronnChar F L β₁) = 1 := by
    rw [TauCeti.ClassFunction.characterPairing_apply]
    have hterm (g : Gal(L/F)) :
        (heilbronnChar F L β₁ : Gal(L/F) → ℂ) g *
          (heilbronnChar F L β₁ : Gal(L/F) → ℂ) g⁻¹ = 1 := by
      rw [← TauCeti.conj_apply_of_mem_virtualCharacters
        (heilbronnChar_mem_virtualCharacters F L β₁) g, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hnorm_one g, one_pow, Complex.ofReal_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
      inv_mul_cancel₀ hG.ne_zero]
  have hθ1 : (heilbronnChar F L β₁ : Gal(L/F) → ℂ) 1 = (1 : ℕ) := by
    rw [heilbronnChar_one F L hζ_ana hζ_eq hL_diff hL_eq hβ0 hβ1, hordL, Nat.cast_one]
  have hirr : ((heilbronnChar F L β₁ : TauCeti.ClassFunction ℂ Gal(L/F)) : Gal(L/F) → ℂ) ∈
      TauCeti.irreducibleCharacters ℂ Gal(L/F) :=
    TauCeti.mem_irreducibleCharacters_of_characterPairing_self_eq_one
      (heilbronnChar_mem_virtualCharacters F L β₁) hpair_self hθ1
  obtain ⟨χ₀, hχ₀⟩ := exists_monoidHom_of_mem_irreducibleCharacters_deg_one hirr
    (by simpa using hθ1)
  -- Step 3: `χ₀` is real (`χ₀ * χ₀ = 1`) by conjugation symmetry `subCharOrd ⊤ χ₀⁻¹ = 1`.
  have hpair_top (ψ : (⊤ : Subgroup Gal(L/F)) →* ℂˣ) :
      (subCharOrd F L β₁ ⊤ ψ : ℂ) =
        (Nat.card Gal(L/F) : ℂ)⁻¹ *
          ∑ g : Gal(L/F), (ψ ⟨g, Subgroup.mem_top g⟩ : ℂ) * (χ₀ g⁻¹ : ℂ) := by
    rw [← characterPairing_heilbronnChar_ind F L hζ_ana hL_diff hL_eq hβ0 hβ1 ⊤ ψ,
      TauCeti.ClassFunction.characterPairing_symm,
      TauCeti.characterPairing_ind hG,
      TauCeti.ClassFunction.characterPairing_apply]
    simp only [linearClassFunction_apply, TauCeti.ClassFunction.comap_apply,
      Subgroup.coe_subtype, Subgroup.coe_inv, hχ₀]
    rw [show Nat.card (⊤ : Subgroup Gal(L/F)) = Nat.card Gal(L/F) from
      Nat.card_congr Subgroup.topEquiv.toEquiv]
    congr 1
    exact Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ fun _ ↦ rfl
  let χ₀_top : (⊤ : Subgroup Gal(L/F)) →* ℂˣ := χ₀.comp (⊤ : Subgroup Gal(L/F)).subtype
  have hord_χ₀ : subCharOrd F L β₁ ⊤ χ₀_top = 1 := by
    have hc : (subCharOrd F L β₁ ⊤ χ₀_top : ℂ) = 1 := by
      rw [hpair_top]
      have h1 (g : Gal(L/F)) : (χ₀_top ⟨g, Subgroup.mem_top g⟩ : ℂ) * (χ₀ g⁻¹ : ℂ) = 1 := by
        simp [χ₀_top]
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
        inv_mul_cancel₀ hG.ne_zero]
    exact Nat.cast_injective (R := ℂ) (by simpa using hc)
  have hord_inv : subCharOrd F L β₁ ⊤ χ₀_top⁻¹ = 1 := by
    rw [subCharOrd_inv F L hζ_ana hL_diff hL_eq hβ0 hβ1 ⊤ χ₀_top, hord_χ₀]
  have hχ₀_sq : χ₀ * χ₀ = 1 := by
    by_contra hne
    have h0 := sum_monoidHom_units_eq_zero_of_ne_one (H := Gal(L/F)) hne
    have hc := hpair_top χ₀_top⁻¹
    rw [hord_inv, Nat.cast_one] at hc
    have hsum_eq : ∑ g : Gal(L/F), (χ₀_top⁻¹ ⟨g, Subgroup.mem_top g⟩ : ℂ) * (χ₀ g⁻¹ : ℂ) = 0 := by
      have hterm (g : Gal(L/F)) :
          (χ₀_top⁻¹ ⟨g, Subgroup.mem_top g⟩ : ℂ) * (χ₀ g⁻¹ : ℂ) = ((χ₀ * χ₀) g⁻¹ : ℂ) := by
        simp [χ₀_top, MonoidHom.inv_apply, MonoidHom.mul_apply, map_inv]
      simp_rw [hterm]
      exact (Fintype.sum_equiv (Equiv.inv Gal(L/F))
        (fun g : Gal(L/F) ↦ ((χ₀ * χ₀) g⁻¹ : ℂ)) (fun g : Gal(L/F) ↦ ((χ₀ * χ₀) g : ℂ))
        (fun _ ↦ rfl)).trans h0
    rw [hsum_eq, mul_zero] at hc
    exact one_ne_zero hc
  -- Step 4: For any subgroup `H ≤ G`, `ord_{β₁}(ζ_{L^H})` is `1` if `H ≤ ker χ₀`, else `0`.
  have hord_fixed (H : Subgroup Gal(L/F)) :
      analyticOrderNatAt (dedekindZetaC (IntermediateField.fixedField H)) (β₁ : ℂ) =
        if H ≤ χ₀.ker then 1 else 0 := by
    have hHne : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have havg : (analyticOrderNatAt (dedekindZetaC (IntermediateField.fixedField H)) (β₁ : ℂ) : ℂ) =
        (Nat.card H : ℂ)⁻¹ * ∑ h : H, ((χ₀.comp H.subtype) h⁻¹ : ℂ) := by
      rw [← subCharOrd_one F L β₁ H,
        ← characterPairing_heilbronnChar_ind F L hζ_ana hL_diff hL_eq hβ0 hβ1 H 1,
        TauCeti.ClassFunction.characterPairing_symm,
        TauCeti.characterPairing_ind hG,
        TauCeti.ClassFunction.characterPairing_apply]
      simp only [linearClassFunction_apply, MonoidHom.one_apply, Units.val_one, one_mul,
        TauCeti.ClassFunction.comap_apply, Subgroup.coe_subtype, hχ₀,
        MonoidHom.comp_apply, map_inv]
    by_cases hH : H ≤ χ₀.ker
    · simp only [hH, ite_true]
      have h1 (h : H) : ((χ₀.comp H.subtype) h⁻¹ : ℂ) = 1 := by
        have hmem : (h : Gal(L/F)) ∈ χ₀.ker := hH h.property
        simp [MonoidHom.mem_ker.mp hmem]
      simp_rw [h1] at havg
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
        inv_mul_cancel₀ hHne] at havg
      exact Nat.cast_injective (R := ℂ) (by simpa using havg)
    · simp only [hH, ite_false]
      have hne1 : χ₀.comp H.subtype ≠ 1 := by
        intro h1
        apply hH
        intro h hh
        have := DFunLike.congr_fun h1 ⟨h, hh⟩
        simpa [MonoidHom.mem_ker] using this
      have hsum0 : ∑ h : H, ((χ₀.comp H.subtype) h⁻¹ : ℂ) = 0 :=
        (Fintype.sum_equiv (Equiv.inv H)
          (fun h : H ↦ ((χ₀.comp H.subtype) h⁻¹ : ℂ)) (fun h : H ↦ ((χ₀.comp H.subtype) h : ℂ))
          (fun _ ↦ rfl)).trans (sum_monoidHom_units_eq_zero_of_ne_one hne1)
      rw [hsum0, mul_zero] at havg
      exact Nat.cast_injective (R := ℂ) (by simpa using havg)
  -- Step 5: Set `E := fixedField χ₀.ker`. Then `[E : F] ≤ 2` and `ζ_K(β₁) = 0 ↔ E ≤ K`.
  let E : IntermediateField F L := IntermediateField.fixedField χ₀.ker
  have hdegE : Module.finrank F E ≤ 2 := by
    have hidx : χ₀.ker.index ≤ 2 := by
      have hinj : Function.Injective (QuotientGroup.kerLift χ₀) :=
        QuotientGroup.kerLift_injective χ₀
      let S : Finset ℂˣ := {1, -1}
      have hmaps : ∀ q : Gal(L/F) ⧸ χ₀.ker, QuotientGroup.kerLift χ₀ q ∈ S := by
        intro q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        have hg2 : (χ₀ g : ℂ) * (χ₀ g : ℂ) = 1 := by
          have := congrArg Units.val (DFunLike.congr_fun hχ₀_sq g)
          simpa [MonoidHom.mul_apply] using this
        have h1or : (χ₀ g : ℂ) = 1 ∨ (χ₀ g : ℂ) = -1 := mul_self_eq_one_iff.mp hg2
        simp only [S, QuotientGroup.kerLift_mk, Finset.mem_insert, Finset.mem_singleton]
        rcases h1or with h1 | hm1
        · exact Or.inl (Units.ext h1)
        · exact Or.inr (Units.ext hm1)
      let _ : Fintype (Gal(L/F) ⧸ χ₀.ker) := Fintype.ofFinite _
      have hcard_le : Fintype.card (Gal(L/F) ⧸ χ₀.ker) ≤ S.card := by
        have hsub : Finset.univ.image (QuotientGroup.kerLift χ₀) ⊆ S := by
          intro u hu
          obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hu
          exact hmaps q
        calc Fintype.card (Gal(L/F) ⧸ χ₀.ker)
            = (Finset.univ.image (QuotientGroup.kerLift χ₀)).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ S.card := Finset.card_le_card hsub
      have hS2 : S.card ≤ 2 := Finset.card_le_two
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      exact hcard_le.trans hS2
    have hmul := Module.finrank_mul_finrank F E L
    rw [IntermediateField.finrank_fixedField_eq_card χ₀.ker] at hmul
    have hcard : Nat.card χ₀.ker * χ₀.ker.index = Module.finrank F L := by
      rw [Subgroup.card_mul_index, IsGalois.card_aut_eq_finrank]
    have hpos : 0 < Nat.card χ₀.ker := Nat.card_pos
    have heq : Module.finrank F E = χ₀.ker.index := by nlinarith
    rwa [heq]
  have hchar (K : IntermediateField F L) : dedekindZetaC K (β₁ : ℂ) = 0 ↔ E ≤ K := by
    have hK_eq : dedekindZetaC K = dedekindZetaC (IntermediateField.fixedField K.fixingSubgroup) :=
      dedekindZetaC_eq_of_ringEquiv
        (IntermediateField.equivOfEq (IsGalois.fixedField_fixingSubgroup K).symm).toRingEquiv
    have hK_ne_top : analyticOrderAt (dedekindZetaC (IntermediateField.fixedField K.fixingSubgroup))
        (β₁ : ℂ) ≠ ⊤ := by
      refine analyticOrderAt_ne_top_of_apply_two_ne_zero (hζ_ana _) ?_ hβ1
      rw [← subCharL_one F L K.fixingSubgroup]
      exact subCharL_two_ne_zero F L hL_eq K.fixingSubgroup 1
    rw [hK_eq, ← not_iff_not]
    change dedekindZetaC (IntermediateField.fixedField K.fixingSubgroup) (β₁ : ℂ) ≠ 0 ↔ ¬ E ≤ K
    have hzero_iff :
        analyticOrderNatAt (dedekindZetaC (IntermediateField.fixedField K.fixingSubgroup))
          (β₁ : ℂ) = 0 ↔
        dedekindZetaC (IntermediateField.fixedField K.fixingSubgroup) (β₁ : ℂ) ≠ 0 := by
      rw [analyticOrderNatAt, ENat.toNat_eq_zero, or_iff_left hK_ne_top,
        (hζ_ana _ (β₁ : ℂ) hβne1).analyticOrderAt_eq_zero]
    rw [← hzero_iff, hord_fixed K.fixingSubgroup]
    have hle_iff : E ≤ K ↔ K.fixingSubgroup ≤ χ₀.ker := by
      constructor
      · intro hle
        have h1 := IntermediateField.fixingSubgroup_antitone hle
        rwa [IntermediateField.fixingSubgroup_fixedField] at h1
      · intro hle
        rw [← IsGalois.fixedField_fixingSubgroup K]
        exact IntermediateField.fixedField_le hle
    rw [hle_iff]
    by_cases h : K.fixingSubgroup ≤ χ₀.ker <;> simp [h]
  exact ⟨E, hdegE, (hchar E).mpr le_rfl, hchar⟩

/-- **Subfield containment lemma (subgroup fixed-field form)**: under the hypotheses of
`heilbronnStark_quadratic_subfield_descent`, the quadratic subfield `E` satisfies
`dedekindZetaC (fixedField H) β₁ = 0 ↔ E ≤ fixedField H` for every subgroup `H ≤ Gal(L/F)`. -/
theorem heilbronnStark_fixedField_eq_zero_iff
    (hζ_ana : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (hζ_eq : ∀ (K : Type) [Field K] [NumberField K] {s : ℂ},
      1 < s.re → dedekindZetaC K s = NumberField.dedekindZeta K s)
    (hL_diff : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (hL_eq : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    {β₁ : ℝ} (hβ0 : 0 < β₁) (hβ1 : β₁ < 1)
    (hzL : dedekindZetaC L (β₁ : ℂ) = 0) (hsimple : deriv (dedekindZetaC L) (β₁ : ℂ) ≠ 0) :
    ∃ E : IntermediateField F L, Module.finrank F E ≤ 2 ∧ dedekindZetaC E (β₁ : ℂ) = 0 ∧
      ∀ H : Subgroup Gal(L/F),
        dedekindZetaC (IntermediateField.fixedField H) (β₁ : ℂ) = 0 ↔
          E ≤ IntermediateField.fixedField H := by
  obtain ⟨E, hdeg, hzE, hchar⟩ :=
    heilbronnStark_quadratic_subfield_descent F L hζ_ana hζ_eq hL_diff hL_eq hβ0 hβ1 hzL hsimple
  exact ⟨E, hdeg, hzE, fun H ↦ hchar (IntermediateField.fixedField H)⟩

end AramataBrauerAndDescent

/-! ### 3. Universe-Polymorphic Heilbronn–Stark Descent -/

section UniverseDescent

private theorem transfer_quadratic_descent.{u, v}
    (hζ_ana : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (hζ_eq : ∀ (K : Type) [Field K] [NumberField K] {s : ℂ},
      1 < s.re → dedekindZetaC K s = NumberField.dedekindZeta K s)
    (hL_diff : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (hL_eq : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    {F : Type u} {L : Type v} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L]
    (F₀ L₀ : Type) [Field F₀] [NumberField F₀] [Field L₀] [NumberField L₀] [Algebra F₀ L₀]
    (eF : F ≃ₐ[ℚ] F₀) (eL : L₀ ≃ₐ[ℚ] L)
    (heFL : ∀ x : F, eL (algebraMap F₀ L₀ (eF x)) = algebraMap F L x)
    {β₁ : ℝ} (hβ0 : 0 < β₁) (hβ1 : β₁ < 1)
    (hzL : dedekindZetaC L (β₁ : ℂ) = 0) (hsimple : deriv (dedekindZetaC L) (β₁ : ℂ) ≠ 0) :
    ∃ E : IntermediateField F L, Module.finrank F E ≤ 2 ∧ dedekindZetaC E (β₁ : ℂ) = 0 := by
  have heFL_inv (x : F₀) : eL (algebraMap F₀ L₀ x) = algebraMap F L (eF.symm x) := by
    simpa only [AlgEquiv.apply_symm_apply] using heFL (eF.symm x)
  let _ : Module.Finite F₀ L₀ := Module.Finite.of_restrictScalars_finite ℚ F₀ L₀
  have hfin_FL : Module.finrank F₀ L₀ = Module.finrank F L := by
    have ht1 := Module.finrank_mul_finrank ℚ F L
    have ht2 := Module.finrank_mul_finrank ℚ F₀ L₀
    have hqF : Module.finrank ℚ F₀ = Module.finrank ℚ F := eF.toLinearEquiv.finrank_eq.symm
    have hqL : Module.finrank ℚ L₀ = Module.finrank ℚ L := eL.toLinearEquiv.finrank_eq
    have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
    nlinarith
  let eGal : (L ≃ₐ[F] L) ≃ (L₀ ≃ₐ[F₀] L₀) :=
    { toFun := fun σ ↦
        AlgEquiv.ofCommutes (eL.toRingEquiv.trans (σ.toRingEquiv.trans eL.symm.toRingEquiv))
          fun a ↦ by
            change eL.symm (σ (eL (algebraMap F₀ L₀ a))) = algebraMap F₀ L₀ a
            rw [heFL_inv, σ.commutes, ← heFL_inv, eL.symm_apply_apply]
      invFun := fun τ ↦
        AlgEquiv.ofCommutes (eL.symm.toRingEquiv.trans (τ.toRingEquiv.trans eL.toRingEquiv))
          fun a ↦ by
            change eL (τ (eL.symm (algebraMap F L a))) = algebraMap F L a
            have h1 : eL.symm (algebraMap F L a) = algebraMap F₀ L₀ (eF a) := by
              rw [← heFL, eL.symm_apply_apply]
            rw [h1, τ.commutes, heFL]
      left_inv := fun σ ↦ by ext x; simp
      right_inv := fun τ ↦ by ext x; simp }
  let _ : IsGalois F₀ L₀ := IsGalois.of_card_aut_eq_finrank F₀ L₀ <| by
    rw [Nat.card_congr eGal.symm, IsGalois.card_aut_eq_finrank, hfin_FL]
  have hzeta_eq : dedekindZetaC L₀ = dedekindZetaC L := dedekindZetaC_eq_of_ringEquiv eL.toRingEquiv
  obtain ⟨E₀, hdegE₀, hzE₀, -⟩ :=
    heilbronnStark_quadratic_subfield_descent F₀ L₀ hζ_ana hζ_eq hL_diff hL_eq hβ0 hβ1
      (by rwa [hzeta_eq]) (by rwa [hzeta_eq])
  let E : IntermediateField F L :=
    { (E₀.toSubfield.map eL.toRingHom) with
      algebraMap_mem' := fun x ↦ ⟨algebraMap F₀ L₀ (eF x), E₀.algebraMap_mem (eF x), heFL x⟩ }
  let eE : E₀ ≃ₐ[ℚ] E :=
    AlgEquiv.ofCommutes
      { toFun := fun y ↦ ⟨eL y.val, ⟨y.val, y.property, rfl⟩⟩
        invFun := fun y ↦
          ⟨eL.symm y.val, by
            rcases y.property with ⟨x, hx, hxy⟩
            have : eL.symm y.val = x := by
              rw [← hxy]; exact eL.symm_apply_apply x
            rwa [this]⟩
        left_inv := fun y ↦ Subtype.ext (eL.symm_apply_apply y.val)
        right_inv := fun y ↦ Subtype.ext (eL.apply_symm_apply y.val)
        map_mul' := fun a b ↦ Subtype.ext (map_mul eL a.val b.val)
        map_add' := fun a b ↦ Subtype.ext (map_add eL a.val b.val) }
      fun q ↦ Subtype.ext (eL.commutes q)
  have hfin : Module.finrank F E = Module.finrank F₀ E₀ := by
    have ht1 := Module.finrank_mul_finrank ℚ F E
    have ht2 := Module.finrank_mul_finrank ℚ F₀ E₀
    have hqF : Module.finrank ℚ F₀ = Module.finrank ℚ F := eF.toLinearEquiv.finrank_eq.symm
    have hqE : Module.finrank ℚ E₀ = Module.finrank ℚ E := eE.toLinearEquiv.finrank_eq
    have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
    nlinarith
  refine ⟨E, hfin.le.trans hdegE₀, ?_⟩
  rw [← dedekindZetaC_eq_of_ringEquiv eE.toRingEquiv]
  exact hzE₀

/-- **Universe-polymorphic Heilbronn–Stark quadratic subfield descent**: lowers any Galois
extension `L / F` of number fields in arbitrary universes `u, v` to `Type 0` via `Shrink.{0}` and
transfers the quadratic subfield `E : IntermediateField F L` back. Matches the exact shape of
Part 7 in `HeckeZeroExplicit.lean`. -/
theorem heilbronnStark_quadratic_subfield_descent_univ.{u, v}
    (hζ_ana : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (hζ_eq : ∀ (K : Type) [Field K] [NumberField K] {s : ℂ},
      1 < s.re → dedekindZetaC K s = NumberField.dedekindZeta K s)
    (hL_diff : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (hL_eq : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    {F : Type u} {L : Type v} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L] {β₁ : ℝ}
    (hβ0 : 0 < β₁) (hβ1 : β₁ < 1)
    (hzL : dedekindZetaC L (β₁ : ℂ) = 0) (hsimple : deriv (dedekindZetaC L) (β₁ : ℂ) ≠ 0) :
    ∃ E : IntermediateField F L, Module.finrank F E ≤ 2 ∧ dedekindZetaC E (β₁ : ℂ) = 0 := by
  let _ : Small.{0} L := small_of_injective (Module.finBasis ℚ L).repr.injective
  let L₀ : Type := Shrink.{0} L
  let eL : L₀ ≃ₐ[ℚ] L := Shrink.algEquiv.{0} ℚ L
  let _ : NumberField L₀ :=
    { to_charZero := RingHom.charZero eL.toRingHom
      to_finiteDimensional := Module.Finite.equiv eL.symm.toLinearEquiv }
  let F₀_sub : Subfield L₀ := (eL.symm.toRingHom.comp (algebraMap F L)).fieldRange
  let F₀ : Type := ↥F₀_sub
  let _ : NumberField F₀ := NumberField.of_tower ℚ L₀ F₀
  let eF_hom : F →+* F₀ :=
    (eL.symm.toRingHom.comp (algebraMap F L)).codRestrict F₀_sub.toSubring fun x ↦ ⟨x, rfl⟩
  have heF_bij : Function.Bijective eF_hom := by
    refine ⟨fun x y h ↦ ?_, fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    exact (algebraMap F L).injective (eL.symm.injective (congrArg Subtype.val h))
  let eF : F ≃ₐ[ℚ] F₀ :=
    AlgEquiv.ofCommutes (RingEquiv.ofBijective eF_hom heF_bij) fun q ↦ by
      apply Subtype.ext
      change eL.symm (algebraMap F L (algebraMap ℚ F q)) = algebraMap ℚ L₀ q
      rw [← IsScalarTower.algebraMap_apply ℚ F L, AlgEquiv.commutes]
  refine transfer_quadratic_descent hζ_ana hζ_eq hL_diff hL_eq F₀ L₀ eF eL ?_ hβ0 hβ1 hzL hsimple
  intro x
  change eL (eL.symm (algebraMap F L x)) = algebraMap F L x
  exact eL.apply_symm_apply _

end UniverseDescent

end TauCeti.LFunctions
