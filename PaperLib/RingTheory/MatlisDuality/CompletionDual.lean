module

public import PaperLib.RingTheory.MatlisDuality.TorsionCompletion
public import Mathlib.Data.Nat.Prime.Int

import PaperLib.RingTheory.AdicCompletion.Module
import Mathlib.Data.Finsupp.Encodable
import TauCeti.Algebra.Module.Injective.DivisionRing
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.RingTheory.MatlisDuality.Finite

/-!
# Matlis Duals of Artinian Modules and Finite-Module Completion Biduality

Let `R` be a commutative Noetherian local ring with maximal ideal `𝔪`, residue field `κ`,
`𝔪`-adic completion `R̂`, and residue-field injective hull `ι : κ →ₗ[R] E`. Building on
`PaperLib.RingTheory.MatlisDuality.TorsionCompletion` and
`TauCeti.RingTheory.MatlisDuality.Finite`, this module establishes:

1. **Four-way characterization of Artinian modules and complete symmetric criteria**:
   `TauCeti.IsInjectiveEnvelope.isArtinian_tfae` proves the equivalence between `IsArtinian R M`,
   finite cogeneration into `Fin n → E`, `Module.Finite R̂ (M →ₗ[R] E)`, and
   `IsNoetherian R̂ (M →ₗ[R] E)`, yielding symmetric equivalences
   (`finite_linearMap_iff_isArtinian`, `isNoetherian_linearMap_iff_isArtinian`,
   `isArtinian_linearMap_iff_isNoetherian`).
2. **Completion biduality for finitely generated modules**:
   For any finitely generated `R`-module `N` (without assuming `R` complete),
   `TauCeti.IsInjectiveEnvelope.adicCompletionEquivDoubleDual` constructs the canonical `R̂`-linear
   isomorphism `AdicCompletion (maximalIdeal R) N ≃ₗ[R̂] ((N →ₗ[R] E) →ₗ[R] E)` compatible with
   `AdicCompletion.of` and `LinearMap.applyₗ` (`comp_of_adicCompletionEquivDoubleDual`), proving
   that `LinearMap.applyₗ` is bijective (or surjective) if and only if `N` is `𝔪`-adically complete
   (`bijective_applyₗ_iff_isAdicComplete`, `surjective_applyₗ_iff_isAdicComplete`).
3. **Concrete nontrivial incomplete and complete witnesses**:
   Over `ℚ[X]_(X)` (`Localization.AtPrime (Ideal.span {(Polynomial.X : Polynomial ℚ)})`) and
   `ℤ_(2)` (`Localization.AtPrime (Ideal.span {(2 : ℤ)})`),
   `not_isAdicComplete_localizationAtPrime_X_rat`, `not_isAdicComplete_localizationAtPrime_two`,
   `injective_and_not_surjective_applyₗ_localizationAtPrime_X_rat`, and
   `injective_and_not_surjective_applyₗ_localizationAtPrime_two` exhibit 1-dimensional Noetherian
   local domains whose double-dual evaluation is injective but not surjective, contrasted with
   complete-case witnesses on `ℚ` (`bijective_applyₗ_rat_residueField`) and on the `2`-adic
   completion (`exists_isInjectiveEnvelope_adicCompletion_bijective_applyₗ`).

## Main declarations

- `TauCeti.IsInjectiveEnvelope.adicCompletionLinearEquivEnd`,
  `TauCeti.IsInjectiveEnvelope.isArtinian_tfae`,
  `TauCeti.IsInjectiveEnvelope.isNoetherian_adicCompletion_linearMap_iff_isArtinian`,
  `TauCeti.IsInjectiveEnvelope.exists_injective_pi_iff_isArtinian`
- `TauCeti.IsInjectiveEnvelope.finite_linearMap_iff_isArtinian`,
  `TauCeti.IsInjectiveEnvelope.isNoetherian_linearMap_iff_isArtinian`,
  `TauCeti.IsInjectiveEnvelope.isArtinian_linearMap_iff_isNoetherian`
- `TauCeti.IsInjectiveEnvelope.adicCompletionEquivDoubleDual`,
  `TauCeti.IsInjectiveEnvelope.comp_of_adicCompletionEquivDoubleDual`,
  `TauCeti.IsInjectiveEnvelope.bijective_applyₗ_iff_bijective_of`,
  `TauCeti.IsInjectiveEnvelope.bijective_applyₗ_iff_isAdicComplete`,
  `TauCeti.IsInjectiveEnvelope.surjective_applyₗ_iff_isAdicComplete`
- `IsLocalRing.not_isAdicComplete_localizationAtPrime_X_rat`,
  `IsLocalRing.not_isAdicComplete_localizationAtPrime_two`,
  `TauCeti.IsInjectiveEnvelope.injective_and_not_surjective_applyₗ_localizationAtPrime_X_rat`,
  `TauCeti.IsInjectiveEnvelope.injective_and_not_surjective_applyₗ_localizationAtPrime_two`,
  `TauCeti.exists_isInjectiveEnvelope_not_surjective_applyₗ_polynomial_rat`,
  `TauCeti.exists_isInjectiveEnvelope_not_surjective_applyₗ`,
  `TauCeti.bijective_applyₗ_rat_residueField`,
  `TauCeti.exists_isInjectiveEnvelope_adicCompletion_bijective_applyₗ`
-/

public section

noncomputable section

open IsLocalRing

universe u v w

namespace TauCeti.IsInjectiveEnvelope

/-! ### 1. Matlis duals of Artinian modules and complete symmetric criteria -/

section ArtinianDual

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {E : Type v} [AddCommGroup E] [Module R E] [Small.{v} R]
  {ι : ResidueField R →ₗ[R] E}

/-- The algebra isomorphism `hι.adicCompletionEquivEnd` promoted to an
`AdicCompletion (maximalIdeal R) R`-linear equivalence between the completion and `E →ₗ[R] E`. -/
def adicCompletionLinearEquivEnd (hι : IsInjectiveEnvelope ι) :
    let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
    _root_.AdicCompletion (maximalIdeal R) R ≃ₗ[_root_.AdicCompletion (maximalIdeal R) R]
      (E →ₗ[R] E) :=
  let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
  { toFun := fun a ↦ hι.adicCompletionEquivEnd a
    invFun := fun φ ↦ hι.adicCompletionEquivEnd.symm φ
    map_add' := map_add hι.adicCompletionEquivEnd
    map_smul' := fun a b ↦ LinearMap.ext fun x ↦ by
      simp only [smul_eq_mul, RingHom.id_apply, LinearMap.smul_apply]
      rw [hι.adicCompletionEquivEnd_apply hι.mem_primaryComponent (a * b) x,
        hι.adicCompletionEquivEnd_apply hι.mem_primaryComponent b x, mul_smul]
    left_inv := hι.adicCompletionEquivEnd.left_inv
    right_inv := hι.adicCompletionEquivEnd.right_inv }

/-- Explicit characterization of `adicCompletionLinearEquivEnd` via `adicCompletionEquivEnd`. -/
theorem adicCompletionLinearEquivEnd_def (hι : IsInjectiveEnvelope ι)
    (a : _root_.AdicCompletion (maximalIdeal R) R) :
    hι.adicCompletionLinearEquivEnd a = hι.adicCompletionEquivEnd a := by rfl

/-- Applying `adicCompletionLinearEquivEnd` to `a` and `x : E` evaluates the torsion completion
scalar action `a • x`. -/
@[simp]
theorem adicCompletionLinearEquivEnd_apply (hι : IsInjectiveEnvelope ι)
    (a : _root_.AdicCompletion (maximalIdeal R) R) (x : E) :
    let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
    hι.adicCompletionLinearEquivEnd a x = a • x :=
  hι.adicCompletionEquivEnd_apply hι.mem_primaryComponent a x

/-- Inverse application of `adicCompletionLinearEquivEnd` agrees with
`adicCompletionEquivEnd.symm`. -/
@[simp, grind =]
theorem adicCompletionLinearEquivEnd_symm_apply (hι : IsInjectiveEnvelope ι) (φ : E →ₗ[R] E) :
    hι.adicCompletionLinearEquivEnd.symm φ = hι.adicCompletionEquivEnd.symm φ := by rfl

/-- **Four-way equivalence for Artinian modules over a Noetherian local ring.** For any `R`-module
`M` and injective hull `E` of `ResidueField R`, `IsArtinian R M`, finite cogeneration into
`Fin n → E`, `Module.Finite` of `M →ₗ[R] E` over the completion, and `IsNoetherian` of `M →ₗ[R] E`
over the completion are equivalent. -/
theorem isArtinian_tfae (hι : IsInjectiveEnvelope ι) (M : Type w) [AddCommGroup M] [Module R M] :
    List.TFAE
      [IsArtinian R M,
        ∃ (n : ℕ) (j : M →ₗ[R] (Fin n → E)), Function.Injective j,
        let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
        Module.Finite (_root_.AdicCompletion (maximalIdeal R) R) (M →ₗ[R] E),
        let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
        IsNoetherian (_root_.AdicCompletion (maximalIdeal R) R) (M →ₗ[R] E)] := by
  let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
  have := hι.moduleInjective
  tfae_have 1 → 2 := fun h ↦ by have := h; exact exists_injective_pi_of_isArtinian hι.injective
  tfae_have 2 → 1
  | ⟨n, j, hj⟩ => by have := hι.isArtinian; exact isArtinian_of_injective j hj
  tfae_have 1 → 3 := fun h ↦ by have := h; exact hι.finite_adicCompletion_linearMap_of_isArtinian
  tfae_have 3 → 4 := fun h ↦ by have := h; infer_instance
  tfae_have 4 → 3 := fun h ↦ by have := h; exact Module.finite_def.mpr (IsNoetherian.noetherian ⊤)
  tfae_have 3 → 1 := fun h ↦ hι.isArtinian_of_finite_adicCompletion_linearMap h
  tfae_finish

/-- Over a Noetherian local ring `R`, `M →ₗ[R] E` is Noetherian over
`AdicCompletion (maximalIdeal R) R` if and only if `M` is Artinian over `R`. -/
theorem isNoetherian_adicCompletion_linearMap_iff_isArtinian (hι : IsInjectiveEnvelope ι)
    {M : Type w} [AddCommGroup M] [Module R M] :
    (let _ := AdicCompletion.torsionModule hι.mem_primaryComponent;
      IsNoetherian (_root_.AdicCompletion (maximalIdeal R) R) (M →ₗ[R] E)) ↔
      IsArtinian R M :=
  (hι.isArtinian_tfae M).out 4 1

/-- Over a Noetherian local ring `R`, an `R`-module `M` embeds into `Fin n → E` for some `n : ℕ`
if and only if `M` is Artinian over `R`. -/
theorem exists_injective_pi_iff_isArtinian (hι : IsInjectiveEnvelope ι) {M : Type w}
    [AddCommGroup M] [Module R M] :
    (∃ (n : ℕ) (j : M →ₗ[R] (Fin n → E)), Function.Injective j) ↔ IsArtinian R M :=
  (hι.isArtinian_tfae M).out 2 1

/-- Over a Noetherian local ring `R`, the Matlis dual `M →ₗ[R] E` of an arbitrary
`R`-module `M` is Artinian over `R` if and only if `M` is Noetherian over `R`. -/
theorem isArtinian_linearMap_iff_isNoetherian (hι : IsInjectiveEnvelope ι) {M : Type w}
    [AddCommGroup M] [Module R M] :
    IsArtinian R (M →ₗ[R] E) ↔ IsNoetherian R M := by
  rw [← hι.finite_iff_isArtinian_linearMap M]
  exact ⟨fun _ ↦ inferInstance, fun h ↦ Module.finite_def.mpr (h.noetherian ⊤)⟩

section Complete

variable [IsAdicComplete (maximalIdeal R) R]

/-- Over a complete Noetherian local ring `R`, the Matlis dual `M →ₗ[R] E` of an arbitrary
`R`-module `M` is finitely generated over `R` if and only if `M` is Artinian over `R`. -/
theorem finite_linearMap_iff_isArtinian (hι : IsInjectiveEnvelope ι) {M : Type w} [AddCommGroup M]
    [Module R M] :
    Module.Finite R (M →ₗ[R] E) ↔ IsArtinian R M := by
  let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
  let Rhat := _root_.AdicCompletion (maximalIdeal R) R
  have : RingHomSurjective (algebraMap R Rhat) :=
    ⟨(_root_.AdicCompletion.of_bijective (maximalIdeal R) R).surjective⟩
  let idSemilin : (M →ₗ[R] E) →ₛₗ[algebraMap R Rhat] (M →ₗ[R] E) :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r f ↦ (algebraMap_smul Rhat r f).symm }
  rw [idSemilin.finite_iff_of_bijective Function.bijective_id]
  exact hι.isArtinian_iff_finite_adicCompletion_linearMap.symm

/-- Over a complete Noetherian local ring `R`, the Matlis dual `M →ₗ[R] E` of an arbitrary
`R`-module `M` is Noetherian over `R` if and only if `M` is Artinian over `R`. -/
theorem isNoetherian_linearMap_iff_isArtinian (hι : IsInjectiveEnvelope ι) {M : Type w}
    [AddCommGroup M] [Module R M] :
    IsNoetherian R (M →ₗ[R] E) ↔ IsArtinian R M := by
  rw [← hι.finite_linearMap_iff_isArtinian]
  exact ⟨fun h ↦ Module.finite_def.mpr (h.noetherian ⊤), fun _ ↦ inferInstance⟩

end Complete

end ArtinianDual

/-! ### 2. Completion-biduality for finitely generated modules -/

section CompletionBiduality

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {E : Type v} [AddCommGroup E] [Module R E] [Small.{v} R]
  {ι : ResidueField R →ₗ[R] E}

/-- **Completion-biduality for finitely generated modules over any Noetherian local ring.**
For a finitely generated `R`-module `N` over a (not necessarily complete) Noetherian local ring `R`
and an injective hull `E` of `ResidueField R`, the `(maximalIdeal R)`-adic completion of `N` is
canonically isomorphic over `AdicCompletion (maximalIdeal R) R` to `(N →ₗ[R] E) →ₗ[R] E`. -/
def adicCompletionEquivDoubleDual (hι : IsInjectiveEnvelope ι) (N : Type w) [AddCommGroup N]
    [Module R N] [Module.Finite R N] :
    let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
    _root_.AdicCompletion (maximalIdeal R) N ≃ₗ[_root_.AdicCompletion (maximalIdeal R) R]
      ((N →ₗ[R] E) →ₗ[R] E) :=
  let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
  let Rhat := _root_.AdicCompletion (maximalIdeal R) R
  let Nhat := _root_.AdicCompletion (maximalIdeal R) N
  have hHom (f : N →ₗ[R] E) : f ∈ (maximalIdeal R).primaryComponent (N →ₗ[R] E) :=
    let ⟨n, hn⟩ := (maximalIdeal R).exists_forall_mem_torsionBySet_pow_of_mem_primaryComponent f
      fun x ↦ hι.mem_primaryComponent (f x)
    ((maximalIdeal R).primaryComponent_mem (N →ₗ[R] E) f).mpr ⟨n,
      (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨s, hs⟩ ↦
        LinearMap.ext fun x ↦ (Submodule.mem_torsionBySet_iff _ _).mp (hn x) ⟨s, hs⟩⟩
  let eEval : Nhat ≃ₗ[Rhat] ((Nhat →ₗ[Rhat] E) →ₗ[Rhat] E) :=
    hι.isInjectiveEnvelope_adicCompletionResidueFieldMap.evalEquivOfFinite Nhat
  let eLift : ((Nhat →ₗ[Rhat] E) →ₗ[Rhat] E) ≃ₗ[Rhat] ((N →ₗ[R] E) →ₗ[Rhat] E) :=
    (AdicCompletion.torsionLiftEquiv (N := N) hι.mem_primaryComponent).symm.arrowCongr
      (LinearEquiv.refl Rhat E)
  let eRes : ((N →ₗ[R] E) →ₗ[Rhat] E) ≃ₗ[Rhat] ((N →ₗ[R] E) →ₗ[R] E) :=
    AdicCompletion.restrictScalarsEquivOfPrimaryComponent
      (maximalIdeal R).fg_of_isNoetherianRing hHom
  eEval.trans (eLift.trans eRes)

/-- Explicit evaluation formula for `adicCompletionEquivDoubleDual` on arbitrary elements of the
completion via `TauCeti.AdicCompletion.torsionLiftEquiv`. -/
theorem adicCompletionEquivDoubleDual_def (hι : IsInjectiveEnvelope ι) (N : Type w)
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (y : _root_.AdicCompletion (maximalIdeal R) N) (f : N →ₗ[R] E) :
    hι.adicCompletionEquivDoubleDual N y f =
      AdicCompletion.torsionLiftEquiv hι.mem_primaryComponent f y := by
  let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
  simp [adicCompletionEquivDoubleDual]

/-- Evaluating `hι.adicCompletionEquivDoubleDual N` on the canonical image
`AdicCompletion.of (maximalIdeal R) N x` of `x : N` recovers point evaluation `f ↦ f x`. -/
@[simp, grind =]
theorem adicCompletionEquivDoubleDual_of_apply (hι : IsInjectiveEnvelope ι) (N : Type w)
    [AddCommGroup N] [Module R N] [Module.Finite R N] (x : N) (f : N →ₗ[R] E) :
    hι.adicCompletionEquivDoubleDual N (_root_.AdicCompletion.of (maximalIdeal R) N x) f = f x := by
  rw [hι.adicCompletionEquivDoubleDual_def,
    AdicCompletion.torsionLiftEquiv_apply_of hι.mem_primaryComponent f x]

/-- Composing `hι.adicCompletionEquivDoubleDual N` with `AdicCompletion.of (maximalIdeal R) N`
recovers the canonical double-dual evaluation map `LinearMap.applyₗ`. -/
theorem comp_of_adicCompletionEquivDoubleDual (hι : IsInjectiveEnvelope ι) (N : Type w)
    [AddCommGroup N] [Module R N] [Module.Finite R N] :
    let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
    (hι.adicCompletionEquivDoubleDual N).toLinearMap.restrictScalars R ∘ₗ
      _root_.AdicCompletion.of (maximalIdeal R) N =
      (LinearMap.applyₗ : N →ₗ[R] (N →ₗ[R] E) →ₗ[R] E) := by
  intro _
  ext x f
  exact hι.adicCompletionEquivDoubleDual_of_apply N x f

/-- For a finitely generated module `N` over a Noetherian local ring `R`, the canonical evaluation
map `N →ₗ[R] (N →ₗ[R] E) →ₗ[R] E` is bijective if and only if
`AdicCompletion.of (maximalIdeal R) N` is bijective. -/
theorem bijective_applyₗ_iff_bijective_of (hι : IsInjectiveEnvelope ι) (N : Type w)
    [AddCommGroup N] [Module R N] [Module.Finite R N] :
    Function.Bijective (LinearMap.applyₗ : N →ₗ[R] (N →ₗ[R] E) →ₗ[R] E) ↔
      Function.Bijective (_root_.AdicCompletion.of (maximalIdeal R) N) := by
  let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
  rw [← hι.comp_of_adicCompletionEquivDoubleDual N, LinearMap.coe_comp,
    LinearMap.coe_restrictScalars, LinearEquiv.coe_toLinearMap]
  exact (hι.adicCompletionEquivDoubleDual N).bijective.of_comp_iff' _

/-- For a finitely generated module `N` over a Noetherian local ring `R`, the canonical evaluation
map `N →ₗ[R] (N →ₗ[R] E) →ₗ[R] E` is bijective if and only if `N` is `(maximalIdeal R)`-adically
complete. -/
theorem bijective_applyₗ_iff_isAdicComplete (hι : IsInjectiveEnvelope ι) (N : Type w)
    [AddCommGroup N] [Module R N] [Module.Finite R N] :
    Function.Bijective (LinearMap.applyₗ : N →ₗ[R] (N →ₗ[R] E) →ₗ[R] E) ↔
      IsAdicComplete (maximalIdeal R) N := by
  rw [hι.bijective_applyₗ_iff_bijective_of N, _root_.AdicCompletion.of_bijective_iff]

/-- For a finitely generated module `N` over a Noetherian local ring `R`, the canonical evaluation
map `N →ₗ[R] (N →ₗ[R] E) →ₗ[R] E` is surjective if and only if `N` is `(maximalIdeal R)`-adically
complete. -/
theorem surjective_applyₗ_iff_isAdicComplete (hι : IsInjectiveEnvelope ι) (N : Type w)
    [AddCommGroup N] [Module R N] [Module.Finite R N] :
    Function.Surjective (LinearMap.applyₗ : N →ₗ[R] (N →ₗ[R] E) →ₗ[R] E) ↔
      IsAdicComplete (maximalIdeal R) N := by
  have := hι.moduleInjective
  rw [← hι.bijective_applyₗ_iff_isAdicComplete N, Function.Bijective,
    and_iff_right (injective_applyₗ_of_injective hι.injective)]

end CompletionBiduality

end TauCeti.IsInjectiveEnvelope

/-! ### 3. Concrete nontrivial complete and incomplete witnesses -/

namespace IsLocalRing

private theorem maximalIdeal_localization_two :
    let _ : (Ideal.span {(2 : ℤ)}).IsPrime :=
      Ideal.isPrime_span_singleton_of_prime Int.prime_two
    maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})) =
      Ideal.span {(2 : Localization.AtPrime (Ideal.span {(2 : ℤ)}))} := by
  intro _
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton, map_ofNat]

private theorem two_mem_and_ne_zero_localization_two :
    let _ : (Ideal.span {(2 : ℤ)}).IsPrime :=
      Ideal.isPrime_span_singleton_of_prime Int.prime_two
    let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
    (2 : R) ∈ maximalIdeal R ∧ (2 : R) ≠ 0 := by
  intro _ R
  refine ⟨?_, fun h0 ↦ ?_⟩
  · rw [maximalIdeal_localization_two]
    exact Ideal.subset_span (Set.mem_singleton (2 : R))
  · have h0' : algebraMap ℤ R 2 = algebraMap ℤ R 0 := by simpa using h0
    exact absurd
      (IsLocalization.injective R (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors h0')
      (by decide)

private theorem not_isAdicComplete_of_countable_of_maximalIdeal_span_singleton
    {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [Countable R] {π : R}
    (hmax : maximalIdeal R = Ideal.span {π}) (hπne : π ≠ 0) :
    ¬ IsAdicComplete (maximalIdeal R) R := by
  classical
  intro hcomp
  have hπmem : π ∈ maximalIdeal R := by
    rw [hmax]
    exact Ideal.subset_span (Set.mem_singleton π)
  let seq (b : ℕ → Bool) (n : ℕ) : R :=
    ∑ i ∈ Finset.range n, (if b i then (1 : R) else 0) * π ^ i
  have hcauchy (b : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
      seq b m ≡ seq b n [SMOD (maximalIdeal R ^ m • ⊤ : Submodule R R)] := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_mem_iff, neg_sub]
    have hsub : seq b n - seq b m =
        ∑ i ∈ Finset.Ico m n, (if b i then (1 : R) else 0) * π ^ i :=
      (Finset.sum_Ico_eq_sub (fun i ↦ (if b i then (1 : R) else 0) * π ^ i) hmn).symm
    rw [hsub]
    refine Ideal.sum_mem _ fun i hi ↦ Ideal.mul_mem_left _ _ ?_
    exact Ideal.pow_le_pow_right (Finset.mem_Ico.mp hi).1 (Ideal.pow_mem_pow hπmem i)
  let φ (b : ℕ → Bool) : AdicCompletion (maximalIdeal R) R :=
    ⟨fun n ↦ Submodule.mkQ (maximalIdeal R ^ n • ⊤ : Submodule R R) (seq b n),
      fun hmn ↦ (hcauchy b hmn).symm⟩
  have hφ_inj : Function.Injective φ := by
    intro b₁ b₂ hEq
    by_contra hne
    have hex : ∃ k : ℕ, b₁ k ≠ b₂ k := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    let k := Nat.find hex
    have hk : b₁ k ≠ b₂ k := Nat.find_spec hex
    have hlt (i : ℕ) (hi : i < k) : b₁ i = b₂ i := by
      by_contra hne_i
      exact Nat.find_min hex hi hne_i
    have hval := congrArg (fun z : AdicCompletion (maximalIdeal R) R ↦ z.val (k + 1)) hEq
    dsimp only [φ] at hval
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, smul_eq_mul,
      Ideal.mul_top] at hval
    have hdiff : seq b₁ (k + 1) - seq b₂ (k + 1) =
        ((if b₁ k then (1 : R) else 0) - (if b₂ k then (1 : R) else 0)) * π ^ k := by
      simp only [seq, Finset.sum_range_succ]
      have hpre : ∑ i ∈ Finset.range k, (if b₁ i then (1 : R) else 0) * π ^ i =
          ∑ i ∈ Finset.range k, (if b₂ i then (1 : R) else 0) * π ^ i :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hlt i (Finset.mem_range.mp hi)]
      rw [hpre]
      ring
    rw [hdiff, hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hval
    obtain ⟨u, hu⟩ := hval
    have hpow0 : π ^ k ≠ 0 := pow_ne_zero k hπne
    have hπu : IsUnit π := by
      cases hb1 : b₁ k <;> cases hb2 : b₂ k
      · exact False.elim (hk (hb1.trans hb2.symm))
      · rw [hb1, hb2] at hu
        simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, neg_one_mul, pow_succ,
          mul_assoc] at hu
        refine isUnit_iff_exists_inv.mpr ⟨-u, mul_left_cancel₀ hpow0 ?_⟩
        calc
          π ^ k * (π * -u) = -(π ^ k * (π * u)) := by ring
          _ = -(-(π ^ k)) := by rw [← hu]
          _ = π ^ k * 1 := by ring
      · rw [hb1, hb2] at hu
        simp only [↓reduceIte, Bool.false_eq_true, sub_zero, one_mul, pow_succ,
          mul_assoc] at hu
        refine isUnit_iff_exists_inv.mpr ⟨u, mul_left_cancel₀ hpow0 ?_⟩
        rw [mul_one]
        exact hu.symm
      · exact False.elim (hk (hb1.trans hb2.symm))
    exact (notMem_maximalIdeal.mpr hπu) hπmem
  have hbij : Function.Bijective (AdicCompletion.of (maximalIdeal R) R) :=
    (AdicCompletion.of_bijective_iff (I := maximalIdeal R) (M := R)).mpr hcomp
  have hcntComp : Countable (AdicCompletion (maximalIdeal R) R) := hbij.2.countable
  have hcntBool : Countable (ℕ → Bool) := hφ_inj.countable
  have hset_inj : Function.Injective (fun (s : Set ℕ) (n : ℕ) ↦ decide (n ∈ s)) :=
    fun _ _ hs ↦ Set.ext fun n ↦ by simpa using congrFun hs n
  have hcntSet : Countable (Set ℕ) := hset_inj.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_injective (Function.surjInv hf) (Function.injective_surjInv hf)

/-- **Incompleteness of `ℤ_(2)`.** The 1-dimensional Noetherian local domain
`Localization.AtPrime (Ideal.span {(2 : ℤ)})` is not adically complete with respect to its maximal
ideal: it is countable, whereas its `2`-adic completion embeds `ℕ → Bool` and is uncountable. -/
theorem not_isAdicComplete_localizationAtPrime_two :
    let _ : (Ideal.span {(2 : ℤ)}).IsPrime :=
      Ideal.isPrime_span_singleton_of_prime Int.prime_two
    ¬ IsAdicComplete
      (maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})))
      (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
  intro _
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let R := Localization.AtPrime P
  have : Countable R := (IsLocalization.mk'_surjective (S := R) P.primeCompl).countable
  exact not_isAdicComplete_of_countable_of_maximalIdeal_span_singleton
    maximalIdeal_localization_two two_mem_and_ne_zero_localization_two.2

/-- **Incompleteness of `ℚ[X]_(X)`.** The 1-dimensional Noetherian local domain
`Localization.AtPrime (Ideal.span {(Polynomial.X : Polynomial ℚ)})` is not adically complete with
respect to its maximal ideal: it is countable, whereas its `(X)`-adic completion embeds `ℕ → Bool`
and is uncountable. -/
theorem not_isAdicComplete_localizationAtPrime_X_rat :
    let _ : (Ideal.span {(Polynomial.X : Polynomial ℚ)}).IsPrime :=
      Ideal.isPrime_span_singleton_of_prime Polynomial.prime_X
    ¬ IsAdicComplete
      (maximalIdeal (Localization.AtPrime (Ideal.span {(Polynomial.X : Polynomial ℚ)})))
      (Localization.AtPrime (Ideal.span {(Polynomial.X : Polynomial ℚ)})) := by
  intro _
  let P : Ideal (Polynomial ℚ) := Ideal.span {(Polynomial.X : Polynomial ℚ)}
  let R := Localization.AtPrime P
  have hrat_inj : Function.Injective (fun q : ℚ ↦ (q.num, q.den)) :=
    fun _ _ h ↦ Rat.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have : Countable ℚ := hrat_inj.countable
  have hpoly_inj : Function.Injective
      (fun p : Polynomial ℚ ↦
        Finsupp.onFinset p.support p.coeff (fun _ ↦ Polynomial.mem_support_iff.mpr)) := by
    intro _ _ h; ext n; exact DFunLike.congr_fun h n
  have : Countable (Polynomial ℚ) := hpoly_inj.countable
  have : Countable R := (IsLocalization.mk'_surjective (S := R) P.primeCompl).countable
  have hmax : maximalIdeal R = Ideal.span {algebraMap (Polynomial ℚ) R Polynomial.X} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]
  have hXne : algebraMap (Polynomial ℚ) R Polynomial.X ≠ 0 := fun h0 ↦
    Polynomial.X_ne_zero (IsLocalization.injective R P.primeCompl_le_nonZeroDivisors
      (h0.trans (map_zero (algebraMap (Polynomial ℚ) R)).symm))
  exact not_isAdicComplete_of_countable_of_maximalIdeal_span_singleton hmax hXne

end IsLocalRing

namespace TauCeti

section Witnesses

/-- Over the incomplete 1-dimensional Noetherian local domain
`R = Localization.AtPrime (Ideal.span {(2 : ℤ)})`, for every injective hull
`ι : ResidueField R →ₗ[R] E` of its residue field, double-dual evaluation on `R` is injective but
not surjective. -/
theorem IsInjectiveEnvelope.injective_and_not_surjective_applyₗ_localizationAtPrime_two :
    let _ : (Ideal.span {(2 : ℤ)}).IsPrime :=
      Ideal.isPrime_span_singleton_of_prime Int.prime_two
    ∀ {E : Type v} [AddCommGroup E] [Module (Localization.AtPrime (Ideal.span {(2 : ℤ)})) E]
      [Small.{v} (Localization.AtPrime (Ideal.span {(2 : ℤ)}))]
      {ι : ResidueField (Localization.AtPrime (Ideal.span {(2 : ℤ)})) →ₗ[
        Localization.AtPrime (Ideal.span {(2 : ℤ)})] E},
      IsInjectiveEnvelope ι →
      Function.Injective
        (LinearMap.applyₗ : Localization.AtPrime (Ideal.span {(2 : ℤ)}) →ₗ[
          Localization.AtPrime (Ideal.span {(2 : ℤ)})]
          (Localization.AtPrime (Ideal.span {(2 : ℤ)}) →ₗ[
            Localization.AtPrime (Ideal.span {(2 : ℤ)})] E) →ₗ[
            Localization.AtPrime (Ideal.span {(2 : ℤ)})] E) ∧
      ¬ Function.Surjective
        (LinearMap.applyₗ : Localization.AtPrime (Ideal.span {(2 : ℤ)}) →ₗ[
          Localization.AtPrime (Ideal.span {(2 : ℤ)})]
          (Localization.AtPrime (Ideal.span {(2 : ℤ)}) →ₗ[
            Localization.AtPrime (Ideal.span {(2 : ℤ)})] E) →ₗ[
            Localization.AtPrime (Ideal.span {(2 : ℤ)})] E) := by
  intro _ E _ _ _ ι hι
  have := hι.moduleInjective
  refine ⟨injective_applyₗ_of_injective hι.injective, ?_⟩
  rw [hι.surjective_applyₗ_iff_isAdicComplete]
  exact IsLocalRing.not_isAdicComplete_localizationAtPrime_two

/-- Concrete existential sharpness witness on `R = Localization.AtPrime (Ideal.span {(2 : ℤ)})`
exhibiting a nontrivial Noetherian local ring and an injective hull `E` of its residue field for
which double-dual evaluation on `R` is injective but not surjective. -/
theorem exists_isInjectiveEnvelope_not_surjective_applyₗ :
    let _ : (Ideal.span {(2 : ℤ)}).IsPrime :=
      Ideal.isPrime_span_singleton_of_prime Int.prime_two
    let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
    Nontrivial R ∧
      ∃ (E : Type) (_ : AddCommGroup E) (_ : Module R E) (ι : ResidueField R →ₗ[R] E),
        IsInjectiveEnvelope ι ∧
        Function.Injective (LinearMap.applyₗ : R →ₗ[R] (R →ₗ[R] E) →ₗ[R] E) ∧
        ¬ Function.Surjective (LinearMap.applyₗ : R →ₗ[R] (R →ₗ[R] E) →ₗ[R] E) := by
  intro _ R
  refine ⟨inferInstance, ?_⟩
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveEnvelope R (ResidueField R)
  exact ⟨E, _, _, ι, hι,
    IsInjectiveEnvelope.injective_and_not_surjective_applyₗ_localizationAtPrime_two hι⟩

/-- Over the incomplete 1-dimensional Noetherian local domain
`R = Localization.AtPrime (Ideal.span {(Polynomial.X : Polynomial ℚ)})`, for every injective hull
`ι : ResidueField R →ₗ[R] E` of its residue field, double-dual evaluation on `R` is injective but
not surjective. -/
theorem IsInjectiveEnvelope.injective_and_not_surjective_applyₗ_localizationAtPrime_X_rat :
    let _ : (Ideal.span {(Polynomial.X : Polynomial ℚ)}).IsPrime :=
      Ideal.isPrime_span_singleton_of_prime Polynomial.prime_X
    let R := Localization.AtPrime (Ideal.span {(Polynomial.X : Polynomial ℚ)})
    ∀ {E : Type v} [AddCommGroup E] [Module R E] [Small.{v} R]
      {ι : ResidueField R →ₗ[R] E},
      IsInjectiveEnvelope ι →
      Function.Injective (LinearMap.applyₗ : R →ₗ[R] (R →ₗ[R] E) →ₗ[R] E) ∧
      ¬ Function.Surjective (LinearMap.applyₗ : R →ₗ[R] (R →ₗ[R] E) →ₗ[R] E) := by
  intro _ R E _ _ _ ι hι
  have := hι.moduleInjective
  refine ⟨injective_applyₗ_of_injective hι.injective, ?_⟩
  rw [hι.surjective_applyₗ_iff_isAdicComplete]
  exact IsLocalRing.not_isAdicComplete_localizationAtPrime_X_rat

/-- Concrete existential sharpness witness on
`R = Localization.AtPrime (Ideal.span {(Polynomial.X : Polynomial ℚ)})` exhibiting a nontrivial
Noetherian local ring and an injective hull `E` of its residue field for which double-dual
evaluation on `R` is injective but not surjective. -/
theorem exists_isInjectiveEnvelope_not_surjective_applyₗ_polynomial_rat :
    let _ : (Ideal.span {(Polynomial.X : Polynomial ℚ)}).IsPrime :=
      Ideal.isPrime_span_singleton_of_prime Polynomial.prime_X
    let R := Localization.AtPrime (Ideal.span {(Polynomial.X : Polynomial ℚ)})
    Nontrivial R ∧
      ∃ (E : Type) (_ : AddCommGroup E) (_ : Module R E) (ι : ResidueField R →ₗ[R] E),
        IsInjectiveEnvelope ι ∧
        Function.Injective (LinearMap.applyₗ : R →ₗ[R] (R →ₗ[R] E) →ₗ[R] E) ∧
        ¬ Function.Surjective (LinearMap.applyₗ : R →ₗ[R] (R →ₗ[R] E) →ₗ[R] E) := by
  intro _ R
  refine ⟨inferInstance, ?_⟩
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveEnvelope R (ResidueField R)
  exact ⟨E, _, _, ι, hι,
    IsInjectiveEnvelope.injective_and_not_surjective_applyₗ_localizationAtPrime_X_rat hι⟩

/-- Concrete nontrivial complete-case witness over `ℚ`: `ResidueField ℚ` is its own injective hull
along `LinearMap.id`, and double-dual evaluation on `ℚ` is bijective. -/
theorem bijective_applyₗ_rat_residueField :
    Nontrivial ℚ ∧
      IsInjectiveEnvelope (LinearMap.id : ResidueField ℚ →ₗ[ℚ] ResidueField ℚ) ∧
      Function.Bijective
        (LinearMap.applyₗ : ℚ →ₗ[ℚ] (ℚ →ₗ[ℚ] ResidueField ℚ) →ₗ[ℚ] ResidueField ℚ) := by
  have hEnv : IsInjectiveEnvelope (LinearMap.id : ResidueField ℚ →ₗ[ℚ] ResidueField ℚ) :=
    isInjectiveEnvelope_id
  have hComp : IsAdicComplete (maximalIdeal ℚ) ℚ := by
    rw [maximalIdeal_eq_bot]
    infer_instance
  exact ⟨inferInstance, hEnv, (hEnv.bijective_applyₗ_iff_isAdicComplete ℚ).mpr hComp⟩

/-- Concrete nontrivial non-field complete-case witness on the `2`-adic completion
`Rhat = AdicCompletion (maximalIdeal R) R` of `R = Localization.AtPrime (Ideal.span {(2 : ℤ)})`:
`Rhat` is a complete Noetherian local ring with `maximalIdeal Rhat ≠ ⊥`, and double-dual evaluation
on `Rhat` into its residue-field injective hull is bijective. -/
theorem exists_isInjectiveEnvelope_adicCompletion_bijective_applyₗ :
    let _ : (Ideal.span {(2 : ℤ)}).IsPrime :=
      Ideal.isPrime_span_singleton_of_prime Int.prime_two
    let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
    let Rhat := _root_.AdicCompletion (maximalIdeal R) R
    Nontrivial Rhat ∧ maximalIdeal Rhat ≠ ⊥ ∧
      ∃ (E : Type) (_ : AddCommGroup E) (_ : Module Rhat E) (ι : ResidueField Rhat →ₗ[Rhat] E),
        IsInjectiveEnvelope ι ∧
        Function.Bijective (LinearMap.applyₗ : Rhat →ₗ[Rhat] (Rhat →ₗ[Rhat] E) →ₗ[Rhat] E) := by
  intro _ R Rhat
  have hmax_ne_bot : maximalIdeal Rhat ≠ ⊥ := by
    intro hbot
    obtain ⟨h2R, h2ne⟩ : (2 : R) ∈ maximalIdeal R ∧ (2 : R) ≠ 0 :=
      IsLocalRing.two_mem_and_ne_zero_localization_two
    have h2Rhat : algebraMap R Rhat (2 : R) ∈ maximalIdeal Rhat := by
      rw [_root_.AdicCompletion.maximalIdeal_eq_map]
      exact Ideal.mem_map_of_mem (algebraMap R Rhat) h2R
    rw [hbot, Submodule.mem_bot] at h2Rhat
    have h2eval := congrArg (_root_.AdicCompletion.evalₐ (maximalIdeal R) 2) h2Rhat
    rw [map_zero, _root_.AdicCompletion.algebraMap_apply, _root_.AdicCompletion.evalₐ_of,
      Ideal.Quotient.eq_zero_iff_mem, IsLocalRing.maximalIdeal_localization_two,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2eval
    obtain ⟨u, hu⟩ := h2eval
    simp only [Algebra.algebraMap_self, RingHom.id_apply, pow_two, mul_assoc] at hu
    have h2u : IsUnit (2 : R) := by
      refine isUnit_iff_exists_inv.mpr ⟨u, mul_left_cancel₀ h2ne ?_⟩
      rw [mul_one]
      exact hu.symm
    exact (notMem_maximalIdeal.mpr h2u) h2R
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveEnvelope Rhat (ResidueField Rhat)
  exact ⟨inferInstance, hmax_ne_bot, E, _, _, ι, hι, hι.bijective_applyₗ_of_finite Rhat⟩

end Witnesses

end TauCeti
