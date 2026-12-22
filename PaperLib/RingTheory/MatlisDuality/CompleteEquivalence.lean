module

public import PaperLib.RingTheory.MatlisDuality.CompletionDual
public import PaperLib.RingTheory.MatlisDuality.LatticeDuality
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.RingTheory.MatlisDuality.Finite
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries

import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.RingTheory.KrullDimension.PowerSeries

/-!
# Complete Local Matlis Biduality, Lattice Anti-Isomorphism, and Categorical Equivalence

Let `R` be a commutative Noetherian local ring with maximal ideal `𝔪`, residue field `κ`, `𝔪`-adic
completion `R̂`, and residue-field injective hull `ι : κ →ₗ[R] E`. Building on
`CompletionDual` and `LatticeDuality`, this module establishes:

1. **Artinian biduality over `R̂` and complete local biduality**: `adicCompletionEvalLinearMap` is
   bijective (`bijective_adicCompletionEvalLinearMap`), giving `adicCompletionEvalEquivOfArtinian`
   and `adicCompletionEvalLinearEquivOfArtinian`; when `R` is complete, `LinearMap.applyₗ` is
   bijective for finite or Artinian `M` (`evalEquivOfArtinian`, `evalEquivOfFiniteOrArtinian`).
2. **Complete local orthogonal lattice anti-isomorphism**: over complete `R` for finite or Artinian
   `M`, `Submodule.matlisOrthogonal` and `Submodule.matlisPreorthogonal` form
   `matlisSubmoduleOrderIso`, `matlisSubmoduleOrderIsoOfFinite`, and
   `matlisSubmoduleOrderIsoOfArtinian`, exchanging `⊓` with `⊔` (`matlisOrthogonal_inf`) and
   preserving `TauCeti.IsIndecomposableModule` (`isIndecomposableModule_linearMap_iff`).
3. **Categorical Matlis anti-equivalence**: on `ModuleCat.isArtinian` and `ArtinianModuleCat R`,
   `fgToArtinianMatlisDual` and `artinianToFGMatlisDual` form `fgArtinianMatlisEquivalence`
   (`fgArtinianMatlisAdjunction`), preserving indecomposability and length and exchanging `R` and
   `E` (`completeAlgEquivEnd`, `completeEndLinearEquivSelf`, `fgToArtinianMatlisDualSelfIso`,
   `artinianToFGMatlisDualHullIso`).
4. **Separation on 1-dimensional complete local domains**: when `maximalIdeal R ≠ ⊥` (or
   `ringKrullDim R = 1`), `R` is finite and not Artinian whereas `E` is Artinian and not finite,
   realized concretely on `PowerSeries ℚ`.

## Main declarations
- `TauCeti.IsInjectiveEnvelope.adicCompletionEvalLinearMap`,
  `TauCeti.IsInjectiveEnvelope.adicCompletionEvalEquivOfArtinian`,
  `TauCeti.IsInjectiveEnvelope.adicCompletionEvalLinearEquivOfArtinian`,
  `TauCeti.IsInjectiveEnvelope.evalEquivOfArtinian`,
  `TauCeti.IsInjectiveEnvelope.evalEquivOfFiniteOrArtinian`: Artinian and complete biduality.
- `TauCeti.IsInjectiveEnvelope.matlisSubmoduleOrderIso`,
  `TauCeti.IsInjectiveEnvelope.matlisSubmoduleOrderIsoOfFinite`,
  `TauCeti.IsInjectiveEnvelope.matlisSubmoduleOrderIsoOfArtinian`,
  `TauCeti.IsInjectiveEnvelope.isIndecomposableModule_linearMap_iff`: lattice anti-isomorphism.
- `ModuleCat.isArtinian`, `ArtinianModuleCat`,
  `TauCeti.IsInjectiveEnvelope.fgArtinianMatlisEquivalence`,
  `TauCeti.IsInjectiveEnvelope.fgArtinianMatlisAdjunction`,
  `TauCeti.IsInjectiveEnvelope.completeAlgEquivEnd`: categorical Matlis anti-equivalence.
- `IsLocalRing.finite_and_not_isArtinian_self_of_maximalIdeal_ne_bot`,
  `TauCeti.IsInjectiveEnvelope.isArtinian_and_not_finite_of_maximalIdeal_ne_bot`,
  `TauCeti.exists_isInjectiveEnvelope_powerSeries_rat_isArtinian_and_not_finite`: witnesses.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite IsLocalRing

/-! ### 1. Artinian biduality over `R̂` and complete local biduality -/

namespace TauCeti.IsInjectiveEnvelope
section ArtinianBiduality
universe u v w

private theorem isFiniteLength_torsionBySet_maximalIdeal_pow {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (M : Type w) [AddCommGroup M] [Module R M]
    [IsArtinian R M] (n : ℕ) :
    IsFiniteLength R (Submodule.torsionBySet R M ↑(maximalIdeal R ^ n)) := by
  have : Module.Finite R (ResidueField R) :=
    Module.Finite.of_surjective (Algebra.linearMap R (ResidueField R)) residue_surjective
  suffices hNoeth : ∀ k : ℕ, IsNoetherian R (Submodule.torsionBySet R M ↑(maximalIdeal R ^ k)) from
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨hNoeth n, inferInstance⟩
  intro k
  induction k with
  | zero =>
    have hbot : Submodule.torsionBySet R M ↑(maximalIdeal R ^ 0) = ⊥ := by
      ext x
      simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_torsionBySet_iff, Submodule.mem_bot]
      exact ⟨fun h ↦ by simpa using h ⟨1, Submodule.mem_top⟩, fun hx ↦ by simp [hx]⟩
    rw [hbot]; infer_instance
  | succ k ih =>
    let Sk := Submodule.torsionBySet R M ↑(maximalIdeal R ^ k)
    let Sk1 := Submodule.torsionBySet R M ↑(maximalIdeal R ^ (k + 1))
    let P : Submodule R Sk1 := Sk.comap Sk1.subtype
    let jP : P →ₗ[R] Sk :=
      { toFun := fun z ↦ ⟨z.val.val, z.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hP_inj : Function.Injective jP :=
      fun _ _ hab ↦ Subtype.ext (Subtype.ext (congrArg (fun u : Sk ↦ u.val) hab))
    have hNoethP : IsNoetherian R P := isNoetherian_of_injective jP hP_inj
    let Q := Sk1 ⧸ P
    have hQ_tor : Submodule.torsionBySet R Q (maximalIdeal R) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro q
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective P q
      rw [Submodule.mem_torsionBySet_iff]
      rintro ⟨a, ha⟩
      change Submodule.Quotient.mk (p := P) (a • y) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change (a • y : Sk1).val ∈ Sk
      rw [Submodule.mem_torsionBySet_iff]
      rintro ⟨b, hb⟩
      change b • (a • y.val) = 0
      rw [← mul_smul]
      exact (Submodule.mem_torsionBySet_iff _ _).mp y.property
        ⟨b * a, pow_succ (maximalIdeal R) k ▸ Ideal.mul_mem_mul hb ha⟩
    obtain ⟨_, ⟨eQ⟩⟩ :=
      IsArtinian.exists_linearEquiv_pi_residueField_torsionBySet_maximalIdeal (R := R) (M := Q)
    have hNoethTop : IsNoetherian R (⊤ : Submodule R Q) := by
      rw [← hQ_tor]; exact isNoetherian_of_linearEquiv eQ.symm
    exact (isNoetherian_iff_submodule_quotient P).mpr ⟨hNoethP, isNoetherian_top_iff.mp hNoethTop⟩

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {E : Type v} [AddCommGroup E] [Module R E] {ι : ResidueField R →ₗ[R] E}

/-- Completion-linear evaluation `M →ₗ[R̂] ((M →ₗ[R] E) →ₗ[R̂] E)` sending `x` to `φ ↦ φ x`. -/
def adicCompletionEvalLinearMap (hι : IsInjectiveEnvelope ι) (M : Type w)
    [AddCommGroup M] [Module R M] [IsArtinian R M] :
    let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
    let _ := AdicCompletion.torsionModule
      (IsArtinian.mem_primaryComponent_maximalIdeal (R := R) (M := M))
    M →ₗ[_root_.AdicCompletion (maximalIdeal R) R]
      ((M →ₗ[R] E) →ₗ[_root_.AdicCompletion (maximalIdeal R) R] E) :=
  let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
  let _ := AdicCompletion.torsionModule
    (IsArtinian.mem_primaryComponent_maximalIdeal (R := R) (M := M))
  { toFun := fun x ↦ { toFun := fun φ ↦ φ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    map_add' := fun x y ↦ LinearMap.ext fun φ ↦ map_add φ x y
    map_smul' := fun a x ↦ LinearMap.ext fun φ ↦ φ.map_adicCompletion_smul
      (IsArtinian.mem_primaryComponent_maximalIdeal (R := R) (M := M)) hι.mem_primaryComponent a x }

/-- Applying `adicCompletionEvalLinearMap` to `x : M` and `φ : M →ₗ[R] E` evaluates `φ x`. -/
@[simp, grind =] theorem adicCompletionEvalLinearMap_apply_apply (hι : IsInjectiveEnvelope ι)
    (M : Type w) [AddCommGroup M] [Module R M] [IsArtinian R M] (x : M) (φ : M →ₗ[R] E) :
    hι.adicCompletionEvalLinearMap M x φ = φ x := rfl

variable [Small.{v} R]

section Complete
variable [IsAdicComplete (maximalIdeal R) R]

/-- **Matlis biduality for Artinian modules**: over a complete Noetherian local ring `R`,
`LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E` is bijective for every Artinian `R`-module `M`. -/
theorem bijective_applyₗ_of_isArtinian (hι : IsInjectiveEnvelope ι) (M : Type w)
    [AddCommGroup M] [Module R M] [IsArtinian R M] :
    Function.Bijective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E) := by
  have := hι.moduleInjective
  refine ⟨injective_applyₗ_of_injective hι.injective, fun Ψ ↦ ?_⟩
  have : Module.Finite R (M →ₗ[R] E) := hι.finite_linearMap_iff_isArtinian.mpr inferInstance
  obtain ⟨n, hn⟩ := (maximalIdeal R).exists_forall_mem_torsionBySet_pow_of_mem_primaryComponent Ψ
    fun φ ↦ hι.mem_primaryComponent (Ψ φ)
  let J : Ideal R := maximalIdeal R ^ n
  let K : Submodule R (M →ₗ[R] E) := J • ⊤
  have hle : K ≤ LinearMap.ker Ψ := Submodule.smul_le.mpr fun r hr φ _ ↦ by
    rw [LinearMap.mem_ker, map_smul]
    exact (Submodule.mem_torsionBySet_iff _ _).mp (hn φ) ⟨r, hr⟩
  let Ψbar : ((M →ₗ[R] E) ⧸ K) →ₗ[R] E := K.liftQ Ψ hle
  let e := Submodule.quotientSmulTopEquivTorsionBySetDual (M := M) (E := E) J.fg_of_isNoetherianRing
  let Ψ₀ : (Submodule.torsionBySet R M J →ₗ[R] E) →ₗ[R] E := Ψbar ∘ₗ e.symm.toLinearMap
  obtain ⟨x₀, hx₀⟩ :=
    (hι.bijective_applyₗ (isFiniteLength_torsionBySet_maximalIdeal_pow M n)).2 Ψ₀
  refine ⟨x₀.val, LinearMap.ext fun φ ↦ ?_⟩
  have hφ : Ψ₀ (φ.comp (Submodule.torsionBySet R M J).subtype) = Ψ φ := by simp [Ψ₀, Ψbar, e]
  simpa [hφ] using LinearMap.congr_fun hx₀ (φ.comp (Submodule.torsionBySet R M J).subtype)

/-- Evaluation isomorphism `M ≃ₗ[R] ((M →ₗ[R] E) →ₗ[R] E)` for Artinian `M` over complete `R`. -/
def evalEquivOfArtinian (hι : IsInjectiveEnvelope ι) (M : Type w) [AddCommGroup M] [Module R M]
    [IsArtinian R M] : M ≃ₗ[R] ((M →ₗ[R] E) →ₗ[R] E) :=
  LinearEquiv.ofBijective LinearMap.applyₗ (hι.bijective_applyₗ_of_isArtinian M)

/-- Explicit characterization of `evalEquivOfArtinian` via `LinearMap.applyₗ`. -/
theorem evalEquivOfArtinian_def (hι : IsInjectiveEnvelope ι) (M : Type w) [AddCommGroup M]
    [Module R M] [IsArtinian R M] (m : M) :
    hι.evalEquivOfArtinian M m = LinearMap.applyₗ m := rfl

/-- Applying `evalEquivOfArtinian` to `m : M` and `f : M →ₗ[R] E` evaluates `f m`. -/
@[simp, grind =] theorem evalEquivOfArtinian_apply_apply (hι : IsInjectiveEnvelope ι) (M : Type w)
    [AddCommGroup M] [Module R M] [IsArtinian R M] (m : M) (f : M →ₗ[R] E) :
    hι.evalEquivOfArtinian M m f = f m := rfl

/-- Evaluating `f : M →ₗ[R] E` at `(evalEquivOfArtinian M).symm Ψ` recovers `Ψ f`. -/
@[simp] theorem evalEquivOfArtinian_symm_apply_apply (hι : IsInjectiveEnvelope ι) (M : Type w)
    [AddCommGroup M] [Module R M] [IsArtinian R M] (Ψ : (M →ₗ[R] E) →ₗ[R] E) (f : M →ₗ[R] E) :
    f ((hι.evalEquivOfArtinian M).symm Ψ) = Ψ f := by
  simpa only [evalEquivOfArtinian_apply_apply] using
    congrArg (fun Φ : (M →ₗ[R] E) →ₗ[R] E ↦ Φ f) ((hι.evalEquivOfArtinian M).apply_symm_apply Ψ)

/-- Over complete `R`, `LinearMap.applyₗ` is bijective when `M` is finite or Artinian. -/
theorem bijective_applyₗ_of_finite_or_isArtinian (hι : IsInjectiveEnvelope ι) {M : Type w}
    [AddCommGroup M] [Module R M] (hM : Module.Finite R M ∨ IsArtinian R M) :
    Function.Bijective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E) :=
  hM.elim (fun _ ↦ hι.bijective_applyₗ_of_finite M) (fun _ ↦ hι.bijective_applyₗ_of_isArtinian M)

/-- Evaluation isomorphism `M ≃ₗ[R] ((M →ₗ[R] E) →ₗ[R] E)` when `M` is finite or Artinian. -/
def evalEquivOfFiniteOrArtinian (hι : IsInjectiveEnvelope ι) {M : Type w} [AddCommGroup M]
    [Module R M] (hM : Module.Finite R M ∨ IsArtinian R M) : M ≃ₗ[R] ((M →ₗ[R] E) →ₗ[R] E) :=
  LinearEquiv.ofBijective LinearMap.applyₗ (hι.bijective_applyₗ_of_finite_or_isArtinian hM)

/-- Explicit characterization of `evalEquivOfFiniteOrArtinian` via `LinearMap.applyₗ`. -/
theorem evalEquivOfFiniteOrArtinian_def (hι : IsInjectiveEnvelope ι) {M : Type w} [AddCommGroup M]
    [Module R M] (hM : Module.Finite R M ∨ IsArtinian R M) (m : M) :
    hι.evalEquivOfFiniteOrArtinian hM m = LinearMap.applyₗ m := rfl

/-- Applying `evalEquivOfFiniteOrArtinian` to `m : M` and `f : M →ₗ[R] E` evaluates `f m`. -/
@[simp, grind =] theorem evalEquivOfFiniteOrArtinian_apply_apply (hι : IsInjectiveEnvelope ι)
    {M : Type w} [AddCommGroup M] [Module R M] (hM : Module.Finite R M ∨ IsArtinian R M) (m : M)
    (f : M →ₗ[R] E) : hι.evalEquivOfFiniteOrArtinian hM m f = f m := rfl

/-- Evaluating `f : M →ₗ[R] E` at `(evalEquivOfFiniteOrArtinian hM).symm Ψ` recovers `Ψ f`. -/
@[simp] theorem evalEquivOfFiniteOrArtinian_symm_apply_apply (hι : IsInjectiveEnvelope ι)
    {M : Type w}
    [AddCommGroup M] [Module R M] (hM : Module.Finite R M ∨ IsArtinian R M)
    (Ψ : (M →ₗ[R] E) →ₗ[R] E) (f : M →ₗ[R] E) :
    f ((hι.evalEquivOfFiniteOrArtinian hM).symm Ψ) = Ψ f := by
  simpa only [evalEquivOfFiniteOrArtinian_apply_apply] using
    congrArg (fun Φ : (M →ₗ[R] E) →ₗ[R] E ↦ Φ f)
      ((hι.evalEquivOfFiniteOrArtinian hM).apply_symm_apply Ψ)

end Complete

/-- **Artinian biduality over the adic completion**: over any Noetherian local ring `R`,
`hι.adicCompletionEvalLinearMap M` is bijective for every Artinian `R`-module `M`. -/
theorem bijective_adicCompletionEvalLinearMap (hι : IsInjectiveEnvelope ι) (M : Type w)
    [AddCommGroup M] [Module R M] [IsArtinian R M] :
    Function.Bijective (hι.adicCompletionEvalLinearMap M) := by
  let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
  let _ := AdicCompletion.torsionModule
    (IsArtinian.mem_primaryComponent_maximalIdeal (R := R) (M := M))
  let Rhat := _root_.AdicCompletion (maximalIdeal R) R
  have : IsArtinian Rhat M := (AdicCompletion.isArtinian_adicCompletion_iff _).mpr inferInstance
  have hbij := hι.isInjectiveEnvelope_adicCompletionResidueFieldMap.bijective_applyₗ_of_isArtinian M
  let eHom : (M →ₗ[Rhat] E) ≃ₗ[Rhat] (M →ₗ[R] E) :=
    AdicCompletion.torsionRestrictScalarsLinearEquiv
      (IsArtinian.mem_primaryComponent_maximalIdeal (R := R) (M := M)) hι.mem_primaryComponent
  let eDual : ((M →ₗ[Rhat] E) →ₗ[Rhat] E) ≃ₗ[Rhat] ((M →ₗ[R] E) →ₗ[Rhat] E) :=
    eHom.arrowCongr (LinearEquiv.refl Rhat E)
  have hfac : (hι.adicCompletionEvalLinearMap M : M → _) =
      (eDual : _ → _) ∘ (LinearMap.applyₗ : M →ₗ[Rhat] (M →ₗ[Rhat] E) →ₗ[Rhat] E) := by
    ext x φ
    exact (AdicCompletion.torsionRestrictScalarsLinearEquiv_symm_apply
      (IsArtinian.mem_primaryComponent_maximalIdeal (R := R) (M := M))
      hι.mem_primaryComponent φ x).symm
  exact hfac ▸ eDual.bijective.comp hbij

/-- `R̂`-linear biduality isomorphism `M ≃ₗ[R̂] ((M →ₗ[R] E) →ₗ[R̂] E)` for Artinian `M`. -/
def adicCompletionEvalEquivOfArtinian (hι : IsInjectiveEnvelope ι) (M : Type w)
    [AddCommGroup M] [Module R M] [IsArtinian R M] :
    let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
    let _ := AdicCompletion.torsionModule
      (IsArtinian.mem_primaryComponent_maximalIdeal (R := R) (M := M))
    M ≃ₗ[_root_.AdicCompletion (maximalIdeal R) R]
      ((M →ₗ[R] E) →ₗ[_root_.AdicCompletion (maximalIdeal R) R] E) :=
  let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
  let _ := AdicCompletion.torsionModule
    (IsArtinian.mem_primaryComponent_maximalIdeal (R := R) (M := M))
  LinearEquiv.ofBijective (hι.adicCompletionEvalLinearMap M)
    (hι.bijective_adicCompletionEvalLinearMap M)

/-- Explicit formula for `adicCompletionEvalEquivOfArtinian`. -/
theorem adicCompletionEvalEquivOfArtinian_def (hι : IsInjectiveEnvelope ι) (M : Type w)
    [AddCommGroup M] [Module R M] [IsArtinian R M] (x : M) :
    hι.adicCompletionEvalEquivOfArtinian M x = hι.adicCompletionEvalLinearMap M x := rfl

/-- Applying `adicCompletionEvalEquivOfArtinian` to `x : M` and `φ : M →ₗ[R] E` evaluates `φ x`. -/
@[simp, grind =] theorem adicCompletionEvalEquivOfArtinian_apply_apply (hι : IsInjectiveEnvelope ι)
    (M : Type w) [AddCommGroup M] [Module R M] [IsArtinian R M] (x : M) (φ : M →ₗ[R] E) :
    hι.adicCompletionEvalEquivOfArtinian M x φ = φ x := rfl

/-- Evaluating `φ : M →ₗ[R] E` at `(adicCompletionEvalEquivOfArtinian M).symm Ψ` recovers
`Ψ φ`. -/
@[simp] theorem adicCompletionEvalEquivOfArtinian_symm_apply_apply (hι : IsInjectiveEnvelope ι)
    (M : Type w) [AddCommGroup M] [Module R M] [IsArtinian R M]
    (Ψ : let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
      (M →ₗ[R] E) →ₗ[_root_.AdicCompletion (maximalIdeal R) R] E) (φ : M →ₗ[R] E) :
    φ ((hι.adicCompletionEvalEquivOfArtinian M).symm Ψ) = Ψ φ := by
  let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
  let _ := AdicCompletion.torsionModule
    (IsArtinian.mem_primaryComponent_maximalIdeal (R := R) (M := M))
  simpa only [adicCompletionEvalEquivOfArtinian_apply_apply] using
    congrArg (fun Φ : (M →ₗ[R] E) →ₗ[_root_.AdicCompletion (maximalIdeal R) R] E ↦ Φ φ)
      ((hι.adicCompletionEvalEquivOfArtinian M).apply_symm_apply Ψ)

/-- Canonical `R`-linear biduality isomorphism `M ≃ₗ[R] ((M →ₗ[R] E) →ₗ[R̂] E)` for Artinian `M`. -/
def adicCompletionEvalLinearEquivOfArtinian (hι : IsInjectiveEnvelope ι) (M : Type w)
    [AddCommGroup M] [Module R M] [IsArtinian R M] :
    let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
    M ≃ₗ[R] ((M →ₗ[R] E) →ₗ[_root_.AdicCompletion (maximalIdeal R) R] E) :=
  let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
  let _ := AdicCompletion.torsionModule
    (IsArtinian.mem_primaryComponent_maximalIdeal (R := R) (M := M))
  (hι.adicCompletionEvalEquivOfArtinian M).restrictScalars R

/-- Explicit formula for `adicCompletionEvalLinearEquivOfArtinian`. -/
theorem adicCompletionEvalLinearEquivOfArtinian_def (hι : IsInjectiveEnvelope ι) (M : Type w)
    [AddCommGroup M] [Module R M] [IsArtinian R M] (x : M) :
    hι.adicCompletionEvalLinearEquivOfArtinian M x = hι.adicCompletionEvalEquivOfArtinian M x := rfl

/-- Applying `adicCompletionEvalLinearEquivOfArtinian` to `x : M` and `φ : M →ₗ[R] E` evaluates
`φ x`. -/
@[simp, grind =] theorem adicCompletionEvalLinearEquivOfArtinian_apply_apply
    (hι : IsInjectiveEnvelope ι)
    (M : Type w) [AddCommGroup M] [Module R M] [IsArtinian R M] (x : M) (φ : M →ₗ[R] E) :
    hι.adicCompletionEvalLinearEquivOfArtinian M x φ = φ x := rfl

/-- Evaluating `φ : M →ₗ[R] E` at `(adicCompletionEvalLinearEquivOfArtinian M).symm Ψ` recovers
`Ψ φ`. -/
@[simp] theorem adicCompletionEvalLinearEquivOfArtinian_symm_apply_apply
    (hι : IsInjectiveEnvelope ι)
    (M : Type w) [AddCommGroup M] [Module R M] [IsArtinian R M]
    (Ψ : let _ := AdicCompletion.torsionModule hι.mem_primaryComponent
      (M →ₗ[R] E) →ₗ[_root_.AdicCompletion (maximalIdeal R) R] E) (φ : M →ₗ[R] E) :
    φ ((hι.adicCompletionEvalLinearEquivOfArtinian M).symm Ψ) = Ψ φ :=
  hι.adicCompletionEvalEquivOfArtinian_symm_apply_apply M Ψ φ

end ArtinianBiduality

/-! ### 2. Complete local orthogonal lattice anti-isomorphism -/

section CompleteLatticeDuality
universe u v w
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (maximalIdeal R) R] {E : Type v} [AddCommGroup E] [Module R E] [Small.{v} R]
  {ι : ResidueField R →ₗ[R] E}

/-- Over complete `R`, `L.matlisPreorthogonal.matlisOrthogonal E = L` for finite/Artinian `M`. -/
theorem matlisOrthogonal_matlisPreorthogonal (hι : IsInjectiveEnvelope ι) {M : Type w}
    [AddCommGroup M] [Module R M] (hM : Module.Finite R M ∨ IsArtinian R M)
    (L : Submodule R (M →ₗ[R] E)) : L.matlisPreorthogonal.matlisOrthogonal E = L := by
  have := hι.moduleInjective
  exact matlisOrthogonal_matlisPreorthogonal_of_bijective_applyₗ hι.injective
    (hι.bijective_applyₗ_of_finite_or_isArtinian hM) L

/-- **Complete local Matlis lattice anti-isomorphism.** Over a complete Noetherian local ring `R`,
for any `R`-module `M` that is finitely generated or Artinian, `Submodule.matlisOrthogonal` and
`Submodule.matlisPreorthogonal` form `Submodule R M ≃o (Submodule R (M →ₗ[R] E))ᵒᵈ`. -/
def matlisSubmoduleOrderIso (hι : IsInjectiveEnvelope ι) {M : Type w} [AddCommGroup M]
    [Module R M] (hM : Module.Finite R M ∨ IsArtinian R M) :
    Submodule R M ≃o (Submodule R (M →ₗ[R] E))ᵒᵈ :=
  have := hι.moduleInjective
  matlisSubmoduleOrderIsoOfBijective hι.injective (hι.bijective_applyₗ_of_finite_or_isArtinian hM)

/-- Forward application of `matlisSubmoduleOrderIso` sends `N` to
`OrderDual.toDual (N.matlisOrthogonal E)`. -/
@[simp, grind =] theorem matlisSubmoduleOrderIso_apply (hι : IsInjectiveEnvelope ι) {M : Type w}
    [AddCommGroup M] [Module R M] (hM : Module.Finite R M ∨ IsArtinian R M) (N : Submodule R M) :
    hι.matlisSubmoduleOrderIso hM N = OrderDual.toDual (N.matlisOrthogonal E) := rfl

/-- Inverse application of `matlisSubmoduleOrderIso` sends `L` to
`(OrderDual.ofDual L).matlisPreorthogonal`. -/
@[simp, grind =] theorem matlisSubmoduleOrderIso_symm_apply (hι : IsInjectiveEnvelope ι)
    {M : Type w} [AddCommGroup M] [Module R M] (hM : Module.Finite R M ∨ IsArtinian R M)
    (L : (Submodule R (M →ₗ[R] E))ᵒᵈ) :
    (hι.matlisSubmoduleOrderIso hM).symm L = (OrderDual.ofDual L).matlisPreorthogonal := rfl

/-- Specialization of `matlisSubmoduleOrderIso` to finitely generated `R`-modules. -/
def matlisSubmoduleOrderIsoOfFinite (hι : IsInjectiveEnvelope ι) (M : Type w) [AddCommGroup M]
    [Module R M] [Module.Finite R M] : Submodule R M ≃o (Submodule R (M →ₗ[R] E))ᵒᵈ :=
  hι.matlisSubmoduleOrderIso (.inl inferInstance)

/-- Forward application of `matlisSubmoduleOrderIsoOfFinite` sends `N` to
`OrderDual.toDual (N.matlisOrthogonal E)`. -/
@[simp, grind =] theorem matlisSubmoduleOrderIsoOfFinite_apply (hι : IsInjectiveEnvelope ι)
    (M : Type w) [AddCommGroup M] [Module R M] [Module.Finite R M] (N : Submodule R M) :
    hι.matlisSubmoduleOrderIsoOfFinite M N = OrderDual.toDual (N.matlisOrthogonal E) := rfl

/-- Inverse application of `matlisSubmoduleOrderIsoOfFinite` sends `L` to
`(OrderDual.ofDual L).matlisPreorthogonal`. -/
@[simp, grind =] theorem matlisSubmoduleOrderIsoOfFinite_symm_apply (hι : IsInjectiveEnvelope ι)
    (M : Type w) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (L : (Submodule R (M →ₗ[R] E))ᵒᵈ) :
    (hι.matlisSubmoduleOrderIsoOfFinite M).symm L = (OrderDual.ofDual L).matlisPreorthogonal := rfl

/-- Specialization of `matlisSubmoduleOrderIso` to Artinian `R`-modules. -/
def matlisSubmoduleOrderIsoOfArtinian (hι : IsInjectiveEnvelope ι) (M : Type w) [AddCommGroup M]
    [Module R M] [IsArtinian R M] : Submodule R M ≃o (Submodule R (M →ₗ[R] E))ᵒᵈ :=
  hι.matlisSubmoduleOrderIso (.inr inferInstance)

/-- Forward application of `matlisSubmoduleOrderIsoOfArtinian` sends `N` to
`OrderDual.toDual (N.matlisOrthogonal E)`. -/
@[simp, grind =] theorem matlisSubmoduleOrderIsoOfArtinian_apply (hι : IsInjectiveEnvelope ι)
    (M : Type w) [AddCommGroup M] [Module R M] [IsArtinian R M] (N : Submodule R M) :
    hι.matlisSubmoduleOrderIsoOfArtinian M N = OrderDual.toDual (N.matlisOrthogonal E) := rfl

/-- Inverse application of `matlisSubmoduleOrderIsoOfArtinian` sends `L` to
`(OrderDual.ofDual L).matlisPreorthogonal`. -/
@[simp, grind =] theorem matlisSubmoduleOrderIsoOfArtinian_symm_apply (hι : IsInjectiveEnvelope ι)
    (M : Type w) [AddCommGroup M] [Module R M] [IsArtinian R M] (L : (Submodule R (M →ₗ[R] E))ᵒᵈ) :
    (hι.matlisSubmoduleOrderIsoOfArtinian M).symm L = (OrderDual.ofDual L).matlisPreorthogonal :=
  rfl

/-- Over complete `R`, Matlis orthogonalization sends `N₁ ⊓ N₂` to
`N₁.matlisOrthogonal E ⊔ N₂.matlisOrthogonal E` when `M` is finite or Artinian. -/
theorem matlisOrthogonal_inf (hι : IsInjectiveEnvelope ι) {M : Type w} [AddCommGroup M]
    [Module R M] (hM : Module.Finite R M ∨ IsArtinian R M) (N₁ N₂ : Submodule R M) :
    (N₁ ⊓ N₂).matlisOrthogonal E = N₁.matlisOrthogonal E ⊔ N₂.matlisOrthogonal E := by
  have := hι.moduleInjective
  exact matlisOrthogonal_inf_of_bijective_applyₗ hι.injective
    (hι.bijective_applyₗ_of_finite_or_isArtinian hM) N₁ N₂

/-- Over a complete Noetherian local ring, `M →ₗ[R] E` is indecomposable over `R` if and only if
`M` is indecomposable over `R`, for any module `M` that is finitely generated or Artinian. -/
theorem isIndecomposableModule_linearMap_iff (hι : IsInjectiveEnvelope ι) {M : Type w}
    [AddCommGroup M] [Module R M] (hM : Module.Finite R M ∨ IsArtinian R M) :
    IsIndecomposableModule R (M →ₗ[R] E) ↔ IsIndecomposableModule R M := by
  have := hι.moduleInjective
  exact isIndecomposableModule_linearMap_iff_of_bijective_applyₗ hι.injective
    (hι.bijective_applyₗ_of_finite_or_isArtinian hM)

end CompleteLatticeDuality
end TauCeti.IsInjectiveEnvelope

/-! ### 3. Categorical Matlis anti-equivalence over complete Noetherian local rings -/

section ArtinianCategory
universe v u
variable (R : Type u) [Ring R]

/-- Artinian left `R`-modules as an `ObjectProperty` on `ModuleCat.{v} R`. -/
def ModuleCat.isArtinian : ObjectProperty (ModuleCat.{v} R) := fun V ↦ IsArtinian R V

/-- Explicit characterization of `ModuleCat.isArtinian`. -/
theorem ModuleCat.isArtinian_def (V : ModuleCat.{v} R) :
    ModuleCat.isArtinian R V = IsArtinian R V := rfl

variable {R} in
/-- `ModuleCat.isArtinian R V` holds if and only if `IsArtinian R V`. -/
@[simp, grind =] theorem ModuleCat.isArtinian_iff (V : ModuleCat.{v} R) :
    ModuleCat.isArtinian R V ↔ IsArtinian R V := Iff.rfl

/-- Full subcategory of `ModuleCat.{v} R` consisting of Artinian `R`-modules. -/
abbrev ArtinianModuleCat := (ModuleCat.isArtinian.{v} R).FullSubcategory

namespace ArtinianModuleCat

variable {R}

/-- Underlying carrier type of an object of `ArtinianModuleCat.{v} R`. -/
@[reducible] def carrier (M : ArtinianModuleCat.{v} R) : Type v := M.obj.carrier

/-- Coercion from an object of `ArtinianModuleCat.{v} R` to its underlying carrier type. -/
instance instCoeSort : CoeSort (ArtinianModuleCat.{v} R) (Type v) := ⟨carrier⟩

attribute [coe] carrier

/-- The carrier of `M.obj` coincides definitionally with `M.carrier`. -/
@[simp] theorem obj_carrier (M : ArtinianModuleCat.{v} R) :
    M.obj.carrier = M.carrier := rfl

/-- Every object of `ArtinianModuleCat.{v} R` is an Artinian `R`-module. -/
instance instIsArtinian (M : ArtinianModuleCat.{v} R) : IsArtinian R M := M.property

end ArtinianModuleCat

end ArtinianCategory

namespace ArtinianModuleCat
universe v u
section Ring
variable (R : Type u) [Ring R]

/-- `ArtinianModuleCat.{v} R` is inhabited by the trivial Artinian module `PUnit`. -/
instance instInhabited : Inhabited (ArtinianModuleCat.{v} R) :=
  ⟨⟨ModuleCat.of R PUnit, inferInstanceAs (IsArtinian R PUnit)⟩⟩

/-- Bundle an Artinian `R`-module into `ArtinianModuleCat.{v} R`. -/
abbrev of (V : Type v) [AddCommGroup V] [Module R V] [IsArtinian R V] : ArtinianModuleCat.{v} R :=
  ⟨ModuleCat.of R V, inferInstanceAs (IsArtinian R V)⟩

/-- The underlying type of `ArtinianModuleCat.of R V` is `V`. -/
@[simp] theorem of_carrier (V : Type v) [AddCommGroup V] [Module R V] [IsArtinian R V] :
    of R V = V := rfl

variable {R} in
/-- Bundle an `R`-linear map between Artinian modules as a morphism in `ArtinianModuleCat.{v} R`. -/
abbrev ofHom {V W : Type v} [AddCommGroup V] [Module R V] [IsArtinian R V]
    [AddCommGroup W] [Module R W] [IsArtinian R W] (f : V →ₗ[R] W) : of R V ⟶ of R W :=
  ConcreteCategory.ofHom f

variable {R} in
/-- Two morphisms in `ArtinianModuleCat.{v} R` are equal if their underlying `R`-linear maps
agree. -/
@[ext] theorem hom_ext {V W : ArtinianModuleCat.{v} R} {f g : V ⟶ W} (h : f.hom.hom = g.hom.hom) :
    f = g := ObjectProperty.hom_ext _ (ModuleCat.hom_ext h)

variable {R}

/-- The underlying `R`-linear map of a composition in `ArtinianModuleCat.{v} R` is composition of
linear maps. -/
@[simp] theorem hom_hom_comp {A B C : ArtinianModuleCat.{v} R} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom.hom = g.hom.hom.comp f.hom.hom := rfl

/-- The underlying `R`-linear map of the identity morphism in `ArtinianModuleCat.{v} R` is
`LinearMap.id`. -/
@[simp] theorem hom_hom_id (A : ArtinianModuleCat.{v} R) :
    (𝟙 A : A ⟶ A).hom.hom = LinearMap.id := rfl

/-- The underlying `R`-linear map of `ArtinianModuleCat.ofHom f` is `f`. -/
@[simp] theorem hom_hom_ofHom {V W : Type v} [AddCommGroup V] [Module R V] [IsArtinian R V]
    [AddCommGroup W] [Module R W] [IsArtinian R W] (f : V →ₗ[R] W) : (ofHom f).hom.hom = f := rfl

/-- The underlying `R`-linear map of a sum of morphisms in `ArtinianModuleCat.{v} R` is the sum of
their underlying linear maps. -/
@[simp] theorem hom_hom_add {V W : ArtinianModuleCat.{v} R} (f g : V ⟶ W) :
    (f + g).hom.hom = f.hom.hom + g.hom.hom := rfl

/-- Extract the underlying `R`-linear equivalence from an `ArtinianModuleCat.{v} R` isomorphism. -/
def isoToLinearEquiv {V W : ArtinianModuleCat.{v} R} (i : V ≅ W) : V ≃ₗ[R] W :=
  ((forget₂ (ArtinianModuleCat.{v} R) (ModuleCat.{v} R)).mapIso i).toLinearEquiv

/-- Explicit formula for `ArtinianModuleCat.isoToLinearEquiv`. -/
theorem isoToLinearEquiv_def {V W : ArtinianModuleCat.{v} R} (i : V ≅ W) : isoToLinearEquiv i =
    ((forget₂ (ArtinianModuleCat.{v} R) (ModuleCat.{v} R)).mapIso i).toLinearEquiv := rfl

/-- Forward application of `ArtinianModuleCat.isoToLinearEquiv` is evaluation of `i.hom`. -/
@[simp, grind =] theorem isoToLinearEquiv_apply {V W : ArtinianModuleCat.{v} R} (i : V ≅ W)
    (v : V) : isoToLinearEquiv i v = i.hom.hom.hom v := rfl

/-- Inverse application of `ArtinianModuleCat.isoToLinearEquiv` is evaluation of `i.inv`. -/
@[simp, grind =] theorem isoToLinearEquiv_symm_apply {V W : ArtinianModuleCat.{v} R} (i : V ≅ W)
    (w : W) : (isoToLinearEquiv i).symm w = i.inv.hom.hom w := rfl

section Iso
variable {V W : Type v} [AddCommGroup V] [Module R V] [IsArtinian R V]
  [AddCommGroup W] [Module R W] [IsArtinian R W]

/-- Promote an `R`-linear equivalence of Artinian modules to an `ArtinianModuleCat.{v} R` iso. -/
def _root_.LinearEquiv.toArtinianModuleCatIso (e : V ≃ₗ[R] W) :
    ArtinianModuleCat.of R V ≅ ArtinianModuleCat.of R W where
  hom := ConcreteCategory.ofHom e.toLinearMap
  inv := ConcreteCategory.ofHom e.symm.toLinearMap
  hom_inv_id := by ext x; exact e.left_inv x
  inv_hom_id := by ext y; exact e.right_inv y

/-- Explicit formula for `LinearEquiv.toArtinianModuleCatIso`. -/
theorem _root_.LinearEquiv.toArtinianModuleCatIso_def (e : V ≃ₗ[R] W) : e.toArtinianModuleCatIso =
    { hom := ConcreteCategory.ofHom e.toLinearMap, inv := ConcreteCategory.ofHom e.symm.toLinearMap
      hom_inv_id := by ext x; exact e.left_inv x, inv_hom_id := by ext y; exact e.right_inv y } :=
  rfl

/-- The forward linear map of `LinearEquiv.toArtinianModuleCatIso e` is `e.toLinearMap`. -/
@[simp] theorem _root_.LinearEquiv.toArtinianModuleCatIso_hom_hom_hom (e : V ≃ₗ[R] W) :
    e.toArtinianModuleCatIso.hom.hom.hom = e.toLinearMap := rfl

/-- The inverse linear map of `LinearEquiv.toArtinianModuleCatIso e` is `e.symm.toLinearMap`. -/
@[simp] theorem _root_.LinearEquiv.toArtinianModuleCatIso_inv_hom_hom (e : V ≃ₗ[R] W) :
    e.toArtinianModuleCatIso.inv.hom.hom = e.symm.toLinearMap := rfl

end Iso

variable (R) in
/-- The object property `ModuleCat.isArtinian.{v} R` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphisms :
    (ModuleCat.isArtinian.{v} R).IsClosedUnderIsomorphisms where
  of_iso {M N} e h := by
    have : IsArtinian R M := (ModuleCat.isArtinian_iff M).mp h
    exact (ModuleCat.isArtinian_iff N).mpr (isArtinian_of_linearEquiv e.toLinearEquiv)

variable (R) in
/-- The object property `ModuleCat.isArtinian.{v} R` contains a zero object. -/
instance instContainsZero : (ModuleCat.isArtinian.{v} R).ContainsZero where
  exists_zero := ⟨ModuleCat.of R PUnit, ModuleCat.isZero_of_subsingleton _,
    (ModuleCat.isArtinian_iff _).mpr inferInstance⟩

variable (R) in
/-- The object property `ModuleCat.isArtinian.{v} R` is closed under binary products. -/
instance instIsClosedUnderBinaryProducts :
    (ModuleCat.isArtinian.{v} R).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun M N hM hN ↦ by
    have : IsArtinian R M := (ModuleCat.isArtinian_iff M).mp hM
    have : IsArtinian R N := (ModuleCat.isArtinian_iff N).mp hN
    exact (ModuleCat.isArtinian_iff _).mpr
      (isArtinian_of_linearEquiv (ModuleCat.biprodIsoProd M N).toLinearEquiv.symm)

end Ring

section CommRing
variable {R : Type u} [CommRing R]

/-- The underlying `R`-linear map of a scalar multiple of a morphism in `ArtinianModuleCat.{v} R`
is the scalar multiple of its underlying linear map. -/
@[simp] theorem hom_hom_smul {V W : ArtinianModuleCat.{v} R} (r : R) (f : V ⟶ W) :
    (r • f).hom.hom = r • f.hom.hom := rfl

end CommRing
end ArtinianModuleCat

namespace TauCeti.IsInjectiveEnvelope
section CategoricalEquivalence
universe u v
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {E : Type v} [AddCommGroup E] [Module R E] [Small.{v} R] {ι : ResidueField R →ₗ[R] E}

/-- Contravariant Matlis dual functor `(FGModuleCat.{v} R)ᵒᵖ ⥤ ArtinianModuleCat.{v} R` sending a
finitely generated `R`-module `M` to `M →ₗ[R] E` over any Noetherian local ring `R`. -/
def fgToArtinianMatlisDual (hι : IsInjectiveEnvelope ι) :
    (FGModuleCat.{v} R)ᵒᵖ ⥤ ArtinianModuleCat.{v} R where
  obj M := have := hι.isArtinian_linearMap_of_finite M.unop; ArtinianModuleCat.of R (M.unop →ₗ[R] E)
  map {M M'} g :=
    have := hι.isArtinian_linearMap_of_finite M.unop
    have := hι.isArtinian_linearMap_of_finite M'.unop
    ArtinianModuleCat.ofHom (g.unop.hom.hom.lcomp R E)

/-- The underlying type of `hι.fgToArtinianMatlisDual.obj M` is `M.unop →ₗ[R] E`. -/
@[simp] theorem fgToArtinianMatlisDual_obj_carrier (hι : IsInjectiveEnvelope ι)
    (M : (FGModuleCat.{v} R)ᵒᵖ) :
    (hι.fgToArtinianMatlisDual.obj M : Type v) = (M.unop →ₗ[R] E) := rfl

/-- The underlying `R`-linear map of `hι.fgToArtinianMatlisDual.map g` is precomposition
`g.unop.hom.hom.lcomp R E`. -/
@[simp] theorem fgToArtinianMatlisDual_map_hom_hom (hι : IsInjectiveEnvelope ι)
    {M M' : (FGModuleCat.{v} R)ᵒᵖ} (g : M ⟶ M') :
    (hι.fgToArtinianMatlisDual.map g).hom.hom = g.unop.hom.hom.lcomp R E := rfl

/-- The contravariant Matlis dual functor `hι.fgToArtinianMatlisDual` is additive. -/
instance instAdditiveFgToArtinianMatlisDual (hι : IsInjectiveEnvelope ι) :
    hι.fgToArtinianMatlisDual.Additive where
  map_add {M _ f g} := ArtinianModuleCat.hom_ext <|
    LinearMap.ext fun (φ : M.unop →ₗ[R] E) ↦ LinearMap.ext fun x ↦ by
      change φ ((f + g).unop.hom.hom x) = φ (f.unop.hom.hom x) + φ (g.unop.hom.hom x)
      rw [unop_add, FGModuleCat.hom_hom_add, LinearMap.add_apply, map_add]

/-- `hι.fgToArtinianMatlisDual` preserves composition length on `FGModuleCat.{v} R`. -/
theorem length_fgToArtinianMatlisDual_obj (hι : IsInjectiveEnvelope ι) (M : (FGModuleCat.{v} R)ᵒᵖ) :
    Module.length R (hι.fgToArtinianMatlisDual.obj M) = Module.length R M.unop :=
  hι.length_linearMap M.unop

variable [IsAdicComplete (maximalIdeal R) R]

/-- Contravariant Matlis dual functor `(ArtinianModuleCat.{v} R)ᵒᵖ ⥤ FGModuleCat.{v} R` sending an
Artinian `R`-module `N` to `N →ₗ[R] E` over a complete Noetherian local ring `R`. -/
def artinianToFGMatlisDual (hι : IsInjectiveEnvelope ι) :
    (ArtinianModuleCat.{v} R)ᵒᵖ ⥤ FGModuleCat.{v} R where
  obj N :=
    have := hι.finite_linearMap_iff_isArtinian.mpr (inferInstance : IsArtinian R N.unop)
    FGModuleCat.of R (N.unop →ₗ[R] E)
  map {N N'} g :=
    have := hι.finite_linearMap_iff_isArtinian.mpr (inferInstance : IsArtinian R N.unop)
    have := hι.finite_linearMap_iff_isArtinian.mpr (inferInstance : IsArtinian R N'.unop)
    FGModuleCat.ofHom (g.unop.hom.hom.lcomp R E)

/-- The underlying type of `hι.artinianToFGMatlisDual.obj N` is `N.unop →ₗ[R] E`. -/
@[simp] theorem artinianToFGMatlisDual_obj_carrier (hι : IsInjectiveEnvelope ι)
    (N : (ArtinianModuleCat.{v} R)ᵒᵖ) :
    (hι.artinianToFGMatlisDual.obj N : Type v) = (N.unop →ₗ[R] E) := rfl

/-- The underlying `R`-linear map of `hι.artinianToFGMatlisDual.map g` is precomposition
`g.unop.hom.hom.lcomp R E`. -/
@[simp] theorem artinianToFGMatlisDual_map_hom_hom (hι : IsInjectiveEnvelope ι)
    {N N' : (ArtinianModuleCat.{v} R)ᵒᵖ} (g : N ⟶ N') :
    (hι.artinianToFGMatlisDual.map g).hom.hom = g.unop.hom.hom.lcomp R E := rfl

/-- The contravariant Matlis dual functor `hι.artinianToFGMatlisDual` is additive. -/
instance instAdditiveArtinianToFGMatlisDual (hι : IsInjectiveEnvelope ι) :
    hι.artinianToFGMatlisDual.Additive where
  map_add {N _ f g} := FGModuleCat.hom_ext <|
    LinearMap.ext fun (φ : N.unop →ₗ[R] E) ↦ LinearMap.ext fun x ↦ by
      change φ ((f + g).unop.hom.hom x) = φ (f.unop.hom.hom x) + φ (g.unop.hom.hom x)
      rw [unop_add, ArtinianModuleCat.hom_hom_add, LinearMap.add_apply, map_add]

/-- Evaluation isomorphism `M ≅ D_E(D_E(M))` in `FGModuleCat.{v} R` over complete `R`. -/
def fgEvalIso (hι : IsInjectiveEnvelope ι) (M : FGModuleCat.{v} R) :
    M ≅ hι.artinianToFGMatlisDual.obj (op (hι.fgToArtinianMatlisDual.obj (op M))) :=
  have := hι.isArtinian_linearMap_of_finite M
  have := hι.finite_linearMap_iff_isArtinian.mpr (hι.isArtinian_linearMap_of_finite M)
  (hι.evalEquivOfFinite M).toFGModuleCatIso

/-- Explicit formula for `TauCeti.IsInjectiveEnvelope.fgEvalIso`. -/
theorem fgEvalIso_def (hι : IsInjectiveEnvelope ι) (M : FGModuleCat.{v} R) : hι.fgEvalIso M =
    (have := hι.isArtinian_linearMap_of_finite M
     have := hι.finite_linearMap_iff_isArtinian.mpr (hι.isArtinian_linearMap_of_finite M)
     (hι.evalEquivOfFinite M).toFGModuleCatIso) := rfl

/-- The forward linear map of `hι.fgEvalIso M` is `(hι.evalEquivOfFinite M).toLinearMap`. -/
@[simp] theorem fgEvalIso_hom_hom_hom (hι : IsInjectiveEnvelope ι) (M : FGModuleCat.{v} R) :
    (hι.fgEvalIso M).hom.hom.hom = (hι.evalEquivOfFinite M).toLinearMap := rfl

/-- The inverse linear map of `hι.fgEvalIso M` is `(hι.evalEquivOfFinite M).symm.toLinearMap`. -/
@[simp] theorem fgEvalIso_inv_hom_hom (hι : IsInjectiveEnvelope ι) (M : FGModuleCat.{v} R) :
    (hι.fgEvalIso M).inv.hom.hom = (hι.evalEquivOfFinite M).symm.toLinearMap := rfl

/-- Evaluation isomorphism `N ≅ D_E(D_E(N))` in `ArtinianModuleCat.{v} R` over complete `R`. -/
def artinianEvalIso (hι : IsInjectiveEnvelope ι) (N : ArtinianModuleCat.{v} R) :
    N ≅ hι.fgToArtinianMatlisDual.obj (op (hι.artinianToFGMatlisDual.obj (op N))) :=
  have := hι.finite_linearMap_iff_isArtinian.mpr (inferInstance : IsArtinian R N)
  have := hι.isArtinian_linearMap_of_finite (N →ₗ[R] E)
  (hι.evalEquivOfArtinian N).toArtinianModuleCatIso

/-- Explicit formula for `TauCeti.IsInjectiveEnvelope.artinianEvalIso`. -/
theorem artinianEvalIso_def (hι : IsInjectiveEnvelope ι) (N : ArtinianModuleCat.{v} R) :
    hι.artinianEvalIso N = (have :=
        hι.finite_linearMap_iff_isArtinian.mpr (inferInstance : IsArtinian R N);
      have := hι.isArtinian_linearMap_of_finite (N →ₗ[R] E);
      (hι.evalEquivOfArtinian N).toArtinianModuleCatIso) := rfl

/-- The forward linear map of `hι.artinianEvalIso N` is
`(hι.evalEquivOfArtinian N).toLinearMap`. -/
@[simp] theorem artinianEvalIso_hom_hom_hom (hι : IsInjectiveEnvelope ι)
    (N : ArtinianModuleCat.{v} R) :
    (hι.artinianEvalIso N).hom.hom.hom = (hι.evalEquivOfArtinian N).toLinearMap := rfl

/-- The inverse linear map of `hι.artinianEvalIso N` is
`(hι.evalEquivOfArtinian N).symm.toLinearMap`. -/
@[simp] theorem artinianEvalIso_inv_hom_hom (hι : IsInjectiveEnvelope ι)
    (N : ArtinianModuleCat.{v} R) :
    (hι.artinianEvalIso N).inv.hom.hom = (hι.evalEquivOfArtinian N).symm.toLinearMap := rfl

/-- **Categorical Matlis anti-equivalence over a complete Noetherian local ring.** The contravariant
Matlis dual functors `hι.fgToArtinianMatlisDual` and `hι.artinianToFGMatlisDual` form an adjoint
categorical equivalence `(FGModuleCat.{v} R)ᵒᵖ ≌ ArtinianModuleCat.{v} R` whose unit and counit are
induced by point evaluation. -/
def fgArtinianMatlisEquivalence (hι : IsInjectiveEnvelope ι) :
    (FGModuleCat.{v} R)ᵒᵖ ≌ ArtinianModuleCat.{v} R where
  functor := hι.fgToArtinianMatlisDual
  inverse := hι.artinianToFGMatlisDual.rightOp
  unitIso := NatIso.ofComponents (fun M ↦ (hι.fgEvalIso M.unop).symm.op) fun {M M'} g ↦ by
    apply Quiver.Hom.unop_inj
    change (hι.fgEvalIso M'.unop).inv ≫ g.unop =
      hι.artinianToFGMatlisDual.map (hι.fgToArtinianMatlisDual.map g).op ≫ (hι.fgEvalIso M.unop).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    refine FGModuleCat.hom_ext (LinearMap.ext fun x ↦ LinearMap.ext fun φ ↦ ?_)
    exact (hι.evalEquivOfFinite_apply_apply M.unop (g.unop.hom.hom x) φ).trans
      (hι.evalEquivOfFinite_apply_apply M'.unop x (φ.comp g.unop.hom.hom)).symm
  counitIso := NatIso.ofComponents (fun N ↦ (hι.artinianEvalIso N).symm) fun {N N'} g ↦ by
    dsimp only [Functor.id_map, Functor.comp_map, Functor.rightOp_map, Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    refine ArtinianModuleCat.hom_ext (LinearMap.ext fun x ↦ LinearMap.ext fun φ ↦ ?_)
    exact (hι.evalEquivOfArtinian_apply_apply N x (φ.comp g.hom.hom)).trans
      (hι.evalEquivOfArtinian_apply_apply N' (g.hom.hom x) φ).symm
  functor_unitIso_comp M := by
    refine (Iso.comp_inv_eq_id (hι.artinianEvalIso (hι.fgToArtinianMatlisDual.obj M))).mpr ?_
    refine ArtinianModuleCat.hom_ext
      (LinearMap.ext fun (φ : M.unop →ₗ[R] E) ↦ LinearMap.ext fun Ψ ↦ ?_)
    obtain ⟨x, rfl⟩ := (hι.evalEquivOfFinite M.unop).surjective Ψ
    change φ ((hι.evalEquivOfFinite M.unop).symm (hι.evalEquivOfFinite M.unop x)) =
      hι.evalEquivOfFinite M.unop x φ
    rw [(hι.evalEquivOfFinite M.unop).symm_apply_apply, hι.evalEquivOfFinite_apply_apply]

/-- The forward functor of `hι.fgArtinianMatlisEquivalence` is `hι.fgToArtinianMatlisDual`. -/
@[simp] theorem fgArtinianMatlisEquivalence_functor (hι : IsInjectiveEnvelope ι) :
    hι.fgArtinianMatlisEquivalence.functor = hι.fgToArtinianMatlisDual := rfl

/-- The inverse functor of `hι.fgArtinianMatlisEquivalence` is
`hι.artinianToFGMatlisDual.rightOp`. -/
@[simp] theorem fgArtinianMatlisEquivalence_inverse (hι : IsInjectiveEnvelope ι) :
    hι.fgArtinianMatlisEquivalence.inverse = hι.artinianToFGMatlisDual.rightOp := rfl

/-- The unopped component of the inverse unit isomorphism of `hι.fgArtinianMatlisEquivalence` at
`M` is `(hι.fgEvalIso M.unop).hom`. -/
@[simp] theorem fgArtinianMatlisEquivalence_unitIso_inv_app_unop (hι : IsInjectiveEnvelope ι)
    (M : (FGModuleCat.{v} R)ᵒᵖ) :
    (hι.fgArtinianMatlisEquivalence.unitIso.inv.app M).unop = (hι.fgEvalIso M.unop).hom := rfl

/-- The component of the inverse counit isomorphism of `hι.fgArtinianMatlisEquivalence` at `N` is
`(hι.artinianEvalIso N).hom`. -/
@[simp] theorem fgArtinianMatlisEquivalence_counitIso_inv_app (hι : IsInjectiveEnvelope ι)
    (N : ArtinianModuleCat.{v} R) :
    hι.fgArtinianMatlisEquivalence.counitIso.inv.app N = (hι.artinianEvalIso N).hom := rfl

/-- Contravariant adjunction `hι.fgToArtinianMatlisDual ⊣ hι.artinianToFGMatlisDual.rightOp`. -/
def fgArtinianMatlisAdjunction (hι : IsInjectiveEnvelope ι) :
    hι.fgToArtinianMatlisDual ⊣ hι.artinianToFGMatlisDual.rightOp :=
  hι.fgArtinianMatlisEquivalence.toAdjunction

/-- Explicit definition of `fgArtinianMatlisAdjunction` via `Equivalence.toAdjunction`. -/
theorem fgArtinianMatlisAdjunction_def (hι : IsInjectiveEnvelope ι) :
    hι.fgArtinianMatlisAdjunction = hι.fgArtinianMatlisEquivalence.toAdjunction := rfl

/-- Over complete `R`, `hι.fgToArtinianMatlisDual` preserves and reflects indecomposability. -/
theorem isIndecomposableModule_fgToArtinianMatlisDual_obj_iff (hι : IsInjectiveEnvelope ι)
    (M : (FGModuleCat.{v} R)ᵒᵖ) : IsIndecomposableModule R (hι.fgToArtinianMatlisDual.obj M) ↔
      IsIndecomposableModule R M.unop :=
  hι.isIndecomposableModule_linearMap_iff (.inl inferInstance)

/-- Over complete `R`, `hι.artinianToFGMatlisDual` preserves and reflects indecomposability. -/
theorem isIndecomposableModule_artinianToFGMatlisDual_obj_iff (hι : IsInjectiveEnvelope ι)
    (N : (ArtinianModuleCat.{v} R)ᵒᵖ) : IsIndecomposableModule R (hι.artinianToFGMatlisDual.obj N) ↔
      IsIndecomposableModule R N.unop :=
  hι.isIndecomposableModule_linearMap_iff (.inr inferInstance)

/-- On `ArtinianModuleCat.{v} R`, `hι.artinianToFGMatlisDual` preserves composition length. -/
theorem length_artinianToFGMatlisDual_obj (hι : IsInjectiveEnvelope ι)
    (N : (ArtinianModuleCat.{v} R)ᵒᵖ) :
    Module.length R (hι.artinianToFGMatlisDual.obj N) = Module.length R N.unop :=
  hι.length_linearMap N.unop

/-- Over a complete Noetherian local ring `R`, scalar action identifies `R` with the endomorphism
`R`-algebra `Module.End R E` of the residue-field injective hull `E`. -/
def completeAlgEquivEnd (hι : IsInjectiveEnvelope ι) : R ≃ₐ[R] Module.End R E :=
  AlgEquiv.ofBijective (Algebra.lsmul R R E) <| by
    have := hι.moduleInjective
    refine ⟨(injective_iff_map_eq_zero _).mpr fun r hr ↦ ?_,
      fun f ↦ let ⟨r, hr⟩ := hι.exists_eq_smul_id f; ⟨r, hr.symm⟩⟩
    have hann : (Submodule.torsionBySet R E (⊥ : Ideal R)).annihilator = ⊥ :=
      annihilator_torsionBySet_of_injective hι.injective (⊥ : Ideal R)
    have hmem : r ∈ (Submodule.torsionBySet R E (⊥ : Ideal R)).annihilator :=
      Submodule.mem_annihilator.mpr fun x _ ↦ LinearMap.congr_fun hr x
    rwa [hann, Submodule.mem_bot] at hmem

/-- Applying `hι.completeAlgEquivEnd r` to `x : E` yields scalar multiplication `r • x`. -/
@[simp, grind =] theorem completeAlgEquivEnd_apply_apply (hι : IsInjectiveEnvelope ι) (r : R)
    (x : E) : hι.completeAlgEquivEnd r x = r • x := rfl

/-- Over a complete Noetherian local ring `R`, the Matlis dual `E →ₗ[R] E` of the residue-field
injective hull `E` is canonically `R`-linearly isomorphic to `R`. -/
def completeEndLinearEquivSelf (hι : IsInjectiveEnvelope ι) : (E →ₗ[R] E) ≃ₗ[R] R :=
  hι.completeAlgEquivEnd.toLinearEquiv.symm

/-- Explicit characterization of `completeEndLinearEquivSelf` via `completeAlgEquivEnd`. -/
theorem completeEndLinearEquivSelf_def (hι : IsInjectiveEnvelope ι) (φ : E →ₗ[R] E) :
    hι.completeEndLinearEquivSelf φ = hι.completeAlgEquivEnd.symm φ := rfl

/-- Applying `hι.completeEndLinearEquivSelf.symm r` to `x : E` yields scalar multiplication
`r • x`. -/
@[simp, grind =] theorem completeEndLinearEquivSelf_symm_apply_apply (hι : IsInjectiveEnvelope ι)
    (r : R) (x : E) : hι.completeEndLinearEquivSelf.symm r x = r • x := rfl

end CategoricalEquivalence

section SameUniverseExchange
universe v
variable {R : Type v} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {E : Type v} [AddCommGroup E] [Module R E] {ι : ResidueField R →ₗ[R] E}

/-- Canonical isomorphism `D_E(R) ≅ E` in `ArtinianModuleCat.{v} R` over `R : Type v`. -/
def fgToArtinianMatlisDualSelfIso (hι : IsInjectiveEnvelope ι) :
    hι.fgToArtinianMatlisDual.obj (op (FGModuleCat.of R R)) ≅
      (have := hι.isArtinian; ArtinianModuleCat.of R E) :=
  have := hι.isArtinian
  have := hι.isArtinian_linearMap_of_finite R
  (LinearMap.ringLmapEquivSelf R R E).toArtinianModuleCatIso

/-- Explicit formula for `TauCeti.IsInjectiveEnvelope.fgToArtinianMatlisDualSelfIso`. -/
theorem fgToArtinianMatlisDualSelfIso_def (hι : IsInjectiveEnvelope ι) :
    hι.fgToArtinianMatlisDualSelfIso = (have := hι.isArtinian;
      have := hι.isArtinian_linearMap_of_finite R;
      (LinearMap.ringLmapEquivSelf R R E).toArtinianModuleCatIso) := rfl

/-- The forward linear map of `hι.fgToArtinianMatlisDualSelfIso` is
`(LinearMap.ringLmapEquivSelf R R E).toLinearMap`. -/
@[simp] theorem fgToArtinianMatlisDualSelfIso_hom_hom_hom (hι : IsInjectiveEnvelope ι) :
    hι.fgToArtinianMatlisDualSelfIso.hom.hom.hom =
      (LinearMap.ringLmapEquivSelf R R E).toLinearMap := rfl

/-- The inverse linear map of `hι.fgToArtinianMatlisDualSelfIso` is
`(LinearMap.ringLmapEquivSelf R R E).symm.toLinearMap`. -/
@[simp] theorem fgToArtinianMatlisDualSelfIso_inv_hom_hom (hι : IsInjectiveEnvelope ι) :
    hι.fgToArtinianMatlisDualSelfIso.inv.hom.hom =
      (LinearMap.ringLmapEquivSelf R R E).symm.toLinearMap := rfl

variable [IsAdicComplete (maximalIdeal R) R]

/-- Canonical isomorphism `D_E(E) ≅ R` in `FGModuleCat.{v} R` over complete `R : Type v`. -/
def artinianToFGMatlisDualHullIso (hι : IsInjectiveEnvelope ι) :
    (have := hι.isArtinian;
      hι.artinianToFGMatlisDual.obj (op (ArtinianModuleCat.of R E))) ≅ FGModuleCat.of R R :=
  have := hι.isArtinian
  have := hι.finite_linearMap_iff_isArtinian.mpr hι.isArtinian
  hι.completeEndLinearEquivSelf.toFGModuleCatIso

/-- Explicit formula for `TauCeti.IsInjectiveEnvelope.artinianToFGMatlisDualHullIso`. -/
theorem artinianToFGMatlisDualHullIso_def (hι : IsInjectiveEnvelope ι) :
    hι.artinianToFGMatlisDualHullIso = (have := hι.isArtinian;
      have := hι.finite_linearMap_iff_isArtinian.mpr hι.isArtinian;
      hι.completeEndLinearEquivSelf.toFGModuleCatIso) := rfl

/-- The forward linear map of `hι.artinianToFGMatlisDualHullIso` is
`hι.completeEndLinearEquivSelf.toLinearMap`. -/
@[simp] theorem artinianToFGMatlisDualHullIso_hom_hom_hom (hι : IsInjectiveEnvelope ι) :
    hι.artinianToFGMatlisDualHullIso.hom.hom.hom = hι.completeEndLinearEquivSelf.toLinearMap := rfl

/-- The inverse linear map of `hι.artinianToFGMatlisDualHullIso` is
`hι.completeEndLinearEquivSelf.symm.toLinearMap`. -/
@[simp] theorem artinianToFGMatlisDualHullIso_inv_hom_hom (hι : IsInjectiveEnvelope ι) :
    hι.artinianToFGMatlisDualHullIso.inv.hom.hom =
      hι.completeEndLinearEquivSelf.symm.toLinearMap := rfl

end SameUniverseExchange
end TauCeti.IsInjectiveEnvelope

/-! ### 4. Separation of finite and Artinian modules on 1-dimensional complete local domains -/

namespace IsLocalRing
section DomainSeparation
universe u
variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- If a commutative local ring `R` has `ringKrullDim R = 1`, then `maximalIdeal R ≠ ⊥`. -/
theorem maximalIdeal_ne_bot_of_ringKrullDim_eq_one (hdim : ringKrullDim R = 1) :
    maximalIdeal R ≠ ⊥ := fun hbot ↦
  let h0 := ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr hbot)
  zero_ne_one (h0.symm.trans hdim)

variable [IsDomain R]

/-- A commutative local integral domain with `maximalIdeal R ≠ ⊥` is not Artinian over itself
(an Artinian integral domain is a field, so its maximal ideal would be `⊥`). -/
theorem not_isArtinian_self_of_maximalIdeal_ne_bot (hm : maximalIdeal R ≠ ⊥) :
    ¬ IsArtinian R R :=
  fun _ ↦ hm (isField_iff_maximalIdeal_eq.mp (IsArtinianRing.isField_of_isDomain R))

/-- Over any local domain with `maximalIdeal R ≠ ⊥`, `R` is finite and not Artinian over `R`. -/
theorem finite_and_not_isArtinian_self_of_maximalIdeal_ne_bot (hm : maximalIdeal R ≠ ⊥) :
    Module.Finite R R ∧ ¬ IsArtinian R R :=
  ⟨inferInstance, not_isArtinian_self_of_maximalIdeal_ne_bot hm⟩

/-- Over any 1-dimensional local domain `R`, `R` is finite and not Artinian over `R`. -/
theorem finite_and_not_isArtinian_self_of_ringKrullDim_eq_one (hdim : ringKrullDim R = 1) :
    Module.Finite R R ∧ ¬ IsArtinian R R := finite_and_not_isArtinian_self_of_maximalIdeal_ne_bot
  (maximalIdeal_ne_bot_of_ringKrullDim_eq_one hdim)

end DomainSeparation
end IsLocalRing

namespace TauCeti.IsInjectiveEnvelope
section HullSeparation
universe u v
variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (maximalIdeal R) R] {E : Type v} [AddCommGroup E] [Module R E] [Small.{v} R]
  {ι : ResidueField R →ₗ[R] E}

/-- Over complete local domain `R` (`maximalIdeal R ≠ ⊥`), `E` is Artinian and not finite. -/
theorem isArtinian_and_not_finite_of_maximalIdeal_ne_bot (hι : IsInjectiveEnvelope ι)
    (hm : maximalIdeal R ≠ ⊥) : IsArtinian R E ∧ ¬ Module.Finite R E := by
  refine ⟨hι.isArtinian, fun hfin ↦ ?_⟩
  have : IsArtinian R (E →ₗ[R] E) := (hι.finite_iff_isArtinian_linearMap E).mp hfin
  exact IsLocalRing.not_isArtinian_self_of_maximalIdeal_ne_bot hm
    (isArtinian_of_linearEquiv hι.completeEndLinearEquivSelf)

/-- Over any 1-dimensional complete Noetherian local domain `R`, `E` is Artinian and not finite. -/
theorem isArtinian_and_not_finite_of_ringKrullDim_eq_one (hι : IsInjectiveEnvelope ι)
    (hdim : ringKrullDim R = 1) : IsArtinian R E ∧ ¬ Module.Finite R E :=
  hι.isArtinian_and_not_finite_of_maximalIdeal_ne_bot
    (IsLocalRing.maximalIdeal_ne_bot_of_ringKrullDim_eq_one hdim)

end HullSeparation
end TauCeti.IsInjectiveEnvelope

namespace PowerSeries

/-- The formal power series ring `PowerSeries ℚ` has Krull dimension `1`. -/
theorem ringKrullDim_rat : ringKrullDim (PowerSeries ℚ) = 1 := by
  rw [PowerSeries.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_isField (Field.toIsField ℚ), zero_add]

/-- `PowerSeries ℚ` is adically complete with respect to its maximal ideal `(X)`. -/
scoped instance isAdicComplete_maximalIdeal_rat :
    IsAdicComplete (maximalIdeal (PowerSeries ℚ)) (PowerSeries ℚ) := by
  have hmax : maximalIdeal (PowerSeries ℚ) = Ideal.span {PowerSeries.X} := by
    rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, maximalIdeal_eq_bot,
      ← RingHom.ker_eq_comap_bot, PowerSeries.ker_constantCoeff]
  rw [hmax]; infer_instance

/-- Over `PowerSeries ℚ`, the regular module is finitely generated and not Artinian. -/
theorem finite_and_not_isArtinian_rat : Module.Finite (PowerSeries ℚ) (PowerSeries ℚ) ∧
    ¬ IsArtinian (PowerSeries ℚ) (PowerSeries ℚ) :=
  IsLocalRing.finite_and_not_isArtinian_self_of_ringKrullDim_eq_one ringKrullDim_rat

end PowerSeries

namespace ModuleCat

/-- Positive witness for `ModuleCat.isArtinian` on the nontrivial carrier `ℚ`. -/
theorem isArtinian_of_rat : Nontrivial ℚ ∧ ModuleCat.isArtinian ℚ (ModuleCat.of ℚ ℚ) :=
  ⟨inferInstance, inferInstanceAs (IsArtinian ℚ ℚ)⟩

/-- Negative witness for `ModuleCat.isArtinian` on `PowerSeries ℚ`. -/
theorem not_isArtinian_of_powerSeries_rat : Nontrivial (PowerSeries ℚ) ∧
    ¬ ModuleCat.isArtinian (PowerSeries ℚ) (ModuleCat.of (PowerSeries ℚ) (PowerSeries ℚ)) :=
  ⟨inferInstance, PowerSeries.finite_and_not_isArtinian_rat.2⟩

end ModuleCat

namespace TauCeti

open scoped _root_.PowerSeries in
/-- Concrete complete 1-dimensional domain witness on `PowerSeries ℚ`: `PowerSeries ℚ` is a
nontrivial 1-dimensional complete Noetherian local domain that is finite and not Artinian over
itself, while the injective hull `E` of its residue field is Artinian and not finitely generated
over `PowerSeries ℚ`. -/
theorem exists_isInjectiveEnvelope_powerSeries_rat_isArtinian_and_not_finite :
    Nontrivial (PowerSeries ℚ) ∧
      ringKrullDim (PowerSeries ℚ) = 1 ∧
      IsAdicComplete (maximalIdeal (PowerSeries ℚ)) (PowerSeries ℚ) ∧
      (Module.Finite (PowerSeries ℚ) (PowerSeries ℚ) ∧
        ¬ IsArtinian (PowerSeries ℚ) (PowerSeries ℚ)) ∧
      ∃ (E : Type) (_ : AddCommGroup E) (_ : Module (PowerSeries ℚ) E)
        (ι : ResidueField (PowerSeries ℚ) →ₗ[PowerSeries ℚ] E),
        IsInjectiveEnvelope ι ∧ IsArtinian (PowerSeries ℚ) E ∧
        ¬ Module.Finite (PowerSeries ℚ) E := by
  refine ⟨inferInstance, PowerSeries.ringKrullDim_rat, inferInstance,
    PowerSeries.finite_and_not_isArtinian_rat, ?_⟩
  let ⟨E, _, _, ι, hι⟩ := exists_isInjectiveEnvelope (PowerSeries ℚ) (ResidueField (PowerSeries ℚ))
  exact ⟨E, _, _, ι, hι,
    hι.isArtinian_and_not_finite_of_ringKrullDim_eq_one PowerSeries.ringKrullDim_rat⟩

end TauCeti
