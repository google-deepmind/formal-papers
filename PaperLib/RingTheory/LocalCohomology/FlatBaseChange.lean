module

public import PaperLib.RingTheory.LocalCohomology.CechComparison
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import PaperLib.RingTheory.LocalCohomology.Principal
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.RingTheory.AdicCompletion.Noetherian

/-!
# Faithfully Flat Annihilator Contraction and Flat Base Change for Local Cohomology

Establishes faithfully flat annihilator contraction for arbitrary modules without finite generation
hypotheses, constructs the degreewise and cochain-complex base change isomorphisms for ordered
algebraic Čech complexes over arbitrary commutative algebras, proves flat and faithfully flat base
change for Čech cohomology and local cohomology over Noetherian commutative rings, deduces linear
invariance and annihilator preservation of local cohomology under ring equivalences, and provides
arithmetic witnesses along `ℤ → ℚ`, `ℤ → ℤ[X]`, and `ℤ → ℤ₂` on `H^1_{(2)}(ℤ)`.

## Main declarations

- `Module.FaithfullyFlat.annihilator_tensorProduct_right`,
  `Module.FaithfullyFlat.annihilator_tensorProduct_left`,
  `Module.FaithfullyFlat.comap_annihilator_tensorProduct`,
  `Module.FaithfullyFlat.annihilator_eq_bot_of_tensorProduct`: annihilator invariance and
  contraction along faithfully flat tensor products for arbitrary modules.
- `localCohomology.cechProd_comp_algebraMap`, `localCohomology.cechLocalizedBaseChangeEquiv`,
  `localCohomology.cechCochainBaseChangeLinearEquiv`, `localCohomology.cechComplexBaseChangeObjIso`,
  `localCohomology.cechComplexBaseChangeObjIso_hom_naturality`,
  `localCohomology.cechComplexBaseChangeNatIso`, `localCohomology.cechFlatBaseChangeNatIso`,
  `localCohomology.cechFlatBaseChangeLinearEquiv`: Čech complex and flat cohomology base change.
- `localCohomology.flatBaseChangeNatIso`, `localCohomology.flatBaseChangeLinearEquiv`,
  `localCohomology.flatBaseChangeSelfLinearEquiv`,
  `localCohomology.nontrivial_map_of_faithfullyFlat`,
  `localCohomology.subsingleton_map_of_faithfullyFlat`, `localCohomology.nontrivial_self_map_iff`,
  `localCohomology.comap_annihilator_localCohomology_map`,
  `localCohomology.comap_annihilator_localCohomology_self`,
  `localCohomology.annihilator_self_eq_bot_of_map`: flat and faithfully flat local cohomology base
  change over Noetherian commutative rings.
- `localCohomology.ringEquivSelfLinearEquiv`, `localCohomology.ringEquivComapSelfLinearEquiv`,
  `localCohomology.nontrivial_map_self_iff_of_ringEquiv`,
  `localCohomology.nontrivial_self_iff_of_ringEquiv`,
  `localCohomology.comap_annihilator_map_self_of_ringEquiv`,
  `localCohomology.annihilator_map_self_eq_bot_iff_of_ringEquiv`,
  `localCohomology.annihilator_self_eq_bot_iff_of_ringEquiv`: invariance under ring equivalences.
- `localCohomology.annihilator_one_span_two_int`,
  `localCohomology.subsingleton_rat_tensor_one_span_two_int`,
  `localCohomology.nontrivial_one_map_span_two_polynomial_int`,
  `localCohomology.nontrivial_one_map_span_two_adicCompletion_int`,
  `localCohomology.nontrivial_adicCompletion_tensor_one_span_two_int`: arithmetic witnesses on
  `H^1_{(2)}(ℤ)` along `ℤ → ℚ`, `ℤ → ℤ[X]`, and `ℤ → ℤ₂`.

## References

* Majid Eghbali, *A note on the Annihilator of local cohomology modules in characteristic zero*,
  arXiv:1501.00718 (2015) (source licensed under CC BY 3.0).
-/

public section

universe u

open CategoryTheory Limits
open scoped TensorProduct ChangeOfRings

/-! ### 1. Faithfully flat annihilator contraction for arbitrary modules -/

namespace Module.FaithfullyFlat

section Annihilator

variable {R : Type*} [CommRing R]

/-- Tensoring on the left with a faithfully flat `R`-module `N` preserves the `R`-annihilator of
any `R`-module `M` (without finite generation assumptions). -/
theorem annihilator_tensorProduct_right (N : Type*) [AddCommGroup N] [Module R N]
    [Module.FaithfullyFlat R N] (M : Type*) [AddCommGroup M] [Module R M] :
    Module.annihilator R (N ⊗[R] M) = Module.annihilator R M := by
  ext r
  rw [Module.mem_annihilator_iff_lsmul_eq_zero, Module.mem_annihilator_iff_lsmul_eq_zero,
    Module.FaithfullyFlat.zero_iff_lTensor_zero R N (LinearMap.lsmul R M r)]
  have hl : LinearMap.lsmul R (N ⊗[R] M) r = LinearMap.lTensor N (LinearMap.lsmul R M r) :=
    TensorProduct.ext' fun n m ↦ by simp [LinearMap.lsmul_apply, LinearMap.lTensor_tmul]
  rw [hl]

/-- Tensoring on the right with a faithfully flat `R`-module `N` preserves the `R`-annihilator of
any `R`-module `M` (without finite generation assumptions). -/
theorem annihilator_tensorProduct_left (M : Type*) [AddCommGroup M] [Module R M]
    (N : Type*) [AddCommGroup N] [Module R N] [Module.FaithfullyFlat R N] :
    Module.annihilator R (M ⊗[R] N) = Module.annihilator R M := by
  rw [(TensorProduct.comm R M N).annihilator_eq, annihilator_tensorProduct_right]

/-- Contracting the `S`-annihilator of `S ⊗[R] M` along a faithfully flat `R`-algebra `S` recovers
the `R`-annihilator of `M` for any `R`-module `M` (without finite generation assumptions). -/
theorem comap_annihilator_tensorProduct (S : Type*) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] (M : Type*) [AddCommGroup M] [Module R M] :
    (Module.annihilator S (S ⊗[R] M)).comap (algebraMap R S) = Module.annihilator R M := by
  rw [Module.comap_annihilator, annihilator_tensorProduct_right]

/-- If `S` is a faithfully flat `R`-algebra and `S ⊗[R] M` has trivial `S`-annihilator, then `M`
has trivial `R`-annihilator. -/
theorem annihilator_eq_bot_of_tensorProduct {S : Type*} [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] {M : Type*} [AddCommGroup M] [Module R M]
    (h : Module.annihilator S (S ⊗[R] M) = ⊥) :
    Module.annihilator R M = ⊥ := by
  rw [← comap_annihilator_tensorProduct S M, h, eq_bot_iff]
  intro r hr
  rw [Ideal.mem_comap] at hr
  rw [Submodule.mem_bot] at hr ⊢
  exact FaithfulSMul.algebraMap_injective R S (hr.trans (map_zero _).symm)

end Annihilator

end Module.FaithfullyFlat

/-! ### 2. Base change of Čech cochains, complexes, and flat cohomology -/

namespace localCohomology

section CechBaseChange

/-- `cechProd` commutes with `algebraMap R S`. -/
@[simp, grind =]
theorem cechProd_comp_algebraMap {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {J : Type*} (f : J → R) (T : Finset J) :
    cechProd (algebraMap R S ∘ f) T = algebraMap R S (cechProd f T) := by
  rw [cechProd_def, cechProd_def, map_prod]; rfl

variable {R : Type u} [CommRing R]

private lemma algebraMap_mem_cechSubmonoid (S : Type u) [CommRing S] [Algebra R S]
    {J : Type*} (f : J → R) (T : Finset J) (u : cechSubmonoid f T) :
    algebraMap R S u.val ∈ cechSubmonoid (algebraMap R S ∘ f) T := by
  obtain ⟨n, hn⟩ := (cechSubmonoid_def f T ▸ u.property : u.val ∈ Submonoid.powers (cechProd f T))
  rw [cechSubmonoid_def, cechProd_comp_algebraMap]
  exact ⟨n, by dsimp only at hn ⊢; rw [← map_pow, hn]⟩

private lemma isUnit_end_localizedBaseChange_target (S : Type u) [CommRing S] [Algebra R S]
    {J : Type*} (f : J → R) (T : Finset J) (M : Type u) [AddCommGroup M] [Module R M]
    (u : cechSubmonoid f T) :
    IsUnit (algebraMap R
      (Module.End R (LocalizedModule (cechSubmonoid (algebraMap R S ∘ f) T)
          (S ⊗[R] M))) u.val) := by
  let U' := cechSubmonoid (algebraMap R S ∘ f) T
  let L₂ := LocalizedModule U' (S ⊗[R] M)
  let u' : U' := ⟨algebraMap R S u.val, algebraMap_mem_cechSubmonoid S f T u⟩
  obtain ⟨v, hv⟩ := IsLocalizedModule.map_units (LocalizedModule.mkLinearMap U' (S ⊗[R] M)) u'
  let restrictEnd : Module.End S L₂ →+* Module.End R L₂ :=
    { toFun := fun g ↦ g.restrictScalars R, map_one' := rfl, map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have heq : restrictEnd (algebraMap S (Module.End S L₂) u'.val) =
      algebraMap R (Module.End R L₂) u.val := LinearMap.ext fun z ↦ algebraMap_smul S u.val z
  rw [← heq, ← hv]; exact v.isUnit.map restrictEnd

private lemma isUnit_end_tensor_localizedModule (S : Type u) [CommRing S] [Algebra R S]
    {J : Type*} (f : J → R) (T : Finset J) (M : Type u) [AddCommGroup M] [Module R M]
    (u' : cechSubmonoid (algebraMap R S ∘ f) T) :
    IsUnit (algebraMap S
      (Module.End S (S ⊗[R] LocalizedModule (cechSubmonoid f T) M)) u'.val) := by
  let U := cechSubmonoid f T
  let N := LocalizedModule U M
  obtain ⟨n, hn⟩ := (cechSubmonoid_def (algebraMap R S ∘ f) T ▸ u'.property :
    u'.val ∈ Submonoid.powers (cechProd (algebraMap R S ∘ f) T))
  have hu' : u'.val = algebraMap R S ((cechProd f T) ^ n) := by
    rw [← hn, cechProd_comp_algebraMap, map_pow]
  let u : U := ⟨(cechProd f T) ^ n, by dsimp only [U]; rw [cechSubmonoid_def]; exact ⟨n, rfl⟩⟩
  obtain ⟨v, hv⟩ := IsLocalizedModule.map_units (LocalizedModule.mkLinearMap U M) u
  let liftEnd : Module.End R N →+* Module.End S (S ⊗[R] N) :=
    { toFun := fun g ↦ g.baseChange S, map_one' := LinearMap.baseChange_one R N
      map_mul' := LinearMap.baseChange_mul, map_zero' := LinearMap.baseChange_zero
      map_add' := LinearMap.baseChange_add }
  have heq : liftEnd (algebraMap R (Module.End R N) u.val) =
      algebraMap S (Module.End S (S ⊗[R] N)) u'.val :=
    TensorProduct.AlgebraTensorModule.ext fun s₀ y ↦ by
      change s₀ ⊗ₜ[R] (u.val • y) = u'.val • (s₀ ⊗ₜ[R] y)
      rw [hu', ← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul,
        ← TensorProduct.smul_tmul']
  rw [← heq, ← hv]; exact v.isUnit.map liftEnd

/-- Canonical `S`-linear equivalence identifying `S ⊗[R] LocalizedModule (cechSubmonoid f T) M`
with `LocalizedModule (cechSubmonoid (algebraMap R S ∘ f) T) (S ⊗[R] M)`. -/
noncomputable def cechLocalizedBaseChangeEquiv (S : Type u) [CommRing S] [Algebra R S]
    {J : Type*} (f : J → R) (T : Finset J) (M : Type u) [AddCommGroup M] [Module R M] :
    (S ⊗[R] LocalizedModule (cechSubmonoid f T) M) ≃ₗ[S]
      LocalizedModule (cechSubmonoid (algebraMap R S ∘ f) T) (S ⊗[R] M) :=
  let U := cechSubmonoid f T
  let U' := cechSubmonoid (algebraMap R S ∘ f) T
  let ιR : M →ₗ[R] LocalizedModule U' (S ⊗[R] M) :=
    ((LocalizedModule.mkLinearMap U' (S ⊗[R] M)).restrictScalars R).comp
      (TensorProduct.mk R S M 1)
  let φ₀ : LocalizedModule U M →ₗ[R] LocalizedModule U' (S ⊗[R] M) :=
    LocalizedModule.lift U ιR (isUnit_end_localizedBaseChange_target S f T M)
  let φ : (S ⊗[R] LocalizedModule U M) →ₗ[S] LocalizedModule U' (S ⊗[R] M) :=
    LinearMap.liftBaseChange S φ₀
  let ψ : LocalizedModule U' (S ⊗[R] M) →ₗ[S] (S ⊗[R] LocalizedModule U M) :=
    LocalizedModule.lift U' ((LocalizedModule.mkLinearMap U M).baseChange S)
      (isUnit_end_tensor_localizedModule S f T M)
  LinearEquiv.ofLinearMap φ ψ
    (by
      refine IsLocalizedModule.linearMap_ext U' (LocalizedModule.mkLinearMap U' (S ⊗[R] M))
        (LocalizedModule.mkLinearMap U' (S ⊗[R] M)) (TensorProduct.AlgebraTensorModule.ext
          fun s m ↦ ?_)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
        LocalizedModule.mkLinearMap_apply]
      dsimp only [φ, ψ, φ₀, ιR]
      rw [LocalizedModule.lift_mk_one, LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
        LocalizedModule.mkLinearMap_apply, LocalizedModule.lift_mk_one]
      change s • LocalizedModule.mk ((1 : S) ⊗ₜ[R] m) 1 = LocalizedModule.mk (s ⊗ₜ[R] m) 1
      rw [LocalizedModule.smul'_mk, TensorProduct.smul_tmul', smul_eq_mul, mul_one])
    (by
      refine TensorProduct.AlgebraTensorModule.ext fun s x ↦ ?_
      have hs : s ⊗ₜ[R] x = s • ((1 : S) ⊗ₜ[R] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hs, map_smul, map_smul]; congr 1
      let lhsR : LocalizedModule U M →ₗ[R] (S ⊗[R] LocalizedModule U M) :=
        ((ψ.comp φ).restrictScalars R).comp (TensorProduct.mk R S (LocalizedModule U M) 1)
      let rhsR : LocalizedModule U M →ₗ[R] (S ⊗[R] LocalizedModule U M) :=
        TensorProduct.mk R S (LocalizedModule U M) 1
      refine LinearMap.congr_fun (show lhsR = rhsR from
        IsLocalizedModule.ext U (LocalizedModule.mkLinearMap U M)
          (fun u ↦ ?_) (LinearMap.ext fun m ↦ ?_)) x
      · obtain ⟨v, hv⟩ := IsLocalizedModule.map_units (LocalizedModule.mkLinearMap U M) u
        let liftEnd : Module.End R (LocalizedModule U M) →+*
            Module.End R (S ⊗[R] LocalizedModule U M) :=
          { toFun := fun g ↦ LinearMap.lTensor S g, map_one' := LinearMap.lTensor_id S _
            map_mul' := fun g₁ g₂ ↦ LinearMap.lTensor_comp S g₁ g₂
            map_zero' := LinearMap.lTensor_zero S
            map_add' := fun g₁ g₂ ↦ LinearMap.lTensor_add S g₁ g₂ }
        have heq : liftEnd (algebraMap R (Module.End R (LocalizedModule U M)) u.val) =
            algebraMap R (Module.End R (S ⊗[R] LocalizedModule U M)) u.val :=
          TensorProduct.ext' fun s₀ y ↦ by simp [liftEnd]
        rw [← heq, ← hv]; exact v.isUnit.map liftEnd
      · rw [LinearMap.comp_apply, LinearMap.comp_apply, LocalizedModule.mkLinearMap_apply]
        dsimp only [lhsR, rhsR, φ, ψ, φ₀, ιR]
        rw [LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearMap.comp_apply,
          TensorProduct.mk_apply, LinearMap.liftBaseChange_tmul, one_smul,
          LocalizedModule.lift_mk_one, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
          TensorProduct.mk_apply, LocalizedModule.mkLinearMap_apply, LocalizedModule.lift_mk_one,
          LinearMap.baseChange_tmul, LocalizedModule.mkLinearMap_apply, TensorProduct.mk_apply])

/-- Evaluation of `cechLocalizedBaseChangeEquiv` on `s ⊗ₜ LocalizedModule.mk m 1`. -/
@[simp, grind =]
theorem cechLocalizedBaseChangeEquiv_tmul_mk_one (S : Type u) [CommRing S] [Algebra R S]
    {J : Type*} (f : J → R) (T : Finset J) (M : Type u) [AddCommGroup M] [Module R M]
    (s : S) (m : M) :
    cechLocalizedBaseChangeEquiv S f T M (s ⊗ₜ[R] LocalizedModule.mk m 1) =
      LocalizedModule.mk (s ⊗ₜ[R] m) (1 : cechSubmonoid (algebraMap R S ∘ f) T) := by
  change LinearMap.liftBaseChange S _ (s ⊗ₜ[R] LocalizedModule.mk m 1) =
    LocalizedModule.mk (s ⊗ₜ[R] m) 1
  rw [LinearMap.liftBaseChange_tmul, LocalizedModule.lift_mk_one, LinearMap.comp_apply,
    LinearMap.coe_restrictScalars, TensorProduct.mk_apply, LocalizedModule.mkLinearMap_apply,
    LocalizedModule.smul'_mk, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Evaluation of `cechLocalizedBaseChangeEquiv` on `s ⊗ₜ mkLinearMap _ M m`. -/
@[grind =]
theorem cechLocalizedBaseChangeEquiv_tmul_mkLinearMap (S : Type u) [CommRing S] [Algebra R S]
    {J : Type*} (f : J → R) (T : Finset J) (M : Type u) [AddCommGroup M] [Module R M]
    (s : S) (m : M) :
    cechLocalizedBaseChangeEquiv S f T M
        (s ⊗ₜ[R] LocalizedModule.mkLinearMap (cechSubmonoid f T) M m) =
      LocalizedModule.mkLinearMap (cechSubmonoid (algebraMap R S ∘ f) T) (S ⊗[R] M)
        (s ⊗ₜ[R] m) := by
  simp

/-- Evaluation of `(cechLocalizedBaseChangeEquiv S f T M).symm` on `LocalizedModule.mk (s ⊗ₜ m) 1`.
-/
@[simp, grind =]
theorem cechLocalizedBaseChangeEquiv_symm_mk_tmul_one (S : Type u) [CommRing S]
    [Algebra R S] {J : Type*} (f : J → R) (T : Finset J) (M : Type u) [AddCommGroup M]
    [Module R M] (s : S) (m : M) :
    (cechLocalizedBaseChangeEquiv S f T M).symm (LocalizedModule.mk (s ⊗ₜ[R] m) 1) =
      s ⊗ₜ[R] LocalizedModule.mk m 1 := by
  apply (cechLocalizedBaseChangeEquiv S f T M).injective
  rw [LinearEquiv.apply_symm_apply, cechLocalizedBaseChangeEquiv_tmul_mk_one]

/-- Evaluation of `(cechLocalizedBaseChangeEquiv S f T M).symm` on `mkLinearMap _ (S ⊗[R] M)
(s ⊗ₜ m)`. -/
@[grind =]
theorem cechLocalizedBaseChangeEquiv_symm_mkLinearMap_tmul (S : Type u) [CommRing S]
    [Algebra R S] {J : Type*} (f : J → R) (T : Finset J) (M : Type u) [AddCommGroup M]
    [Module R M] (s : S) (m : M) :
    (cechLocalizedBaseChangeEquiv S f T M).symm
        (LocalizedModule.mkLinearMap (cechSubmonoid (algebraMap R S ∘ f) T) (S ⊗[R] M)
          (s ⊗ₜ[R] m)) =
      s ⊗ₜ[R] LocalizedModule.mkLinearMap (cechSubmonoid f T) M m := by
  simp

private lemma cechLocalizedBaseChangeEquiv_tmul_cechTransition (S : Type u) [CommRing S]
    [Algebra R S] {J : Type*} (f : J → R) {T₁ T₂ : Finset J} (hTS : T₁ ⊆ T₂)
    (M : Type u) [AddCommGroup M] [Module R M] (s : S)
    (x : LocalizedModule (cechSubmonoid f T₁) M) :
    cechLocalizedBaseChangeEquiv S f T₂ M (s ⊗ₜ[R] cechTransition f hTS M x) =
      cechTransition (algebraMap R S ∘ f) hTS (S ⊗[R] M)
        (cechLocalizedBaseChangeEquiv S f T₁ M (s ⊗ₜ[R] x)) := by
  have hs₁ : s ⊗ₜ[R] cechTransition f hTS M x = s • ((1 : S) ⊗ₜ[R] cechTransition f hTS M x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hs₂ : s ⊗ₜ[R] x = s • ((1 : S) ⊗ₜ[R] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hs₁, hs₂, map_smul, map_smul, map_smul]; congr 1
  let lhsR : LocalizedModule (cechSubmonoid f T₁) M →ₗ[R]
      LocalizedModule (cechSubmonoid (algebraMap R S ∘ f) T₂) (S ⊗[R] M) :=
    (((cechLocalizedBaseChangeEquiv S f T₂ M).toLinearMap.restrictScalars R).comp
      (TensorProduct.mk R S _ 1)).comp (cechTransition f hTS M)
  let rhsR : LocalizedModule (cechSubmonoid f T₁) M →ₗ[R]
      LocalizedModule (cechSubmonoid (algebraMap R S ∘ f) T₂) (S ⊗[R] M) :=
    ((cechTransition (algebraMap R S ∘ f) hTS (S ⊗[R] M)).restrictScalars R).comp
      (((cechLocalizedBaseChangeEquiv S f T₁ M).toLinearMap.restrictScalars R).comp
        (TensorProduct.mk R S _ 1))
  refine LinearMap.congr_fun (show lhsR = rhsR from
    IsLocalizedModule.ext (cechSubmonoid f T₁) (LocalizedModule.mkLinearMap (cechSubmonoid f T₁) M)
      (fun u ↦ ?_) (LinearMap.ext fun m ↦ ?_)) x
  · obtain ⟨n, hn⟩ :=
      (cechSubmonoid_def f T₁ ▸ u.property : u.val ∈ Submonoid.powers (cechProd f T₁))
    obtain ⟨c, hc⟩ := cechProd_dvd_of_subset f hTS
    let L₂ := LocalizedModule (cechSubmonoid (algebraMap R S ∘ f) T₂) (S ⊗[R] M)
    let u₂ : cechSubmonoid f T₂ := ⟨cechProd f T₂, by rw [cechSubmonoid_def]; exact ⟨1, pow_one _⟩⟩
    obtain ⟨v, hv⟩ := isUnit_end_localizedBaseChange_target S f T₂ M u₂
    have hcomm : ∀ g : Module.End R L₂, ∀ r₀ : R,
        g * algebraMap R (Module.End R L₂) r₀ = algebraMap R (Module.End R L₂) r₀ * g :=
      fun g r₀ ↦ LinearMap.ext fun z ↦ g.map_smul r₀ z
    have hunit₁ : IsUnit (algebraMap R (Module.End R L₂) (cechProd f T₁)) :=
      isUnit_iff_exists.mpr ⟨algebraMap R (Module.End R L₂) c * (v⁻¹ : (Module.End R L₂)ˣ),
        by rw [← mul_assoc, ← map_mul, ← hc, ← hv, Units.mul_inv],
        by rw [mul_assoc, hcomm (v⁻¹ : (Module.End R L₂)ˣ) _, ← mul_assoc,
             hcomm (algebraMap R (Module.End R L₂) c) _, ← map_mul, ← hc, ← hv, Units.mul_inv]⟩
    rw [← hn, map_pow]; exact hunit₁.pow n
  · rw [LinearMap.comp_apply, LinearMap.comp_apply]
    dsimp only [lhsR, rhsR, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_toLinearMap, TensorProduct.mk_apply]
    rw [cechTransition_mkLinearMap, cechLocalizedBaseChangeEquiv_tmul_mkLinearMap,
      cechLocalizedBaseChangeEquiv_tmul_mkLinearMap, cechTransition_mkLinearMap]

private lemma cechLocalizedBaseChangeEquiv_tmul_map (S : Type u) [CommRing S] [Algebra R S]
    {J : Type*} (f : J → R) (T : Finset J) {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) (s : S)
    (x : LocalizedModule (cechSubmonoid f T) M) :
    cechLocalizedBaseChangeEquiv S f T N
        (s ⊗ₜ[R] LocalizedModule.map (cechSubmonoid f T) φ x) =
      LocalizedModule.map (cechSubmonoid (algebraMap R S ∘ f) T) (φ.baseChange S)
        (cechLocalizedBaseChangeEquiv S f T M (s ⊗ₜ[R] x)) := by
  let mapS : LocalizedModule (cechSubmonoid (algebraMap R S ∘ f) T) (S ⊗[R] M) →ₗ[S]
      LocalizedModule (cechSubmonoid (algebraMap R S ∘ f) T) (S ⊗[R] N) :=
    (LocalizedModule.map (cechSubmonoid (algebraMap R S ∘ f) T) (φ.baseChange S)).restrictScalars S
  let mapR : LocalizedModule (cechSubmonoid f T) M →ₗ[R] LocalizedModule (cechSubmonoid f T) N :=
    (LocalizedModule.map (cechSubmonoid f T) φ).restrictScalars R
  change cechLocalizedBaseChangeEquiv S f T N (s ⊗ₜ[R] mapR x) =
    mapS (cechLocalizedBaseChangeEquiv S f T M (s ⊗ₜ[R] x))
  have hs₁ : s ⊗ₜ[R] mapR x = s • ((1 : S) ⊗ₜ[R] mapR x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hs₂ : s ⊗ₜ[R] x = s • ((1 : S) ⊗ₜ[R] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hs₁, hs₂, map_smul, map_smul, map_smul]; congr 1
  let lhsR : LocalizedModule (cechSubmonoid f T) M →ₗ[R]
      LocalizedModule (cechSubmonoid (algebraMap R S ∘ f) T) (S ⊗[R] N) :=
    (((cechLocalizedBaseChangeEquiv S f T N).toLinearMap.restrictScalars R).comp
      (TensorProduct.mk R S _ 1)).comp mapR
  let rhsR : LocalizedModule (cechSubmonoid f T) M →ₗ[R]
      LocalizedModule (cechSubmonoid (algebraMap R S ∘ f) T) (S ⊗[R] N) :=
    (mapS.restrictScalars R).comp
      (((cechLocalizedBaseChangeEquiv S f T M).toLinearMap.restrictScalars R).comp
        (TensorProduct.mk R S _ 1))
  refine LinearMap.congr_fun (show lhsR = rhsR from
    IsLocalizedModule.ext (cechSubmonoid f T) (LocalizedModule.mkLinearMap (cechSubmonoid f T) M)
      (isUnit_end_localizedBaseChange_target S f T N) (LinearMap.ext fun m ↦ ?_)) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  dsimp only [lhsR, rhsR, mapR, mapS, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_toLinearMap, TensorProduct.mk_apply]
  have hmap₁ : LocalizedModule.map (cechSubmonoid f T) φ
      (LocalizedModule.mkLinearMap (cechSubmonoid f T) M m) =
      LocalizedModule.mkLinearMap (cechSubmonoid f T) N (φ m) := by
    rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mkLinearMap_apply,
      LocalizedModule.map_mk]
  have hmap₂ : LocalizedModule.map (cechSubmonoid (algebraMap R S ∘ f) T) (φ.baseChange S)
      (LocalizedModule.mkLinearMap (cechSubmonoid (algebraMap R S ∘ f) T) (S ⊗[R] M)
        ((1 : S) ⊗ₜ[R] m)) =
      LocalizedModule.mkLinearMap (cechSubmonoid (algebraMap R S ∘ f) T) (S ⊗[R] N)
        ((φ.baseChange S) ((1 : S) ⊗ₜ[R] m)) := by
    rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mkLinearMap_apply,
      LocalizedModule.map_mk]
  rw [hmap₁, cechLocalizedBaseChangeEquiv_tmul_mkLinearMap,
    cechLocalizedBaseChangeEquiv_tmul_mkLinearMap, hmap₂, LinearMap.baseChange_tmul]

/-- Canonical `S`-linear degreewise equivalence identifying `S ⊗[R] CechCochain f M p` with
`CechCochain (algebraMap R S ∘ f) (S ⊗[R] M) p` for a finite linearly ordered index type `J`. -/
noncomputable def cechCochainBaseChangeLinearEquiv (S : Type u) [CommRing S] [Algebra R S]
    {J : Type} [Finite J] [LinearOrder J] (f : J → R) (M : Type u) [AddCommGroup M] [Module R M]
    (p : ℕ) :
    (S ⊗[R] CechCochain f M p) ≃ₗ[S] CechCochain (algebraMap R S ∘ f) (S ⊗[R] M) p :=
  let _ := Fintype.ofFinite J
  (TensorProduct.piRight R S S
    (fun T : {T : Finset J // T.card = p} ↦ LocalizedModule (cechSubmonoid f T.val) M)).trans
    (LinearEquiv.piCongrRight fun T ↦ cechLocalizedBaseChangeEquiv S f T.val M)

/-- Pointwise evaluation of `cechCochainBaseChangeLinearEquiv` on a pure tensor `s ⊗ₜ c`. -/
@[simp, grind =]
theorem cechCochainBaseChangeLinearEquiv_tmul_apply (S : Type u) [CommRing S] [Algebra R S]
    {J : Type} [Finite J] [LinearOrder J] (f : J → R) (M : Type u) [AddCommGroup M] [Module R M]
    (p : ℕ) (s : S) (c : CechCochain f M p) (T : {T : Finset J // T.card = p}) :
    cechCochainBaseChangeLinearEquiv S f M p (s ⊗ₜ[R] c) T =
      cechLocalizedBaseChangeEquiv S f T.val M (s ⊗ₜ[R] c T) := by
  simp [cechCochainBaseChangeLinearEquiv]

private lemma cechCochainBaseChangeLinearEquiv_comm_cechDiff (S : Type u) [CommRing S]
    [Algebra R S] {J : Type} [Finite J] [LinearOrder J] (f : J → R) (M : Type u)
    [AddCommGroup M] [Module R M] (p : ℕ) :
    (cechCochainBaseChangeLinearEquiv S f M (p + 1)).toLinearMap.comp
        ((cechDiff f M p).baseChange S) =
      (cechDiff (algebraMap R S ∘ f) (S ⊗[R] M) p).comp
        (cechCochainBaseChangeLinearEquiv S f M p).toLinearMap := by
  refine TensorProduct.AlgebraTensorModule.ext fun s c ↦ funext fun T ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul,
    cechCochainBaseChangeLinearEquiv_tmul_apply, cechDiff_apply, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul, ← TensorProduct.smul_tmul',
    map_smul, cechLocalizedBaseChangeEquiv_tmul_cechTransition]
  simp [map_pow, map_neg, map_one]

private lemma cechCochainBaseChangeLinearEquiv_comm_map (S : Type u) [CommRing S] [Algebra R S]
    {J : Type} [Finite J] [LinearOrder J] (f : J → R) {M N : Type u} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) (p : ℕ) :
    (cechCochainBaseChangeLinearEquiv S f N p).toLinearMap.comp
        ((cechCochainMap f φ p).baseChange S) =
      (cechCochainMap (algebraMap R S ∘ f) (φ.baseChange S) p).comp
        (cechCochainBaseChangeLinearEquiv S f M p).toLinearMap := by
  refine TensorProduct.AlgebraTensorModule.ext fun s c ↦ funext fun T ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul,
    cechCochainBaseChangeLinearEquiv_tmul_apply, cechCochainMap_apply]
  exact cechLocalizedBaseChangeEquiv_tmul_map S f T.val φ s (c T)

@[reassoc]
private lemma extendScalars_inv_comp_map_comp_hom (S : Type u) [CommRing S] [Algebra R S]
    {M N : ModuleCat.{u} R} (φ : M ⟶ N) :
    (ModuleCat.extendScalarsAlgebraMapIso (S := S) M).inv ≫
      (ModuleCat.extendScalars (algebraMap R S)).map φ ≫
      (ModuleCat.extendScalarsAlgebraMapIso (S := S) N).hom =
    ModuleCat.ofHom (φ.hom.baseChange S) := by
  apply ModuleCat.hom_ext
  refine TensorProduct.AlgebraTensorModule.ext fun s m ↦ ?_
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  exact (congrArg ((ModuleCat.extendScalarsAlgebraMapIso (S := S) N).hom ∘
      (ModuleCat.extendScalars (algebraMap R S)).map φ)
    (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul M s m)).trans
    ((congrArg (ModuleCat.extendScalarsAlgebraMapIso (S := S) N).hom
      (ModuleCat.ExtendScalars.map_tmul (algebraMap R S) φ s m)).trans
      (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul N s (φ m)))

private noncomputable def cechComplexTermTensorEquiv (S : Type u) [CommRing S] [Algebra R S]
    {J : Type} [Finite J] [LinearOrder J] (f : J → R) (M : ModuleCat.{u} R) (p : ℕ) :
    (S ⊗[R] (((cechComplex f).obj M).X p)) ≃ₗ[S]
      ((cechComplex (algebraMap R S ∘ f)).obj (ModuleCat.of S (S ⊗[R] M))).X p :=
  ((cechComplexXEquiv f M p).baseChange R S _ _).trans
    ((cechCochainBaseChangeLinearEquiv S f M p).trans
      (cechComplexXEquiv (algebraMap R S ∘ f) (ModuleCat.of S (S ⊗[R] M)) p).symm)

private noncomputable def cechComplexTermBaseChangeIso (S : Type u) [CommRing S] [Algebra R S]
    {J : Type} [Finite J] [LinearOrder J] (f : J → R) (M : ModuleCat.{u} R) (p : ℕ) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (((cechComplex f).obj M).X p) ≅
      ((cechComplex (algebraMap R S ∘ f)).obj (ModuleCat.of S (S ⊗[R] M))).X p :=
  ModuleCat.extendScalarsAlgebraMapIso (((cechComplex f).obj M).X p) ≪≫
    (cechComplexTermTensorEquiv S f M p).toModuleIso

/-- Objectwise cochain complex isomorphism identifying the scalar extension of `(cechComplex f).obj
M` along `algebraMap R S` with `(cechComplex (algebraMap R S ∘ f)).obj (ModuleCat.of S (S ⊗[R] M))`.
-/
noncomputable def cechComplexBaseChangeObjIso (S : Type u) [CommRing S] [Algebra R S]
    {J : Type} [Finite J] [LinearOrder J] (f : J → R) (M : ModuleCat.{u} R) :
    (cechComplex f ⋙
        (ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj M ≅
      (cechComplex (algebraMap R S ∘ f)).obj (ModuleCat.of S (S ⊗[R] M)) :=
  HomologicalComplex.Hom.isoOfComponents (fun p ↦ cechComplexTermBaseChangeIso S f M p) (by
    rintro p _ rfl
    rw [← cancel_epi
      (ModuleCat.extendScalarsAlgebraMapIso (S := S) (((cechComplex f).obj M).X p)).inv]
    dsimp only [Functor.comp_obj, Functor.mapHomologicalComplex_obj_d,
      cechComplexTermBaseChangeIso, Iso.trans_hom]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc,
      extendScalars_inv_comp_map_comp_hom_assoc S (((cechComplex f).obj M).d p (p + 1))]
    apply ModuleCat.hom_ext; refine LinearMap.ext fun z ↦ ?_
    let fS := algebraMap R S ∘ f
    let MS := ModuleCat.of S (S ⊗[R] M)
    induction z using TensorProduct.inductionOn with
    | tmul s c =>
      have hd₁ : cechComplexXEquiv f M (p + 1) ((((cechComplex f).obj M).d p (p + 1)).hom c) =
          cechDiff f M p (cechComplexXEquiv f M p c) := by rw [cechComplex_obj_d]; rfl
      have hd₂ : ∀ x : CechCochain fS (S ⊗[R] M) p,
          (((cechComplex fS).obj MS).d p (p + 1)).hom ((cechComplexXEquiv fS MS p).symm x) =
            (cechComplexXEquiv fS MS (p + 1)).symm (cechDiff fS (S ⊗[R] M) p x) := fun x ↦ by
        rw [cechComplex_obj_d]; rfl
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
      change (((cechComplex fS).obj MS).d p (p + 1)).hom ((cechComplexXEquiv fS MS p).symm
            (cechCochainBaseChangeLinearEquiv S f M p (s ⊗ₜ[R] cechComplexXEquiv f M p c))) =
        (cechComplexXEquiv fS MS (p + 1)).symm (cechCochainBaseChangeLinearEquiv S f M (p + 1)
          (s ⊗ₜ[R] cechComplexXEquiv f M (p + 1) ((((cechComplex f).obj M).d p (p + 1)).hom c)))
      rw [hd₁, hd₂]; congr 1
      exact (LinearMap.congr_fun (cechCochainBaseChangeLinearEquiv_comm_cechDiff S f M p)
        (s ⊗ₜ[R] cechComplexXEquiv f M p c)).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy])

/-- Naturality of `cechComplexBaseChangeObjIso` with respect to morphisms `φ : M ⟶ N` in
`ModuleCat.{u} R`. -/
@[reassoc]
theorem cechComplexBaseChangeObjIso_hom_naturality (S : Type u) [CommRing S] [Algebra R S]
    {J : Type} [Finite J] [LinearOrder J] (f : J → R) {M N : ModuleCat.{u} R} (φ : M ⟶ N) :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex (ComplexShape.up ℕ)).map
        ((cechComplex f).map φ) ≫
      (cechComplexBaseChangeObjIso S f N).hom =
    (cechComplexBaseChangeObjIso S f M).hom ≫
      (cechComplex (algebraMap R S ∘ f)).map (ModuleCat.ofHom (φ.hom.baseChange S)) := by
  ext p : 1
  let fS := algebraMap R S ∘ f
  let MS := ModuleCat.of S (S ⊗[R] M)
  let NS := ModuleCat.of S (S ⊗[R] N)
  change (ModuleCat.extendScalars (algebraMap R S)).map (((cechComplex f).map φ).f p) ≫
      (cechComplexTermBaseChangeIso S f N p).hom =
    (cechComplexTermBaseChangeIso S f M p).hom ≫
      (((cechComplex fS).map (ModuleCat.ofHom (φ.hom.baseChange S))).f p)
  rw [← cancel_epi
    (ModuleCat.extendScalarsAlgebraMapIso (S := S) (((cechComplex f).obj M).X p)).inv]
  dsimp only [cechComplexTermBaseChangeIso, Iso.trans_hom]
  simp only [Category.assoc]
  rw [extendScalars_inv_comp_map_comp_hom_assoc S (((cechComplex f).map φ).f p),
    Iso.inv_hom_id_assoc]
  apply ModuleCat.hom_ext; refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul s c =>
    have hm₁ : cechComplexXEquiv f N p ((((cechComplex f).map φ).f p).hom c) =
        cechCochainMap f φ.hom p (cechComplexXEquiv f M p c) := by rw [cechComplex_map_f]; rfl
    have hm₂ : ∀ x : CechCochain fS (S ⊗[R] M) p,
        (((cechComplex fS).map (ModuleCat.ofHom (φ.hom.baseChange S))).f p).hom
          ((cechComplexXEquiv fS MS p).symm x) =
          (cechComplexXEquiv fS NS p).symm (cechCochainMap fS (φ.hom.baseChange S) p x) :=
      fun x ↦ by rw [cechComplex_map_f]; rfl
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
    change (cechComplexXEquiv fS NS p).symm (cechCochainBaseChangeLinearEquiv S f N p
          (s ⊗ₜ[R] cechComplexXEquiv f N p ((((cechComplex f).map φ).f p).hom c))) =
      (((cechComplex fS).map (ModuleCat.ofHom (φ.hom.baseChange S))).f p).hom
        ((cechComplexXEquiv fS MS p).symm (cechCochainBaseChangeLinearEquiv S f M p
          (s ⊗ₜ[R] cechComplexXEquiv f M p c)))
    rw [hm₁, hm₂]; congr 1
    exact LinearMap.congr_fun (cechCochainBaseChangeLinearEquiv_comm_map S f φ.hom p)
      (s ⊗ₜ[R] cechComplexXEquiv f M p c)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Functorial base change natural isomorphism identifying
`cechComplex f ⋙ (extendScalars (algebraMap R S)).mapHomologicalComplex (ComplexShape.up ℕ)` with
`extendScalars (algebraMap R S) ⋙ cechComplex (algebraMap R S ∘ f)`. -/
noncomputable def cechComplexBaseChangeNatIso (S : Type u) [CommRing S] [Algebra R S]
    {J : Type} [Finite J] [LinearOrder J] (f : J → R) :
    cechComplex f ⋙
        (ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex (ComplexShape.up ℕ) ≅
      ModuleCat.extendScalars (algebraMap R S) ⋙ cechComplex (algebraMap R S ∘ f) :=
  NatIso.ofComponents
    (fun M ↦ cechComplexBaseChangeObjIso S f M ≪≫
      (cechComplex (algebraMap R S ∘ f)).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := S) M).symm)
    (fun {M N} φ ↦ by
      have hmap : ModuleCat.ofHom (φ.hom.baseChange S) ≫
          (ModuleCat.extendScalarsAlgebraMapIso (S := S) N).inv =
        (ModuleCat.extendScalarsAlgebraMapIso (S := S) M).inv ≫
          (ModuleCat.extendScalars (algebraMap R S)).map φ := by
        rw [← cancel_mono (ModuleCat.extendScalarsAlgebraMapIso (S := S) N).hom,
          Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
          extendScalars_inv_comp_map_comp_hom S φ]
      dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.comp_map]
      rw [cechComplexBaseChangeObjIso_hom_naturality_assoc, ← Functor.map_comp, hmap,
        Functor.map_comp, Category.assoc])

/-- Functorial flat base change natural isomorphism for Čech cohomology:
`cechCohomology f i ⋙ extendScalars (algebraMap R S) ≅ extendScalars (algebraMap R S) ⋙
cechCohomology (algebraMap R S ∘ f) i`. -/
noncomputable def cechFlatBaseChangeNatIso (S : Type u) [CommRing S] [Algebra R S]
    [Module.Flat R S] {J : Type} [Finite J] [LinearOrder J] (f : J → R) (i : ℕ) :
    cechCohomology f i ⋙ ModuleCat.extendScalars (algebraMap R S) ≅
      ModuleCat.extendScalars (algebraMap R S) ⋙ cechCohomology (algebraMap R S ∘ f) i := by
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R S)
  have hflat : (algebraMap R S).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have : PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
  have : F.PreservesHomology := inferInstance
  let eHom : F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{u} S) (ComplexShape.up ℕ) i ≅
    HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) i ⋙ F :=
    Functor.isoWhiskerLeft
      (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) i)
      (ShortComplex.homologyFunctorIso F)
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (cechComplex f) eHom.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (cechComplexBaseChangeNatIso S f)
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} S) (ComplexShape.up ℕ) i) ≪≫
    Functor.associator _ _ _

/-- **Flat base change for Čech cohomology.** Over a flat `R`-algebra `S`, `S ⊗[R] Ȟ^i(f; M)` is
canonically `S`-linearly isomorphic to `Ȟ^i(algebraMap R S ∘ f; S ⊗[R] M)`. -/
noncomputable def cechFlatBaseChangeLinearEquiv (S : Type u) [CommRing S] [Algebra R S]
    [Module.Flat R S] {J : Type} [Finite J] [LinearOrder J] (f : J → R) (i : ℕ)
    (M : ModuleCat.{u} R) :
    (S ⊗[R] ((cechCohomology f i).obj M)) ≃ₗ[S]
      ((cechCohomology (algebraMap R S ∘ f) i).obj (ModuleCat.of S (S ⊗[R] M))) :=
  ((ModuleCat.extendScalarsAlgebraMapIso (S := S) ((cechCohomology f i).obj M)).symm ≪≫
    (cechFlatBaseChangeNatIso S f i).app M ≪≫
    (cechCohomology (algebraMap R S ∘ f) i).mapIso
      (ModuleCat.extendScalarsAlgebraMapIso (S := S) M)).toLinearEquiv

end CechBaseChange

/-! ### 3. Flat and faithfully flat base change of local cohomology -/

section LocalCohomologyBaseChange

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- **Functorial flat base change for local cohomology** over Noetherian commutative rings:
`localCohomology I i ⋙ extendScalars (algebraMap R S) ≅ extendScalars (algebraMap R S) ⋙
localCohomology (I.map (algebraMap R S)) i`. -/
noncomputable def flatBaseChangeNatIso (S : Type u) [CommRing S] [IsNoetherianRing S]
    [Algebra R S] [Module.Flat R S] (I : Ideal R) (i : ℕ) :
    localCohomology I i ⋙ ModuleCat.extendScalars (algebraMap R S) ≅
      ModuleCat.extendScalars (algebraMap R S) ⋙ localCohomology (I.map (algebraMap R S)) i := by
  have hex : ∃ (r : ℕ) (f : Fin r → R), Ideal.span (Set.range f) = I :=
    Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  let r := hex.choose
  let f : Fin r → R := hex.choose_spec.choose
  have hf : Ideal.span (Set.range f) = I := hex.choose_spec.choose_spec
  have hfS : Ideal.span (Set.range (algebraMap R S ∘ f)) = I.map (algebraMap R S) := by
    rw [Set.range_comp, ← Ideal.map_span, hf]
  exact Functor.isoWhiskerRight (isoCechOfSpanEq f hf i)
      (ModuleCat.extendScalars (algebraMap R S)) ≪≫
    cechFlatBaseChangeNatIso S f i ≪≫
    Functor.isoWhiskerLeft (ModuleCat.extendScalars (algebraMap R S))
      (isoCechOfSpanEq (algebraMap R S ∘ f) hfS i).symm

/-- **Flat base change for local cohomology.** Over Noetherian commutative rings `R` and `S` with
`S` flat over `R`, `S ⊗[R] H^i_I(M)` is `S`-linearly isomorphic to `H^i_{IS}(S ⊗[R] M)` for every
ideal `I : Ideal R`, degree `i : ℕ`, and `R`-module `M`. -/
noncomputable def flatBaseChangeLinearEquiv (S : Type u) [CommRing S] [IsNoetherianRing S]
    [Algebra R S] [Module.Flat R S] (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R) :
    (S ⊗[R] ((localCohomology I i).obj M)) ≃ₗ[S]
      ((localCohomology (I.map (algebraMap R S)) i).obj (ModuleCat.of S (S ⊗[R] M))) :=
  ((ModuleCat.extendScalarsAlgebraMapIso (S := S) ((localCohomology I i).obj M)).symm ≪≫
    (flatBaseChangeNatIso S I i).app M ≪≫
    (localCohomology (I.map (algebraMap R S)) i).mapIso
      (ModuleCat.extendScalarsAlgebraMapIso (S := S) M)).toLinearEquiv

/-- Specialization of `flatBaseChangeLinearEquiv` to `M = R`:
`S ⊗[R] H^i_I(R) ≃ₗ[S] H^i_{IS}(S)` for any flat Noetherian `R`-algebra `S`. -/
noncomputable def flatBaseChangeSelfLinearEquiv (S : Type u) [CommRing S] [IsNoetherianRing S]
    [Algebra R S] [Module.Flat R S] (I : Ideal R) (i : ℕ) :
    (S ⊗[R] ((localCohomology I i).obj (ModuleCat.of R R))) ≃ₗ[S]
      ((localCohomology (I.map (algebraMap R S)) i).obj (ModuleCat.of S S)) :=
  (flatBaseChangeLinearEquiv S I i (ModuleCat.of R R)).trans
    (((localCohomology (I.map (algebraMap R S)) i).mapIso
      (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso).toLinearEquiv)

/-- Over a faithfully flat Noetherian `R`-algebra `S`, `H^i_{IS}(S ⊗[R] M)` is nontrivial if and
only if `H^i_I(M)` is nontrivial. -/
theorem nontrivial_map_of_faithfullyFlat (S : Type u) [CommRing S] [IsNoetherianRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R) :
    Nontrivial
        ((localCohomology (I.map (algebraMap R S)) i).obj (ModuleCat.of S (S ⊗[R] M))) ↔
      Nontrivial ((localCohomology I i).obj M) :=
  (flatBaseChangeLinearEquiv S I i M).symm.toEquiv.nontrivial_congr.trans
    (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right (R := R) (M := S))

/-- Over a faithfully flat Noetherian `R`-algebra `S`, `H^i_{IS}(S ⊗[R] M)` is a subsingleton if
and only if `H^i_I(M)` is a subsingleton. -/
theorem subsingleton_map_of_faithfullyFlat (S : Type u) [CommRing S] [IsNoetherianRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R) :
    Subsingleton
        ((localCohomology (I.map (algebraMap R S)) i).obj (ModuleCat.of S (S ⊗[R] M))) ↔
      Subsingleton ((localCohomology I i).obj M) :=
  (flatBaseChangeLinearEquiv S I i M).symm.toEquiv.subsingleton_congr.trans
    (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right (R := R) (M := S))

/-- Over a faithfully flat Noetherian `R`-algebra `S`, `H^i_{IS}(S)` is nontrivial if and only if
`H^i_I(R)` is nontrivial. -/
theorem nontrivial_self_map_iff (S : Type u) [CommRing S] [IsNoetherianRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] (I : Ideal R) (i : ℕ) :
    Nontrivial ((localCohomology (I.map (algebraMap R S)) i).obj (ModuleCat.of S S)) ↔
      Nontrivial ((localCohomology I i).obj (ModuleCat.of R R)) :=
  (flatBaseChangeSelfLinearEquiv S I i).symm.toEquiv.nontrivial_congr.trans
    (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right (R := R) (M := S))

/-- Over a faithfully flat Noetherian `R`-algebra `S`, contracting the `S`-annihilator of
`H^i_{IS}(S ⊗[R] M)` along `algebraMap R S` recovers the `R`-annihilator of `H^i_I(M)` for any
`R`-module `M`. -/
theorem comap_annihilator_localCohomology_map (S : Type u) [CommRing S] [IsNoetherianRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R) :
    (Module.annihilator S
        ((localCohomology (I.map (algebraMap R S)) i).obj (ModuleCat.of S (S ⊗[R] M)))).comap
      (algebraMap R S) =
      Module.annihilator R ((localCohomology I i).obj M) := by
  rw [← (flatBaseChangeLinearEquiv S I i M).annihilator_eq,
    Module.FaithfullyFlat.comap_annihilator_tensorProduct]

/-- Over a faithfully flat Noetherian `R`-algebra `S`, contracting the `S`-annihilator of
`H^i_{IS}(S)` along `algebraMap R S` recovers the `R`-annihilator of `H^i_I(R)`. -/
theorem comap_annihilator_localCohomology_self (S : Type u) [CommRing S] [IsNoetherianRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (I : Ideal R) (i : ℕ) :
    (Module.annihilator S
        ((localCohomology (I.map (algebraMap R S)) i).obj (ModuleCat.of S S))).comap
      (algebraMap R S) =
      Module.annihilator R ((localCohomology I i).obj (ModuleCat.of R R)) := by
  rw [← (flatBaseChangeSelfLinearEquiv S I i).annihilator_eq,
    Module.FaithfullyFlat.comap_annihilator_tensorProduct]

/-- If `S` is a faithfully flat Noetherian `R`-algebra and `H^i_{IS}(S)` has trivial
`S`-annihilator, then `H^i_I(R)` has trivial `R`-annihilator. -/
theorem annihilator_self_eq_bot_of_map {S : Type u} [CommRing S] [IsNoetherianRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] {I : Ideal R} {i : ℕ}
    (h : Module.annihilator S
      ((localCohomology (I.map (algebraMap R S)) i).obj (ModuleCat.of S S)) = ⊥) :
    Module.annihilator R ((localCohomology I i).obj (ModuleCat.of R R)) = ⊥ :=
  Module.FaithfullyFlat.annihilator_eq_bot_of_tensorProduct
    ((flatBaseChangeSelfLinearEquiv S I i).annihilator_eq.trans h)

end LocalCohomologyBaseChange

/-! ### 4. Ring-equivalence invariance of local cohomology -/

section RingEquivTransport

variable {A B : Type u} [CommRing A] [IsNoetherianRing A] [CommRing B]

private noncomputable def selfToRestrictTensorLinearEquiv (e : A ≃+* B) (N : Type u)
    [AddCommGroup N] [Module A N] :
    let _ : Algebra A B := e.toRingHom.toAlgebra
    N ≃ₗ[A] (ModuleCat.restrictScalars e.toRingHom).obj (ModuleCat.of B (B ⊗[A] N)) := by
  let _ : Algebra A B := e.toRingHom.toAlgebra
  have halg : algebraMap A B = e.toRingHom := rfl
  let invBil : B →ₗ[A] N →ₗ[A] N :=
    { toFun := fun b ↦
        { toFun := fun n ↦ e.symm b • n
          map_add' := fun n₁ n₂ ↦ smul_add _ n₁ n₂
          map_smul' := fun r n ↦ smul_comm _ _ _ }
      map_add' := fun b₁ b₂ ↦ LinearMap.ext fun n ↦ by simp [map_add, add_smul]
      map_smul' := fun a b ↦ LinearMap.ext fun n ↦ by
        change e.symm (e a * b) • n = a • (e.symm b • n)
        rw [map_mul, e.symm_apply_apply, mul_smul] }
  let invL : (B ⊗[A] N) →ₗ[A] N := TensorProduct.lift invBil
  exact
    { toFun := fun n ↦ ((1 : B) ⊗ₜ[A] n : B ⊗[A] N)
      map_add' := fun n₁ n₂ ↦ TensorProduct.tmul_add 1 n₁ n₂
      map_smul' := fun a n ↦ by
        change ((1 : B) ⊗ₜ[A] (a • n) : B ⊗[A] N) = e a • ((1 : B) ⊗ₜ[A] n : B ⊗[A] N)
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, halg, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      invFun := fun z ↦ invL z
      left_inv := fun n ↦ by simp [invL, invBil]
      right_inv := fun z ↦ by
        change ((1 : B) ⊗ₜ[A] invL z : B ⊗[A] N) = z
        induction z using TensorProduct.inductionOn with
        | tmul b n =>
          simp only [invL, invBil, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
            ← TensorProduct.smul_tmul, Algebra.smul_def, halg, RingEquiv.toRingHom_eq_coe,
            RingHom.coe_coe, e.apply_symm_apply, mul_one]
        | add x y hx hy =>
          rw [map_add, TensorProduct.tmul_add, hx, hy] }

/-- **Ring-equivalence invariance of `H^i_I(A)`.** Any ring isomorphism `e : A ≃+* B` from a
Noetherian commutative ring `A` induces an `A`-linear isomorphism from `H^i_I(A)` to the scalar
restriction along `e` of `H^i_{I.map e}(B)`. -/
noncomputable def ringEquivSelfLinearEquiv (e : A ≃+* B) (I : Ideal A) (i : ℕ) :
    ((localCohomology I i).obj (ModuleCat.of A A)) ≃ₗ[A]
      (ModuleCat.restrictScalars e.toRingHom).obj
        ((localCohomology (I.map e.toRingHom) i).obj (ModuleCat.of B B)) := by
  let _ : Algebra A B := e.toRingHom.toAlgebra
  have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv A e
  have : Module.FaithfullyFlat A B :=
    (RingHom.faithfullyFlat_algebraMap_iff (R := A) (S := B)).mp
      (RingHom.FaithfullyFlat.of_bijective e.bijective)
  exact (selfToRestrictTensorLinearEquiv e ((localCohomology I i).obj (ModuleCat.of A A))).trans
    (((ModuleCat.restrictScalars e.toRingHom).mapIso
      (flatBaseChangeSelfLinearEquiv B I i).toModuleIso).toLinearEquiv)

/-- Ring-equivalence invariance comparing `H^i_{J.comap e}(A)` and the scalar restriction along `e`
of `H^i_J(B)` for an ideal `J : Ideal B`. -/
noncomputable def ringEquivComapSelfLinearEquiv (e : A ≃+* B) (J : Ideal B) (i : ℕ) :
    ((localCohomology (J.comap e.toRingHom) i).obj (ModuleCat.of A A)) ≃ₗ[A]
      (ModuleCat.restrictScalars e.toRingHom).obj
        ((localCohomology J i).obj (ModuleCat.of B B)) :=
  have hmap : (J.comap e.toRingHom).map e.toRingHom = J :=
    Ideal.map_comap_of_surjective e.toRingHom e.surjective J
  let eqIso := eqToIso (congrArg (fun K ↦ (localCohomology K i).obj (ModuleCat.of B B)) hmap)
  (ringEquivSelfLinearEquiv e (J.comap e.toRingHom) i).trans
    (((ModuleCat.restrictScalars e.toRingHom).mapIso eqIso).toLinearEquiv)

/-- Along a ring isomorphism `e : A ≃+* B`, `H^i_{I.map e}(B)` is nontrivial iff `H^i_I(A)` is
nontrivial. -/
theorem nontrivial_map_self_iff_of_ringEquiv (e : A ≃+* B) (I : Ideal A) (i : ℕ) :
    Nontrivial ((localCohomology (I.map e.toRingHom) i).obj (ModuleCat.of B B)) ↔
      Nontrivial ((localCohomology I i).obj (ModuleCat.of A A)) :=
  (ringEquivSelfLinearEquiv e I i).symm.toEquiv.nontrivial_congr

/-- Along a ring isomorphism `e : A ≃+* B`, `H^i_{J.comap e}(A)` is nontrivial iff `H^i_J(B)` is
nontrivial. -/
theorem nontrivial_self_iff_of_ringEquiv (e : A ≃+* B) (J : Ideal B) (i : ℕ) :
    Nontrivial ((localCohomology (J.comap e.toRingHom) i).obj (ModuleCat.of A A)) ↔
      Nontrivial ((localCohomology J i).obj (ModuleCat.of B B)) :=
  (ringEquivComapSelfLinearEquiv e J i).toEquiv.nontrivial_congr

/-- Along a ring isomorphism `e : A ≃+* B`, contracting the `B`-annihilator of `H^i_{I.map e}(B)`
along `e` recovers the `A`-annihilator of `H^i_I(A)`. -/
theorem comap_annihilator_map_self_of_ringEquiv (e : A ≃+* B) (I : Ideal A) (i : ℕ) :
    (Module.annihilator B
        ((localCohomology (I.map e.toRingHom) i).obj (ModuleCat.of B B))).comap e.toRingHom =
      Module.annihilator A ((localCohomology I i).obj (ModuleCat.of A A)) := by
  let _ : Algebra A B := e.toRingHom.toAlgebra
  have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv A e
  have : Module.FaithfullyFlat A B :=
    (RingHom.faithfullyFlat_algebraMap_iff (R := A) (S := B)).mp
      (RingHom.FaithfullyFlat.of_bijective e.bijective)
  exact comap_annihilator_localCohomology_self B I i

/-- Along a ring isomorphism `e : A ≃+* B`, `H^i_I(A)` has trivial `A`-annihilator iff
`H^i_{I.map e}(B)` has trivial `B`-annihilator. -/
theorem annihilator_map_self_eq_bot_iff_of_ringEquiv (e : A ≃+* B) (I : Ideal A) (i : ℕ) :
    Module.annihilator A ((localCohomology I i).obj (ModuleCat.of A A)) = ⊥ ↔
      Module.annihilator B
        ((localCohomology (I.map e.toRingHom) i).obj (ModuleCat.of B B)) = ⊥ := by
  refine ⟨fun hA ↦ eq_bot_iff.mpr fun b hb ↦ ?_, fun hB ↦ eq_bot_iff.mpr fun a ha ↦ ?_⟩
  · have ha : e.symm b ∈ Module.annihilator A ((localCohomology I i).obj (ModuleCat.of A A)) := by
      rw [← comap_annihilator_map_self_of_ringEquiv e I i, Ideal.mem_comap,
        RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e.apply_symm_apply]; exact hb
    rw [hA, Submodule.mem_bot] at ha; rw [Submodule.mem_bot]
    exact e.symm.injective (ha.trans (map_zero _).symm)
  · rw [← comap_annihilator_map_self_of_ringEquiv e I i, hB] at ha
    rw [Ideal.mem_comap] at ha; rw [Submodule.mem_bot] at ha ⊢
    exact e.injective (ha.trans (map_zero _).symm)

/-- Along a ring isomorphism `e : A ≃+* B`, `H^i_{J.comap e}(A)` has trivial `A`-annihilator iff
`H^i_J(B)` has trivial `B`-annihilator for any ideal `J : Ideal B`. -/
theorem annihilator_self_eq_bot_iff_of_ringEquiv (e : A ≃+* B) (J : Ideal B) (i : ℕ) :
    Module.annihilator A ((localCohomology (J.comap e.toRingHom) i).obj (ModuleCat.of A A)) = ⊥ ↔
      Module.annihilator B ((localCohomology J i).obj (ModuleCat.of B B)) = ⊥ := by
  have hmap : (J.comap e.toRingHom).map e.toRingHom = J :=
    Ideal.map_comap_of_surjective e.toRingHom e.surjective J
  conv_rhs => rw [← hmap]
  exact annihilator_map_self_eq_bot_iff_of_ringEquiv e (J.comap e.toRingHom) i

end RingEquivTransport

/-! ### 5. Arithmetic witnesses on `H^1_{(2)}(ℤ)` -/

section ArithmeticWitnesses

private lemma exists_pow_mul_eq_of_mem_annihilator_principalOne {R : Type u} [CommRing R]
    {f : R} (hf : IsSMulRegular R f) {n : R}
    (hn : n ∈ Module.annihilator R ((localCohomology (Ideal.span {f}) 1).obj (ModuleCat.of R R)))
    (k : ℕ) :
    ∃ (r : ℕ) (m : R), f ^ r * (f ^ k * m) = f ^ r * n := by
  let e := principalOneEquivCokerAwayOfIsSMulRegular hf (ModuleCat.of R R)
  let s : Submonoid.powers f := ⟨f ^ k, ⟨k, rfl⟩⟩
  let q := Submodule.Quotient.mk
    (p := LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers f) (ModuleCat.of R R)))
    (LocalizedModule.mk (1 : ModuleCat.of R R) s)
  have h1 := congrArg e (Module.mem_annihilator.mp hn (e.symm q))
  rw [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, map_zero, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero, LocalizedModule.smul'_mk] at h1
  obtain ⟨m, hm⟩ := h1; obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp hm; obtain ⟨r, hr⟩ := u.property
  have hu' : (u : R) * ((s : R) * m) = (u : R) * (1 * (n • (1 : R))) := by
    simpa [Submonoid.smul_def, smul_eq_mul] using hu
  exact ⟨r, m, by simpa [s, ← hr, smul_eq_mul] using hu'⟩

/-- The `ℤ`-annihilator of `H^1_{(2)}(ℤ) ≃ₗ[ℤ] ℤ[1/2] / ℤ` is `⊥` (despite every element being
`2`-power torsion). -/
theorem annihilator_one_span_two_int :
    Module.annihilator ℤ ((localCohomology (Ideal.span {(2 : ℤ)}) 1).obj (ModuleCat.of ℤ ℤ)) =
      ⊥ := by
  rw [eq_bot_iff]; intro n hn; rw [Submodule.mem_bot]; by_contra hn0
  let k : ℕ := n.natAbs + 1
  have hreg : IsSMulRegular ℤ (2 : ℤ) := fun _ _ h ↦ mul_left_cancel₀ (by decide) h
  obtain ⟨r, m, heq⟩ := exists_pow_mul_eq_of_mem_annihilator_principalOne hreg hn k
  have hmul : (2 : ℤ) ^ k * m = n := mul_left_cancel₀ (pow_ne_zero r (by decide)) heq
  have hdvd : (2 : ℕ) ^ k ∣ n.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr (⟨m, hmul.symm⟩ : ((2 : ℤ) ^ k) ∣ n)
  have hle : (2 : ℕ) ^ k ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) hdvd
  have hlt : n.natAbs < 2 ^ k :=
    lt_of_lt_of_le (Nat.lt_succ_self n.natAbs) (Nat.le_of_lt Nat.lt_two_pow_self)
  omega

/-- Flat (non-faithfully-flat) base change witness along `ℤ → ℚ`: although `H^1_{(2)}(ℤ)` is
nontrivial, `ℚ ⊗[ℤ] H^1_{(2)}(ℤ) ≃ₗ[ℚ] H^1_{(2)ℚ}(ℚ)` vanishes because `2` becomes a unit in `ℚ`.
-/
theorem subsingleton_rat_tensor_one_span_two_int :
    Subsingleton (ℚ ⊗[ℤ] ((localCohomology (Ideal.span {(2 : ℤ)}) 1).obj (ModuleCat.of ℤ ℤ))) := by
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  let e := flatBaseChangeSelfLinearEquiv (R := ℤ) ℚ (Ideal.span {(2 : ℤ)}) 1
  refine e.toEquiv.subsingleton_congr.mpr ?_
  have htop : (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ ℚ) = ⊤ := by
    rw [Ideal.map_span, Set.image_singleton, map_ofNat (algebraMap ℤ ℚ) 2,
      Ideal.span_singleton_eq_top]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hspan1 : Ideal.span (Set.range (![(1 : ℚ)] : Fin 1 → ℚ)) = ⊤ := eq_top_iff.mpr fun q _ ↦ by
    simp
  rw [htop, ← ModuleCat.isZero_iff_subsingleton]
  exact (isZero_cechCohomology_of_isUnit (f := (![(1 : ℚ)] : Fin 1 → ℚ)) (j₀ := 0) isUnit_one
    (ModuleCat.of ℚ ℚ) 1).of_iso
      ((isoCechOfSpanEq (![(1 : ℚ)] : Fin 1 → ℚ) hspan1 1).app (ModuleCat.of ℚ ℚ))

/-- Faithfully flat base change witness along `ℤ → ℤ[X]`: `H^1_{(2)ℤ[X]}(ℤ[X])` is nontrivial. -/
theorem nontrivial_one_map_span_two_polynomial_int :
    Nontrivial ((localCohomology ((Ideal.span {(2 : ℤ)}).map (algebraMap ℤ (Polynomial ℤ))) 1).obj
      (ModuleCat.of (Polynomial ℤ) (Polynomial ℤ))) :=
  (nontrivial_self_map_iff (Polynomial ℤ) (Ideal.span {(2 : ℤ)}) 1).mpr nontrivial_one_span_two_int

/-- Adic completion witness along `ℤ → AdicCompletion (Ideal.span {2}) ℤ`: `H^1_{(2)ℤ₂}(ℤ₂)` is
nontrivial. -/
theorem nontrivial_one_map_span_two_adicCompletion_int :
    Nontrivial ((localCohomology
        ((Ideal.span {(2 : ℤ)}).map (algebraMap ℤ (AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ))) 1).obj
      (ModuleCat.of (AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ)
        (AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ))) := by
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let Z2 := AdicCompletion I ℤ
  have hmap : I.map (algebraMap ℤ Z2) = Ideal.span {(2 : Z2)} := by simp [I, Ideal.map_span]
  change Nontrivial ((localCohomology (I.map (algebraMap ℤ Z2)) 1).obj (ModuleCat.of Z2 Z2))
  rw [hmap]
  refine (principalOneEquivCokerAwayOfIsNoetherianRing (2 : Z2)
    (ModuleCat.of Z2 Z2)).toEquiv.nontrivial_congr.mpr ?_
  let s2 : Submonoid.powers (2 : Z2) := ⟨(2 : Z2), ⟨1, pow_one _⟩⟩
  refine ⟨0, Submodule.Quotient.mk (LocalizedModule.mk (1 : ModuleCat.of Z2 Z2) s2), fun h0 ↦ ?_⟩
  have hmem : LocalizedModule.mk (1 : ModuleCat.of Z2 Z2) s2 ∈
      LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers (2 : Z2))
        (ModuleCat.of Z2 Z2)) := by rwa [eq_comm, Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨x, hx⟩ := hmem; obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp hx; obtain ⟨k, hk⟩ :=
      u.property
  have hZ2 : (2 : Z2) ^ k * ((2 : Z2) * x) = (2 : Z2) ^ k := by
    have hu' : (u : Z2) * ((2 : Z2) * x) = (u : Z2) * 1 := by
      simpa [s2, Submonoid.smul_def, smul_eq_mul] using hu
    rwa [← hk, mul_one] at hu'
  let π := AdicCompletion.evalₐ I (k + 1)
  have hquot : π ((2 : Z2) ^ k * ((2 : Z2) * x)) = π ((2 : Z2) ^ k) := congrArg π hZ2
  have hπ2 : π (2 : Z2) = Ideal.Quotient.mk (I ^ (k + 1)) (2 : ℤ) := by
    change π (algebraMap ℤ Z2 2) = _; rw [AlgHom.commutes]; rfl
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (π x)
  rw [map_mul, map_pow, map_mul, hπ2, ← hz, ← map_pow, ← map_mul, ← map_mul] at hquot
  have hsub : (2 : ℤ) ^ k * (2 * z) - (2 : ℤ) ^ k ∈ Ideal.span {((2 : ℤ) ^ (k + 1))} := by
    simpa [I, Ideal.span_singleton_pow] using Ideal.Quotient.eq.mp hquot
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hsub
  have hcancel : (2 : ℤ) ^ k * (2 * z - 1 - 2 * q) = 0 :=
    calc (2 : ℤ) ^ k * (2 * z - 1 - 2 * q)
        = ((2 : ℤ) ^ k * (2 * z) - (2 : ℤ) ^ k) - (2 : ℤ) ^ (k + 1) * q := by rw [pow_succ]; ring
      _ = 0 := sub_eq_zero.mpr hq
  have hz_eq : 2 * z - 1 - 2 * q = 0 :=
    (mul_eq_zero.mp hcancel).resolve_left (pow_ne_zero k (by decide))
  omega

/-- Flat base change witness along `2`-adic completion `ℤ → AdicCompletion (Ideal.span {2}) ℤ`:
`ℤ₂ ⊗[ℤ] H^1_{(2)}(ℤ)` is nontrivial via `flatBaseChangeSelfLinearEquiv`. -/
theorem nontrivial_adicCompletion_tensor_one_span_two_int :
    Nontrivial (AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ ⊗[ℤ]
      ((localCohomology (Ideal.span {(2 : ℤ)}) 1).obj (ModuleCat.of ℤ ℤ))) :=
  (flatBaseChangeSelfLinearEquiv (AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ)
    (Ideal.span {(2 : ℤ)}) 1).symm.toEquiv.nontrivial_congr.mp
    nontrivial_one_map_span_two_adicCompletion_int

end ArithmeticWitnesses

end localCohomology
