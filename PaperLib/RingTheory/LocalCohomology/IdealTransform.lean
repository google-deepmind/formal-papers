module

public import PaperLib.RingTheory.LocalCohomology.RightDerived
public import Mathlib.Algebra.Module.LocalizedModule.Away

/-!
# The Ideal Transform Functor
Develops the ideal transform functor `D_J(M) = lim_{n ∈ ℕ} Hom_R(J^n, M)` over an arbitrary
commutative ring `R` and ideal `J : Ideal R`: direct-limit API, functoriality and left exactness
(`PreservesFiniteLimits`), the canonical map `τ_M : M → D_J(M)` and natural exact sequence
`0 → Γ_J(M) → M → D_J(M) → H^1_J(M) → 0`, the localization isomorphism `M_x ≃ₗ[R] (D_J(M))_x` for
`x ∈ J`, the principal nonzerodivisor equivalence `D_{(x)}(M) ≃ₗ[R] M_x`, and `ℤ`-witnesses.

## Main declarations
- `Ideal.idealTransform`, `Ideal.idealTransform.of`, `Ideal.idealTransform.of_comp_inclusion`,
  `Ideal.idealTransform.exists_of`, `Ideal.idealTransform.of_eq_zero_iff`,
  `Ideal.idealTransform.of_eq_of_iff`, `Ideal.idealTransform.induction_on`,
  `Ideal.idealTransform.lift`, `Ideal.idealTransform.hom_ext`
- `Ideal.idealTransform.map`, `Ideal.idealTransform.map_injective`,
  `Ideal.idealTransform.exact_map`, `Ideal.idealTransformFunctor`,
  `Ideal.instAdditiveIdealTransformFunctor`, `Ideal.instLinearIdealTransformFunctor`,
  `Ideal.instPreservesFiniteLimitsIdealTransformFunctor`
- `Ideal.idealTransform.toIdealTransform`, `Ideal.idealTransform.ker_toIdealTransform`,
  `Ideal.idealTransform.surjective_toIdealTransform_of_injective`,
  `Ideal.idealTransform.toLocalCohomologyOne`, `Ideal.idealTransform.toLocalCohomologyOne_eq_δ`,
  `Ideal.idealTransform.toLocalCohomologyOne_naturality`,
  `Ideal.idealTransform.toLocalCohomologyOneNatTrans`,
  `Ideal.idealTransform.toLocalCohomologyOne_surjective`,
  `Ideal.idealTransform.ker_toLocalCohomologyOne`,
  `Ideal.idealTransform.exact_toIdealTransform_toLocalCohomologyOne`,
  `Ideal.idealTransform.cokerToIdealTransformEquivLocalCohomologyOne`,
  `Ideal.idealTransform.toIdealTransform_bijective_iff`
- `Ideal.idealTransform.smul_pow_of_eq_toIdealTransform`,
  `Ideal.idealTransform.localizedToIdealTransform_bijective`,
  `Ideal.idealTransform.localizedEquivLocalizedIdealTransform`,
  `Ideal.idealTransform.isLocalizedModule_away_span_singleton`,
  `Ideal.idealTransform.spanSingletonEquivLocalizedAway`
- `Ideal.idealTransform.spanTwoIntEquivLocalized`, `Ideal.idealTransform.nontrivial_span_two_int`,
  `Ideal.idealTransform.injective_toIdealTransform_span_two_int`,
  `Ideal.idealTransform.not_surjective_toIdealTransform_span_two_int`,
  `Ideal.idealTransform.subsingleton_span_two_quotient_four_int`

## References

* Peter Schenzel, *A note on Deligne's formula*, arXiv:2406.18185 (2024) (source licensed under
  CC BY 4.0).
-/

public section

universe u v w
open CategoryTheory Limits

namespace Ideal

section Definition
variable {R : Type u} [CommRing R]

/-- The `J`-transform (ideal transform) `D_J(M) = lim_{n ∈ ℕ} Hom_R(J^n, M)` of an `R`-module `M`
with respect to an ideal `J : Ideal R`, formed as the direct limit along ideal-power inclusions
`J^m ≤ J^n` (`n ≤ m`). -/
@[expose] noncomputable def idealTransform (J : Ideal R) (M : Type v) [AddCommGroup M]
    [Module R M] : Type max u v :=
  Module.DirectLimit (fun n : ℕ ↦ (J ^ n : Ideal R) →ₗ[R] M)
    (fun _ _ h ↦ LinearMap.lcomp R M (Submodule.inclusion (Ideal.pow_le_pow_right h)))

/-- Equational unfolding of `Ideal.idealTransform` as a `Module.DirectLimit`. -/
theorem idealTransform_def (J : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] :
    J.idealTransform M = Module.DirectLimit (fun n : ℕ ↦ (J ^ n : Ideal R) →ₗ[R] M)
      (fun _ _ h ↦ LinearMap.lcomp R M (Submodule.inclusion (Ideal.pow_le_pow_right h))) := rfl

/-- The `AddCommGroup` structure on `J.idealTransform M` inherited from `Module.DirectLimit`. -/
noncomputable instance instAddCommGroupIdealTransform (J : Ideal R) (M : Type v)
    [AddCommGroup M] [Module R M] : AddCommGroup (J.idealTransform M) :=
  inferInstanceAs <| AddCommGroup <| Module.DirectLimit
    (fun n : ℕ ↦ (J ^ n : Ideal R) →ₗ[R] M)
    (fun _ _ h ↦ LinearMap.lcomp R M (Submodule.inclusion (Ideal.pow_le_pow_right h)))

/-- The `R`-module structure on `J.idealTransform M` inherited from `Module.DirectLimit`. -/
noncomputable instance instModuleIdealTransform (J : Ideal R) (M : Type v)
    [AddCommGroup M] [Module R M] : Module R (J.idealTransform M) :=
  inferInstanceAs <| Module R <| Module.DirectLimit
    (fun n : ℕ ↦ (J ^ n : Ideal R) →ₗ[R] M)
    (fun _ _ h ↦ LinearMap.lcomp R M (Submodule.inclusion (Ideal.pow_le_pow_right h)))
end Definition

namespace idealTransform

section DirectLimitAPI
variable {R : Type u} [CommRing R] (J : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]

private instance directedSystem :
    DirectedSystem (fun n : ℕ ↦ (J ^ n : Ideal R) →ₗ[R] M)
      (fun _ _ h ↦ LinearMap.lcomp R M (Submodule.inclusion (Ideal.pow_le_pow_right h))) where
  map_self _ _ := rfl
  map_map _ _ _ _ _ _ := rfl

/-- Canonical `n`-th stage inclusion `Hom_R(J^n, M) →ₗ[R] D_J(M)` into the ideal transform. -/
@[expose] noncomputable def of (n : ℕ) : ((J ^ n : Ideal R) →ₗ[R] M) →ₗ[R] J.idealTransform M :=
  Module.DirectLimit.of R ℕ (fun k : ℕ ↦ (J ^ k : Ideal R) →ₗ[R] M)
    (fun _ _ h ↦ LinearMap.lcomp R M (Submodule.inclusion (Ideal.pow_le_pow_right h))) n

/-- Equational unfolding of `Ideal.idealTransform.of`. -/
theorem of_def (n : ℕ) :
    of J M n = Module.DirectLimit.of R ℕ (fun k : ℕ ↦ (J ^ k : Ideal R) →ₗ[R] M)
      (fun _ _ h ↦ LinearMap.lcomp R M (Submodule.inclusion (Ideal.pow_le_pow_right h))) n := rfl

/-- Restricting `φ : J^n →ₗ[R] M` along `J^m ≤ J^n` (`n ≤ m`) yields the same element of
`J.idealTransform M`. -/
@[simp] theorem of_comp_inclusion {n m : ℕ} (h : n ≤ m) (φ : (J ^ n : Ideal R) →ₗ[R] M) :
    of J M m (φ.comp (Submodule.inclusion (Ideal.pow_le_pow_right h))) = of J M n φ :=
  Module.DirectLimit.of_f (R := R) (ι := ℕ) (G := fun k : ℕ ↦ (J ^ k : Ideal R) →ₗ[R] M)
    (f := fun _ _ hij ↦ LinearMap.lcomp R M (Submodule.inclusion (Ideal.pow_le_pow_right hij)))
    (hij := h) (x := φ)

/-- Every element of `J.idealTransform M` is represented by some `φ : J^n →ₗ[R] M`. -/
theorem exists_of (z : J.idealTransform M) :
    ∃ (n : ℕ) (φ : (J ^ n : Ideal R) →ₗ[R] M), of J M n φ = z :=
  Module.DirectLimit.exists_of z

/-- Any two elements of `J.idealTransform M` have representatives at a common power `J^n`. -/
theorem exists_of₂ (z w : J.idealTransform M) :
    ∃ (n : ℕ) (φ ψ : (J ^ n : Ideal R) →ₗ[R] M), of J M n φ = z ∧ of J M n ψ = w :=
  Module.DirectLimit.exists_of₂ z w

/-- `of J M n φ = 0` iff `φ` vanishes on `J^m` for some `m ≥ n`. -/
theorem of_eq_zero_iff {n : ℕ} {φ : (J ^ n : Ideal R) →ₗ[R] M} :
    of J M n φ = 0 ↔
      ∃ (m : ℕ) (h : n ≤ m), φ.comp (Submodule.inclusion (Ideal.pow_le_pow_right h)) = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨m, hnm, hm⟩ ↦ ?_⟩
  · have := directedSystem J M; exact Module.DirectLimit.of.zero_exact h0
  · rw [← of_comp_inclusion J M hnm φ, hm, _root_.map_zero]

/-- Two stage representatives `of J M n₁ φ₁` and `of J M n₂ φ₂` coincide in `J.idealTransform M`
iff their restrictions agree on `J^m` for some `m ≥ max n₁ n₂`. -/
theorem of_eq_of_iff {n₁ n₂ : ℕ} {φ₁ : (J ^ n₁ : Ideal R) →ₗ[R] M}
    {φ₂ : (J ^ n₂ : Ideal R) →ₗ[R] M} :
    of J M n₁ φ₁ = of J M n₂ φ₂ ↔
      ∃ (m : ℕ) (h₁ : n₁ ≤ m) (h₂ : n₂ ≤ m),
        φ₁.comp (Submodule.inclusion (Ideal.pow_le_pow_right h₁)) =
          φ₂.comp (Submodule.inclusion (Ideal.pow_le_pow_right h₂)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨m, h₁, h₂, hm⟩ ↦ ?_⟩
  · have := directedSystem J M
    rw [← of_comp_inclusion J M (le_max_left n₁ n₂) φ₁,
      ← of_comp_inclusion J M (le_max_right n₁ n₂) φ₂] at heq
    obtain ⟨m, hkm, hm⟩ := Module.DirectLimit.exists_eq_of_of_eq heq
    exact ⟨m, (le_max_left n₁ n₂).trans hkm, (le_max_right n₁ n₂).trans hkm, hm⟩
  · rw [← of_comp_inclusion J M h₁ φ₁, ← of_comp_inclusion J M h₂ φ₂, hm]

/-- Induction principle for elements of `J.idealTransform M` via stage representatives. -/
@[elab_as_elim] protected theorem induction_on {C : J.idealTransform M → Prop}
    (z : J.idealTransform M) (ih : ∀ (n : ℕ) (φ : (J ^ n : Ideal R) →ₗ[R] M), C (of J M n φ)) :
    C z :=
  Module.DirectLimit.induction_on z ih

/-- Universal property of `J.idealTransform M`: a compatible family of linear maps
`g n : Hom_R(J^n, M) →ₗ[R] P` descends uniquely to `J.idealTransform M →ₗ[R] P`. -/
noncomputable def lift {P : Type w} [AddCommMonoid P] [Module R P]
    (g : ∀ n : ℕ, ((J ^ n : Ideal R) →ₗ[R] M) →ₗ[R] P)
    (hg : ∀ ⦃n m : ℕ⦄ (h : n ≤ m) (φ : (J ^ n : Ideal R) →ₗ[R] M),
      g m (φ.comp (Submodule.inclusion (Ideal.pow_le_pow_right h))) = g n φ) :
    J.idealTransform M →ₗ[R] P :=
  Module.DirectLimit.lift R ℕ (fun k : ℕ ↦ (J ^ k : Ideal R) →ₗ[R] M)
    (fun _ _ h ↦ LinearMap.lcomp R M (Submodule.inclusion (Ideal.pow_le_pow_right h))) g
    (fun _ _ h φ ↦ hg h φ)

/-- Evaluating `lift J M g hg` on a stage representative `of J M n φ` yields `g n φ`. -/
@[simp] theorem lift_of {P : Type w} [AddCommMonoid P] [Module R P]
    (g : ∀ n : ℕ, ((J ^ n : Ideal R) →ₗ[R] M) →ₗ[R] P)
    (hg : ∀ ⦃n m : ℕ⦄ (h : n ≤ m) (φ : (J ^ n : Ideal R) →ₗ[R] M),
      g m (φ.comp (Submodule.inclusion (Ideal.pow_le_pow_right h))) = g n φ)
    (n : ℕ) (φ : (J ^ n : Ideal R) →ₗ[R] M) :
    lift J M g hg (of J M n φ) = g n φ :=
  Module.DirectLimit.lift_of g (fun _ _ h ψ ↦ hg h ψ) φ

/-- Two linear maps out of `J.idealTransform M` agree if they agree after precomposition with every
stage map `of J M n`. -/
@[ext] theorem hom_ext {P : Type w} [AddCommMonoid P] [Module R P]
    {g₁ g₂ : J.idealTransform M →ₗ[R] P}
    (h : ∀ n : ℕ, g₁.comp (of J M n) = g₂.comp (of J M n)) : g₁ = g₂ :=
  Module.DirectLimit.hom_ext h
end DirectLimitAPI

section Functoriality
variable {R : Type u} [CommRing R] (J : Ideal R)

/-- Functorial action of `J.idealTransform` on an `R`-linear map `f : M →ₗ[R] N`, given on stage
representatives by postcomposition `φ ↦ f ∘ₗ φ`. -/
noncomputable def map {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    J.idealTransform M →ₗ[R] J.idealTransform N :=
  lift J M (fun n ↦ (of J N n).comp (LinearMap.llcomp R (J ^ n : Ideal R) M N f))
    (fun _ _ h φ ↦ of_comp_inclusion J N h (f.comp φ))

/-- Action of `Ideal.idealTransform.map` on a stage representative `of J M n φ`. -/
@[simp] theorem map_of {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (n : ℕ) (φ : (J ^ n : Ideal R) →ₗ[R] M) :
    map J f (of J M n φ) = of J N n (f.comp φ) :=
  lift_of J M _ _ n φ

/-- `Ideal.idealTransform.map` preserves the identity linear map. -/
@[simp] theorem map_id (M : Type v) [AddCommGroup M] [Module R M] :
    map J (LinearMap.id (R := R) (M := M)) = LinearMap.id := by
  ext n φ; simp

/-- `Ideal.idealTransform.map` preserves composition of linear maps. -/
@[simp] theorem map_comp {M : Type v} {N : Type w} {P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    map J (g.comp f) = (map J g).comp (map J f) := by
  ext n φ; simp [LinearMap.comp_assoc]

/-- `Ideal.idealTransform.map` sends the zero linear map to zero. -/
@[simp] theorem map_zero {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] : map J (0 : M →ₗ[R] N) = 0 := by
  ext n φ; simp

/-- `Ideal.idealTransform.map` is additive in the linear map. -/
@[simp] theorem map_add {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f g : M →ₗ[R] N) : map J (f + g) = map J f + map J g := by
  ext n φ; simp [LinearMap.add_comp]

/-- `Ideal.idealTransform.map` is `R`-homogeneous in the linear map. -/
@[simp] theorem map_smul {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (r : R) (f : M →ₗ[R] N) : map J (r • f) = r • map J f := by
  ext n φ; simp [LinearMap.smul_comp]

/-- `Ideal.idealTransform.map` preserves injectivity. -/
theorem map_injective {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} (hf : Function.Injective f) :
    Function.Injective (map J f) := by
  rw [injective_iff_map_eq_zero]; intro z hz
  obtain ⟨n, φ, rfl⟩ := exists_of J M z
  rw [map_of, of_eq_zero_iff] at hz; obtain ⟨m, hnm, hm⟩ := hz
  rw [of_eq_zero_iff]
  refine ⟨m, hnm, LinearMap.ext fun x ↦ hf ?_⟩
  have hx := LinearMap.congr_fun hm x
  rw [LinearMap.zero_apply, _root_.map_zero]; exact hx

/-- **Left exactness of `Ideal.idealTransform.map`.** If `f` is injective and `f, g` is exact at
`M₂`, then `map J f, map J g` is exact at `J.idealTransform M₂`. -/
theorem exact_map {M₁ : Type v} {M₂ : Type w} {M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hf : Function.Injective f) (hfg : Function.Exact f g) :
    Function.Exact (map J f) (map J g) := by
  intro z; refine ⟨fun hz ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · obtain ⟨n, φ, rfl⟩ := exists_of J M₂ z
    rw [map_of, of_eq_zero_iff] at hz; obtain ⟨m, hnm, hm⟩ := hz
    let φm : (J ^ m : Ideal R) →ₗ[R] M₂ :=
      φ.comp (Submodule.inclusion (Ideal.pow_le_pow_right hnm))
    have hmem : ∀ x : (J ^ m : Ideal R), φm x ∈ LinearMap.range f := fun x ↦
      (hfg (φm x)).mp (LinearMap.congr_fun hm x)
    let e : M₁ ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf
    let ψ : (J ^ m : Ideal R) →ₗ[R] M₁ := e.symm.toLinearMap.comp (φm.codRestrict _ hmem)
    refine ⟨of J M₁ m ψ, ?_⟩
    rw [map_of, ← of_comp_inclusion J M₂ hnm φ]; congr 1; ext x
    exact congrArg Subtype.val (e.apply_symm_apply ⟨φm x, hmem x⟩)
  · subst hw; obtain ⟨n, ψ, rfl⟩ := exists_of J M₁ w
    rw [map_of, map_of]
    have hgf : g.comp (f.comp ψ) = 0 := LinearMap.ext fun x ↦ hfg.apply_apply_eq_zero (ψ x)
    rw [hgf, _root_.map_zero]
end Functoriality

end idealTransform

section CategoricalFunctor
variable {R : Type u} [CommRing R] (J : Ideal R)

/-- The covariant ideal-transform endofunctor `M ↦ D_J(M)` on `ModuleCat.{u} R`. -/
@[expose] noncomputable def idealTransformFunctor : ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (J.idealTransform M)
  map f := ModuleCat.ofHom (idealTransform.map J f.hom)
  map_id M := ModuleCat.hom_ext (idealTransform.map_id J M)
  map_comp f g := ModuleCat.hom_ext (idealTransform.map_comp J g.hom f.hom)

/-- Equational unfolding of `Ideal.idealTransformFunctor`. -/
theorem idealTransformFunctor_def :
    J.idealTransformFunctor =
      { obj := fun M ↦ ModuleCat.of R (J.idealTransform M)
        map := fun f ↦ ModuleCat.ofHom (idealTransform.map J f.hom)
        map_id := fun M ↦ ModuleCat.hom_ext (idealTransform.map_id J M)
        map_comp := fun f g ↦ ModuleCat.hom_ext (idealTransform.map_comp J g.hom f.hom) } := rfl

/-- Object evaluation of `Ideal.idealTransformFunctor`. -/
theorem idealTransformFunctor_obj (M : ModuleCat.{u} R) :
    J.idealTransformFunctor.obj M = ModuleCat.of R (J.idealTransform M) := rfl

/-- Morphism evaluation of `Ideal.idealTransformFunctor`. -/
theorem idealTransformFunctor_map {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    J.idealTransformFunctor.map f = ModuleCat.ofHom (idealTransform.map J f.hom) := rfl

/-- Pointwise evaluation of `J.idealTransformFunctor.map f`. -/
@[simp] theorem idealTransformFunctor_map_apply {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (z : J.idealTransform M) : (J.idealTransformFunctor.map f) z = idealTransform.map J f.hom z :=
  rfl

/-- `Ideal.idealTransformFunctor` is an additive endofunctor on `ModuleCat.{u} R`. -/
instance instAdditiveIdealTransformFunctor : J.idealTransformFunctor.Additive where
  map_add {_ _} f g := ModuleCat.hom_ext (idealTransform.map_add J f.hom g.hom)

/-- `Ideal.idealTransformFunctor` is an `R`-linear endofunctor on `ModuleCat.{u} R`. -/
instance instLinearIdealTransformFunctor : J.idealTransformFunctor.Linear R where
  map_smul {_ _} f r := ModuleCat.hom_ext (idealTransform.map_smul J r f.hom)

/-- `Ideal.idealTransformFunctor` preserves all finite limits on `ModuleCat.{u} R`. -/
noncomputable instance instPreservesFiniteLimitsIdealTransformFunctor :
    PreservesFiniteLimits J.idealTransformFunctor := by
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono J.idealTransformFunctor).mpr
    fun S hS ↦ ?_
  have hf : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
  have hfg : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
  exact ⟨(ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      (S.map J.idealTransformFunctor)).mpr (idealTransform.exact_map J hf hfg),
    (ModuleCat.mono_iff_injective _).mpr (idealTransform.map_injective J hf)⟩
end CategoricalFunctor

namespace idealTransform

section CanonicalMap
variable {R : Type u} [CommRing R] (J : Ideal R)

/-- Canonical `R`-linear homomorphism `τ_M : M →ₗ[R] D_J(M)` sending `m` to the stage-`0` class of
`r ↦ (r : R) • m` on `J^0 = ⊤`. -/
@[expose] noncomputable def toIdealTransform (M : Type v) [AddCommGroup M] [Module R M] :
    M →ₗ[R] J.idealTransform M where
  toFun m := of J M 0 ((LinearMap.toSpanSingleton R M m).comp (J ^ 0).subtype)
  map_add' m₁ m₂ := by
    rw [← _root_.map_add]; congr 1; ext r
    exact smul_add (r : R) m₁ m₂
  map_smul' a m := by
    rw [RingHom.id_apply, ← _root_.map_smul]; congr 1; ext r
    exact smul_comm (r : R) a m

/-- Pointwise definition of `Ideal.idealTransform.toIdealTransform`. -/
theorem toIdealTransform_apply (M : Type v) [AddCommGroup M] [Module R M] (m : M) :
    toIdealTransform J M m =
      of J M 0 ((LinearMap.toSpanSingleton R M m).comp (J ^ 0).subtype) := rfl

/-- At any stage `n : ℕ`, `toIdealTransform J M m` is represented by `r ↦ (r : R) • m` on `J^n`. -/
theorem toIdealTransform_eq_of (M : Type v) [AddCommGroup M] [Module R M] (n : ℕ) (m : M) :
    toIdealTransform J M m =
      of J M n ((LinearMap.toSpanSingleton R M m).comp (J ^ n).subtype) := by
  rw [toIdealTransform_apply, ← of_comp_inclusion J M (Nat.zero_le n)]; rfl

/-- Naturality of `toIdealTransform` as a composition of linear maps. -/
theorem map_comp_toIdealTransform {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    (map J f).comp (toIdealTransform J M) = (toIdealTransform J N).comp f := by
  ext m
  change map J f (of J M 0 ((LinearMap.toSpanSingleton R M m).comp (J ^ 0).subtype)) =
    of J N 0 ((LinearMap.toSpanSingleton R N (f m)).comp (J ^ 0).subtype)
  rw [map_of]; congr 1; ext r; exact _root_.map_smul f (r : R) m

/-- Pointwise naturality of `toIdealTransform`. -/
@[simp] theorem map_toIdealTransform {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (m : M) :
    map J f (toIdealTransform J M m) = toIdealTransform J N (f m) :=
  LinearMap.congr_fun (map_comp_toIdealTransform J f) m

/-- Natural transformation `τ : 𝟭 (ModuleCat.{u} R) ⟶ J.idealTransformFunctor`. -/
@[expose] noncomputable def toIdealTransformNatTrans :
    𝟭 (ModuleCat.{u} R) ⟶ J.idealTransformFunctor where
  app M := ModuleCat.ofHom (toIdealTransform J M)
  naturality _ _ f := ModuleCat.hom_ext (map_comp_toIdealTransform J f.hom).symm

/-- Component of `Ideal.idealTransform.toIdealTransformNatTrans` at `M`. -/
@[simp] theorem toIdealTransformNatTrans_app (M : ModuleCat.{u} R) :
    (toIdealTransformNatTrans J).app M = ModuleCat.ofHom (toIdealTransform J M) := rfl

/-- The kernel of `toIdealTransform J M : M →ₗ[R] D_J(M)` is `J.powerTorsion M`. -/
theorem ker_toIdealTransform (M : Type v) [AddCommGroup M] [Module R M] :
    LinearMap.ker (toIdealTransform J M) = J.powerTorsion M := by
  ext m
  rw [LinearMap.mem_ker, toIdealTransform_apply, of_eq_zero_iff, Ideal.mem_powerTorsion_iff]
  refine ⟨fun ⟨n, _, hn⟩ ↦ ⟨n, fun a ha ↦ ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, Nat.zero_le n, ?_⟩⟩
  · simpa only [LinearMap.comp_apply, Submodule.inclusion_apply, Submodule.coe_subtype,
      LinearMap.toSpanSingleton_apply, LinearMap.zero_apply] using LinearMap.congr_fun hn ⟨a, ha⟩
  · ext ⟨a, ha⟩
    simpa only [LinearMap.comp_apply, Submodule.inclusion_apply, Submodule.coe_subtype,
      LinearMap.toSpanSingleton_apply, LinearMap.zero_apply] using hn a ha

/-- An element `m : M` maps to `0` under `toIdealTransform J M` iff `m ∈ J.powerTorsion M`. -/
theorem toIdealTransform_eq_zero_iff {M : Type v} [AddCommGroup M] [Module R M] {m : M} :
    toIdealTransform J M m = 0 ↔ m ∈ J.powerTorsion M := by
  rw [← LinearMap.mem_ker, ker_toIdealTransform]

/-- On any injective `R`-module `I` (with `[Small.{v} R]`), `toIdealTransform J I` is surjective. -/
theorem surjective_toIdealTransform_of_injective (I : Type v) [Small.{v} R]
    [AddCommGroup I] [Module R I] [Module.Injective R I] :
    Function.Surjective (toIdealTransform J I) := by
  intro z; obtain ⟨n, φ, rfl⟩ := exists_of J I z
  obtain ⟨ψ, hψ⟩ := Module.Injective.extension_property R I (J ^ n : Ideal R) R
    (J ^ n).subtype (Submodule.injective_subtype _) φ
  refine ⟨ψ 1, ?_⟩; rw [toIdealTransform_eq_of J I n]; congr 1; ext ⟨a, ha⟩
  calc
    ((LinearMap.toSpanSingleton R I (ψ 1)).comp (J ^ n).subtype) ⟨a, ha⟩ = a • ψ 1 := rfl
    _ = ψ (a • (1 : R)) := (_root_.map_smul ψ a 1).symm
    _ = ψ ((J ^ n).subtype ⟨a, ha⟩) := by rw [smul_eq_mul, mul_one]; rfl
    _ = φ ⟨a, ha⟩ := LinearMap.congr_fun hψ ⟨a, ha⟩
end CanonicalMap

section LocalCohomologyOne
variable {R : Type u} [CommRing R]

/-- In a short complex `S`, if `y : S.X₂` satisfies `τ(y) = D_J(S.f)(z)`, then `S.g y` lies in
`J.powerTorsion S.X₃`. -/
theorem mem_powerTorsion_of_lift (J : Ideal R) {S : ShortComplex (ModuleCat.{u} R)}
    {z : J.idealTransform S.X₁} {y : S.X₂} (hy : toIdealTransform J S.X₂ y = map J S.f.hom z) :
    S.g y ∈ J.powerTorsion S.X₃ := by
  rw [← toIdealTransform_eq_zero_iff, ← map_toIdealTransform, hy, ← LinearMap.comp_apply,
    ← map_comp]
  have hcomp : S.g.hom.comp S.f.hom = 0 := by rw [← ModuleCat.hom_comp, S.zero, ModuleCat.hom_zero]
  rw [hcomp, map_zero, LinearMap.zero_apply]

private lemma δ_symm_eq_of_lift_eq (J : Ideal R) {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) {z : J.idealTransform S.X₁} {y₁ y₂ : S.X₂}
    (hy₁ : toIdealTransform J S.X₂ y₁ = map J S.f.hom z)
    (hy₂ : toIdealTransform J S.X₂ y₂ = map J S.f.hom z) :
    localCohomology.δ J hS 0
        ((localCohomology.zeroObjLinearEquiv J S.X₃).symm
          ⟨S.g y₁, mem_powerTorsion_of_lift J hy₁⟩) =
      localCohomology.δ J hS 0
        ((localCohomology.zeroObjLinearEquiv J S.X₃).symm
          ⟨S.g y₂, mem_powerTorsion_of_lift J hy₂⟩) := by
  have hdiff : y₁ - y₂ ∈ J.powerTorsion S.X₂ := by
    rw [← toIdealTransform_eq_zero_iff, _root_.map_sub, hy₁, hy₂, sub_self]
  let u := (localCohomology.zeroObjLinearEquiv J S.X₂).symm ⟨y₁ - y₂, hdiff⟩
  have hmap : ((localCohomology J 0).map S.g) u =
      (localCohomology.zeroObjLinearEquiv J S.X₃).symm ⟨S.g y₁, mem_powerTorsion_of_lift J hy₁⟩ -
      (localCohomology.zeroObjLinearEquiv J S.X₃).symm
        ⟨S.g y₂, mem_powerTorsion_of_lift J hy₂⟩ := by
    apply (localCohomology.zeroObjLinearEquiv J S.X₃).injective; apply Subtype.ext
    rw [localCohomology.coe_zeroObjLinearEquiv_map, _root_.map_sub, Submodule.coe_sub,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    simp only [LinearEquiv.apply_symm_apply]
    exact _root_.map_sub S.g.hom y₁ y₂
  have hzero : localCohomology.δ J hS 0 (((localCohomology J 0).map S.g) u) = 0 := by
    have hc := LinearMap.congr_fun
      (ModuleCat.hom_ext_iff.mp (localCohomology.map_g_comp_δ J hS 0)) u
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] using hc
  rw [hmap, _root_.map_sub, sub_eq_zero] at hzero; exact hzero

private noncomputable def toLocalCohomologyOneOfShortExact (J : Ideal R)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Injective S.X₂] :
    ModuleCat.of R (J.idealTransform S.X₁) ⟶ (localCohomology J 1).obj S.X₁ := by
  have : Module.Injective R S.X₂ := Module.injective_module_of_injective_object R S.X₂
  have hsurj := surjective_toIdealTransform_of_injective J S.X₂
  let liftY (z : J.idealTransform S.X₁) := (hsurj (map J S.f.hom z)).choose
  have hliftY (z : J.idealTransform S.X₁) : toIdealTransform J S.X₂ (liftY z) = map J S.f.hom z :=
    (hsurj (map J S.f.hom z)).choose_spec
  refine ModuleCat.ofHom
    { toFun := fun z ↦ localCohomology.δ J hS 0
        ((localCohomology.zeroObjLinearEquiv J S.X₃).symm
          ⟨S.g (liftY z), mem_powerTorsion_of_lift J (hliftY z)⟩)
      map_add' := fun z₁ z₂ ↦ by
        have hy₁₂ : toIdealTransform J S.X₂ (liftY z₁ + liftY z₂) = map J S.f.hom (z₁ + z₂) := by
          rw [_root_.map_add, _root_.map_add, hliftY, hliftY]
        rw [δ_symm_eq_of_lift_eq J hS (hliftY (z₁ + z₂)) hy₁₂]
        have hsub : (⟨S.g (liftY z₁ + liftY z₂), mem_powerTorsion_of_lift J hy₁₂⟩ :
            J.powerTorsion S.X₃) = ⟨S.g (liftY z₁), mem_powerTorsion_of_lift J (hliftY z₁)⟩ +
              ⟨S.g (liftY z₂), mem_powerTorsion_of_lift J (hliftY z₂)⟩ :=
          Subtype.ext (_root_.map_add S.g.hom (liftY z₁) (liftY z₂))
        rw [hsub, _root_.map_add, _root_.map_add]
      map_smul' := fun r z ↦ by
        have hry : toIdealTransform J S.X₂ (r • liftY z) = map J S.f.hom (r • z) := by
          rw [_root_.map_smul, _root_.map_smul, hliftY]
        rw [RingHom.id_apply, δ_symm_eq_of_lift_eq J hS (hliftY (r • z)) hry]
        have hsub : (⟨S.g (r • liftY z), mem_powerTorsion_of_lift J hry⟩ : J.powerTorsion S.X₃) =
            r • ⟨S.g (liftY z), mem_powerTorsion_of_lift J (hliftY z)⟩ :=
          Subtype.ext (_root_.map_smul S.g.hom r (liftY z))
        rw [hsub, _root_.map_smul, _root_.map_smul] }

private lemma toLocalCohomologyOneOfShortExact_apply (J : Ideal R)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Injective S.X₂]
    (z : J.idealTransform S.X₁) (y : S.X₂) (hy : toIdealTransform J S.X₂ y = map J S.f.hom z) :
    toLocalCohomologyOneOfShortExact J hS z =
      localCohomology.δ J hS 0
        ((localCohomology.zeroObjLinearEquiv J S.X₃).symm
          ⟨S.g y, mem_powerTorsion_of_lift J hy⟩) := by
  have : Module.Injective R S.X₂ := Module.injective_module_of_injective_object R S.X₂
  exact δ_symm_eq_of_lift_eq J hS
    ((surjective_toIdealTransform_of_injective J S.X₂ (map J S.f.hom z)).choose_spec) hy

private lemma toLocalCohomologyOneOfShortExact_naturality (J : Ideal R)
    {S₁ S₂ : ShortComplex (ModuleCat.{u} R)} (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    [Injective S₁.X₂] [Injective S₂.X₂] (f : S₁.X₁ ⟶ S₂.X₁) :
    ModuleCat.ofHom (map J f.hom) ≫ toLocalCohomologyOneOfShortExact J hS₂ =
      toLocalCohomologyOneOfShortExact J hS₁ ≫ (localCohomology J 1).map f := by
  have := hS₁.mono_f
  let g : S₁.X₂ ⟶ S₂.X₂ := Injective.factorThru (f ≫ S₂.f) S₁.f
  have hg : S₁.f ≫ g = f ≫ S₂.f := Injective.comp_factorThru (f ≫ S₂.f) S₁.f
  have hcomp : S₁.f ≫ g ≫ S₂.g = 0 := by
    rw [← Category.assoc, hg, Category.assoc, S₂.zero, comp_zero]
  let h : S₁.X₃ ⟶ S₂.X₃ := hS₁.gIsCokernel.desc (CokernelCofork.ofπ (g ≫ S₂.g) hcomp)
  have hh : S₁.g ≫ h = g ≫ S₂.g := Cofork.IsColimit.π_desc hS₁.gIsCokernel
  let ψ : S₁ ⟶ S₂ := { τ₁ := f, τ₂ := g, τ₃ := h, comm₁₂ := hg.symm, comm₂₃ := hh.symm }
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
  have : Module.Injective R S₁.X₂ := Module.injective_module_of_injective_object R S₁.X₂
  obtain ⟨y, hy⟩ := surjective_toIdealTransform_of_injective J S₁.X₂ (map J S₁.f.hom z)
  have hgy : toIdealTransform J S₂.X₂ (g y) = map J S₂.f.hom (map J f.hom z) := by
    rw [← map_toIdealTransform, hy, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← map_comp, ← map_comp]
    have hgf : g.hom.comp S₁.f.hom = S₂.f.hom.comp f.hom := by
      rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, hg]
    rw [hgf]
  change toLocalCohomologyOneOfShortExact J hS₂ (map J f.hom z) =
    ((localCohomology J 1).map f) (toLocalCohomologyOneOfShortExact J hS₁ z)
  rw [toLocalCohomologyOneOfShortExact_apply J hS₂ (map J f.hom z) (g y) hgy,
    toLocalCohomologyOneOfShortExact_apply J hS₁ z y hy]
  have hnat := LinearMap.congr_fun
    (ModuleCat.hom_ext_iff.mp (localCohomology.δ_naturality J ψ hS₁ hS₂ 0))
    ((localCohomology.zeroObjLinearEquiv J S₁.X₃).symm ⟨S₁.g y, mem_powerTorsion_of_lift J hy⟩)
  change ((localCohomology J 1).map f) (localCohomology.δ J hS₁ 0 _) =
    localCohomology.δ J hS₂ 0 (((localCohomology J 0).map h) _) at hnat
  rw [hnat]; congr 1
  apply (localCohomology.zeroObjLinearEquiv J S₂.X₃).injective; apply Subtype.ext
  rw [LinearEquiv.apply_symm_apply, localCohomology.coe_zeroObjLinearEquiv_map]
  change S₂.g (g y) = h ((localCohomology.zeroObjLinearEquiv J S₁.X₃ _ : S₁.X₃))
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hh.symm) y

private noncomputable abbrev injectiveShortComplex (M : ModuleCat.{u} R) :
    ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (Injective.ι M) (ModuleCat.ofHom (LinearMap.range (Injective.ι M).hom).mkQ)
    (by ext m; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, rfl⟩)

private lemma injectiveShortComplex_shortExact (M : ModuleCat.{u} R) :
    (injectiveShortComplex M).ShortExact :=
  ModuleCat.shortComplex_shortExact _
    (LinearMap.exact_iff.mpr (Submodule.ker_mkQ _))
    ((ModuleCat.mono_iff_injective (Injective.ι M)).mp inferInstance)
    (Submodule.mkQ_surjective _)

variable (J : Ideal R)
/-- Canonical morphism `D_J(M) ⟶ H^1_J(M)` fitting into the exact sequence
`0 → Γ_J(M) → M → D_J(M) → H^1_J(M) → 0`, constructed via an injective presentation of `M`
(and independent of that presentation by `Ideal.idealTransform.toLocalCohomologyOne_eq_δ`). -/
noncomputable def toLocalCohomologyOne (M : ModuleCat.{u} R) :
    ModuleCat.of R (J.idealTransform M) ⟶ (localCohomology J 1).obj M :=
  toLocalCohomologyOneOfShortExact J (injectiveShortComplex_shortExact M)

/-- Presentation-independent characterization of `Ideal.idealTransform.toLocalCohomologyOne`:
for any short exact sequence `0 → M →[S.f] S.X₂ →[S.g] S.X₃ → 0` with `S.X₂` injective and any
`y : S.X₂` lifting `map J S.f.hom z` along `toIdealTransform J S.X₂`,
`toLocalCohomologyOne J M z = δ_S 0 (e⁻¹ (S.g y))`. -/
theorem toLocalCohomologyOne_eq_δ {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    [Injective S.X₂] (z : J.idealTransform S.X₁) (y : S.X₂)
    (hy : toIdealTransform J S.X₂ y = map J S.f.hom z) :
    toLocalCohomologyOne J S.X₁ z =
      localCohomology.δ J hS 0
        ((localCohomology.zeroObjLinearEquiv J S.X₃).symm
          ⟨S.g y, mem_powerTorsion_of_lift J hy⟩) := by
  have hnat := toLocalCohomologyOneOfShortExact_naturality J
    (injectiveShortComplex_shortExact S.X₁) hS (𝟙 S.X₁)
  have h1 : (𝟙 S.X₁ : S.X₁ ⟶ S.X₁).hom = LinearMap.id := rfl
  rw [h1, map_id, CategoryTheory.Functor.map_id, Category.comp_id] at hnat
  have hid : (ModuleCat.ofHom (LinearMap.id : J.idealTransform S.X₁ →ₗ[R] J.idealTransform S.X₁) :
      ModuleCat.of R (J.idealTransform S.X₁) ⟶ ModuleCat.of R (J.idealTransform S.X₁)) = 𝟙 _ := rfl
  rw [hid, Category.id_comp] at hnat
  exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hnat.symm) z).trans
    (toLocalCohomologyOneOfShortExact_apply J hS z y hy)

/-- **Naturality of `Ideal.idealTransform.toLocalCohomologyOne`** in `ModuleCat.{u} R`. -/
@[reassoc] theorem toLocalCohomologyOne_naturality {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    ModuleCat.ofHom (map J f.hom) ≫ toLocalCohomologyOne J N =
      toLocalCohomologyOne J M ≫ (localCohomology J 1).map f :=
  toLocalCohomologyOneOfShortExact_naturality J
    (injectiveShortComplex_shortExact M) (injectiveShortComplex_shortExact N) f

/-- Pointwise naturality of `Ideal.idealTransform.toLocalCohomologyOne`. -/
theorem toLocalCohomologyOne_map {M N : ModuleCat.{u} R} (f : M ⟶ N) (z : J.idealTransform M) :
    toLocalCohomologyOne J N (map J f.hom z) =
      ((localCohomology J 1).map f) (toLocalCohomologyOne J M z) :=
  LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (toLocalCohomologyOne_naturality J f)) z

/-- Natural transformation `J.idealTransformFunctor ⟶ localCohomology J 1`. -/
@[expose] noncomputable def toLocalCohomologyOneNatTrans :
    J.idealTransformFunctor ⟶ localCohomology J 1 where
  app M := toLocalCohomologyOne J M
  naturality _ _ f := toLocalCohomologyOne_naturality J f

/-- Component of `Ideal.idealTransform.toLocalCohomologyOneNatTrans` at `M`. -/
@[simp] theorem toLocalCohomologyOneNatTrans_app (M : ModuleCat.{u} R) :
    (toLocalCohomologyOneNatTrans J).app M = toLocalCohomologyOne J M := rfl

/-- `Ideal.idealTransform.toLocalCohomologyOne J M` is surjective for every
`M : ModuleCat.{u} R`. -/
theorem toLocalCohomologyOne_surjective (M : ModuleCat.{u} R) :
    Function.Surjective (toLocalCohomologyOne J M).hom := by
  let S := injectiveShortComplex M
  have hS : S.ShortExact := injectiveShortComplex_shortExact M
  intro w
  have hzero : ((localCohomology J 1).map S.f) w = 0 :=
    (ModuleCat.isZero_iff_subsingleton.mp
      (localCohomology.isZero_succ_of_injective J 0 S.X₂)).elim _ _
  obtain ⟨u, hu⟩ := (localCohomology.function_exact_δ_map_f J hS 0 w).mp hzero
  have hsurj_g : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g
  obtain ⟨y, hy⟩ := hsurj_g (localCohomology.zeroObjLinearEquiv J S.X₃ u : S.X₃)
  have hτ : map J S.g.hom (toIdealTransform J S.X₂ y) = 0 := by
    rw [map_toIdealTransform, hy, toIdealTransform_eq_zero_iff]
    exact (localCohomology.zeroObjLinearEquiv J S.X₃ u).property
  have hf_inj : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
  have hfg : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
  obtain ⟨z, hz⟩ := (exact_map J hf_inj hfg (toIdealTransform J S.X₂ y)).mp hτ
  refine ⟨z, ?_⟩
  change toLocalCohomologyOne J S.X₁ z = w
  rw [toLocalCohomologyOne_eq_δ J hS z y hz.symm]
  have hsub : (⟨S.g y, mem_powerTorsion_of_lift J hz.symm⟩ : J.powerTorsion S.X₃) =
      localCohomology.zeroObjLinearEquiv J S.X₃ u := Subtype.ext hy
  rw [hsub, LinearEquiv.symm_apply_apply]; exact hu

/-- Composition `M →[τ_M] D_J(M) → H^1_J(M)` vanishes pointwise. -/
@[simp] theorem toLocalCohomologyOne_toIdealTransform (M : ModuleCat.{u} R) (m : M) :
    toLocalCohomologyOne J M (toIdealTransform J M m) = 0 := by
  let S := injectiveShortComplex M
  have hS : S.ShortExact := injectiveShortComplex_shortExact M
  have hy : toIdealTransform J S.X₂ (S.f m) = map J S.f.hom (toIdealTransform J S.X₁ m) :=
    (map_toIdealTransform J S.f.hom m).symm
  change toLocalCohomologyOne J S.X₁ (toIdealTransform J S.X₁ m) = 0
  rw [toLocalCohomologyOne_eq_δ J hS (toIdealTransform J S.X₁ m) (S.f m) hy]
  have h0 : (⟨S.g (S.f m), mem_powerTorsion_of_lift J hy⟩ : J.powerTorsion S.X₃) = 0 := by
    apply Subtype.ext
    have hc := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp S.zero) m
    simpa only [Submodule.coe_zero, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] using hc
  rw [h0, _root_.map_zero, _root_.map_zero]

/-- The kernel of `toLocalCohomologyOne J M` equals the image of `toIdealTransform J M`. -/
theorem ker_toLocalCohomologyOne (M : ModuleCat.{u} R) :
    LinearMap.ker (toLocalCohomologyOne J M).hom = LinearMap.range (toIdealTransform J M) := by
  ext z; refine ⟨fun hz ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · let S := injectiveShortComplex M
    have hS : S.ShortExact := injectiveShortComplex_shortExact M
    have : Module.Injective R S.X₂ :=
      @Module.injective_module_of_injective_object R S.X₂ _ _ _ (Injective.injective_under M)
    obtain ⟨y, hy⟩ := surjective_toIdealTransform_of_injective J S.X₂ (map J S.f.hom z)
    have hδ : localCohomology.δ J hS 0
        ((localCohomology.zeroObjLinearEquiv J S.X₃).symm
          ⟨S.g y, mem_powerTorsion_of_lift J hy⟩) = 0 := by
      rw [← toLocalCohomologyOne_eq_δ J hS z y hy]; exact hz
    obtain ⟨v, hv⟩ := (localCohomology.function_exact_map_g_δ J hS 0 _).mp hδ
    let y₀ : S.X₂ := (localCohomology.zeroObjLinearEquiv J S.X₂ v : S.X₂)
    have hy₀_mem : y₀ ∈ J.powerTorsion S.X₂ :=
        (localCohomology.zeroObjLinearEquiv J S.X₂ v).property
    have hgy₀ : S.g y₀ = S.g y := by
      have hv' := congrArg (fun t ↦ (localCohomology.zeroObjLinearEquiv J S.X₃ t : S.X₃)) hv
      rw [localCohomology.coe_zeroObjLinearEquiv_map, LinearEquiv.apply_symm_apply] at hv'
      exact hv'
    have hfg : Function.Exact S.f.hom S.g.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
    obtain ⟨m, hm⟩ := (hfg (y - y₀)).mp (by rw [_root_.map_sub, hgy₀, sub_self])
    refine ⟨m, ?_⟩
    have hf_inj : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
    apply map_injective J hf_inj
    rw [map_toIdealTransform, hm, _root_.map_sub, hy,
      (toIdealTransform_eq_zero_iff J).mpr hy₀_mem, sub_zero]
  · rw [LinearMap.mem_ker, ← hm]; exact toLocalCohomologyOne_toIdealTransform J M m

/-- **Exactness at `D_J(M)`** in `0 → Γ_J(M) → M →[τ_M] D_J(M) → H^1_J(M) → 0`. -/
theorem exact_toIdealTransform_toLocalCohomologyOne (M : ModuleCat.{u} R) :
    Function.Exact (toIdealTransform J M) (toLocalCohomologyOne J M).hom :=
  LinearMap.exact_iff.mpr (ker_toLocalCohomologyOne J M)

/-- Canonical `R`-linear isomorphism `D_J(M) ⧸ range(τ_M) ≃ₗ[R] H^1_J(M)`. -/
@[expose] noncomputable def cokerToIdealTransformEquivLocalCohomologyOne (M : ModuleCat.{u} R) :
    (J.idealTransform M ⧸ LinearMap.range (toIdealTransform J M)) ≃ₗ[R]
      (localCohomology J 1).obj M :=
  (Submodule.quotEquivOfEq _ _ (ker_toLocalCohomologyOne J M).symm).trans
    (LinearMap.quotKerEquivOfSurjective (toLocalCohomologyOne J M).hom
      (toLocalCohomologyOne_surjective J M))

/-- Equational unfolding of `cokerToIdealTransformEquivLocalCohomologyOne`. -/
theorem cokerToIdealTransformEquivLocalCohomologyOne_def (M : ModuleCat.{u} R) :
    cokerToIdealTransformEquivLocalCohomologyOne J M =
      (Submodule.quotEquivOfEq _ _ (ker_toLocalCohomologyOne J M).symm).trans
        (LinearMap.quotKerEquivOfSurjective (toLocalCohomologyOne J M).hom
          (toLocalCohomologyOne_surjective J M)) := rfl

/-- Evaluating `cokerToIdealTransformEquivLocalCohomologyOne` on a coset `mk z` yields
`toLocalCohomologyOne J M z`. -/
@[simp] theorem cokerToIdealTransformEquivLocalCohomologyOne_apply (M : ModuleCat.{u} R)
    (z : J.idealTransform M) :
    cokerToIdealTransformEquivLocalCohomologyOne J M (Submodule.Quotient.mk z) =
      toLocalCohomologyOne J M z := rfl

/-- `map J f` sends `range (toIdealTransform J M)` into `range (toIdealTransform J N)`. -/
theorem range_toIdealTransform_le_comap_map {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    LinearMap.range (toIdealTransform J M) ≤
      (LinearMap.range (toIdealTransform J N)).comap (map J f) := by
  rintro _ ⟨m, rfl⟩; exact ⟨f m, (map_toIdealTransform J f m).symm⟩

/-- Naturality of `cokerToIdealTransformEquivLocalCohomologyOne` with respect to `f : M ⟶ N`. -/
theorem cokerToIdealTransformEquivLocalCohomologyOne_map {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (q : J.idealTransform M ⧸ LinearMap.range (toIdealTransform J M)) :
    cokerToIdealTransformEquivLocalCohomologyOne J N
        (Submodule.mapQ _ _ (map J f.hom) (range_toIdealTransform_le_comap_map J f.hom) q) =
      ((localCohomology J 1).map f) (cokerToIdealTransformEquivLocalCohomologyOne J M q) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.mapQ_apply, cokerToIdealTransformEquivLocalCohomologyOne_apply,
    cokerToIdealTransformEquivLocalCohomologyOne_apply]
  exact toLocalCohomologyOne_map J f z

/-- `toIdealTransform J M : M →ₗ[R] D_J(M)` is bijective iff `Γ_J(M) = ⊥` and `H^1_J(M) = 0`. -/
theorem toIdealTransform_bijective_iff (M : ModuleCat.{u} R) :
    Function.Bijective (toIdealTransform J M) ↔
      J.powerTorsion M = ⊥ ∧ IsZero ((localCohomology J 1).obj M) := by
  have hinj : Function.Injective (toIdealTransform J M) ↔ J.powerTorsion M = ⊥ := by
    rw [← LinearMap.ker_eq_bot, ker_toIdealTransform]
  have hsurj : Function.Surjective (toIdealTransform J M) ↔
      IsZero ((localCohomology J 1).obj M) := by
    rw [← LinearMap.range_eq_top, ← ker_toLocalCohomologyOne, ModuleCat.isZero_iff_subsingleton]
    refine ⟨fun htop ↦ subsingleton_of_forall_eq 0 fun w ↦ ?_, fun hsub ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := toLocalCohomologyOne_surjective J M w
      have hz : z ∈ LinearMap.ker (toLocalCohomologyOne J M).hom := htop.symm ▸ Submodule.mem_top
      exact hz
    · rw [eq_top_iff]; intro z _; exact hsub.elim _ _
  exact and_congr hinj hsurj
end LocalCohomologyOne

section Localization
variable {R : Type u} [CommRing R] (J : Ideal R) {M : Type v} [AddCommGroup M] [Module R M]

/-- For `x ∈ J` and `φ : J^n →ₗ[R] M`, `x ^ n • of J M n φ = τ_M(φ(x^n))`. -/
theorem smul_pow_of_eq_toIdealTransform {x : R} (hx : x ∈ J) (n : ℕ)
    (φ : (J ^ n : Ideal R) →ₗ[R] M) :
    x ^ n • of J M n φ = toIdealTransform J M (φ ⟨x ^ n, Ideal.pow_mem_pow hx n⟩) := by
  rw [← _root_.map_smul, toIdealTransform_eq_of J M n]; congr 1; ext ⟨a, ha⟩
  change x ^ n • φ ⟨a, ha⟩ = a • φ ⟨x ^ n, Ideal.pow_mem_pow hx n⟩
  rw [← _root_.map_smul, ← _root_.map_smul]; congr 1; exact Subtype.ext (mul_comm (x ^ n) a)

/-- Localization away from any `x ∈ J` turns `τ_M : M →ₗ[R] D_J(M)` into a bijection
`M_x →ₗ[R] (D_J(M))_x`. -/
theorem localizedToIdealTransform_bijective {x : R} (hx : x ∈ J) :
    Function.Bijective (IsLocalizedModule.map (.powers x)
      (LocalizedModule.mkLinearMap (.powers x) M)
      (LocalizedModule.mkLinearMap (.powers x) (J.idealTransform M))
      (toIdealTransform J M)) := by
  refine ⟨?_, ?_⟩
  · refine IsLocalizedModule.injective_of_map_zero (.powers x)
      (LocalizedModule.mkLinearMap (.powers x) M) fun m hm ↦ ?_
    rw [IsLocalizedModule.map_apply] at hm
    obtain ⟨s, hs, hsm⟩ := (LocalizedModule.mem_ker_mkLinearMap_iff (S := .powers x)).mp hm
    obtain ⟨k, rfl⟩ := hs
    rw [← _root_.map_smul, toIdealTransform_eq_zero_iff, Ideal.mem_powerTorsion_iff] at hsm
    obtain ⟨n, hn⟩ := hsm
    have hpow : x ^ (n + k) • m = 0 := by
      rw [pow_add, mul_smul]; exact hn (x ^ n) (Ideal.pow_mem_pow hx n)
    exact (LocalizedModule.mem_ker_mkLinearMap_iff (S := .powers x)).mpr
      ⟨x ^ (n + k), ⟨n + k, rfl⟩, hpow⟩
  · intro w
    induction w using LocalizedModule.induction_on with | _ z s
    obtain ⟨n, φ, rfl⟩ := exists_of J M z
    refine ⟨LocalizedModule.mk (φ ⟨x ^ n, Ideal.pow_mem_pow hx n⟩) (⟨x ^ n, ⟨n, rfl⟩⟩ * s), ?_⟩
    rw [IsLocalizedModule.map_LocalizedModules, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul]
    rw [← smul_pow_of_eq_toIdealTransform J hx n φ, mul_smul, smul_comm]

/-- Canonical `R`-linear equivalence `M_x ≃ₗ[R] (D_J(M))_x` for `x ∈ J`. -/
@[expose] noncomputable def localizedEquivLocalizedIdealTransform {x : R} (hx : x ∈ J) :
    LocalizedModule (.powers x) M ≃ₗ[R] LocalizedModule (.powers x) (J.idealTransform M) :=
  LinearEquiv.ofBijective _ (localizedToIdealTransform_bijective J hx)

/-- Equational characterization of `localizedEquivLocalizedIdealTransform`. -/
theorem localizedEquivLocalizedIdealTransform_def {x : R} (hx : x ∈ J) :
    (localizedEquivLocalizedIdealTransform J (M := M) hx).toLinearMap =
      IsLocalizedModule.map (.powers x)
        (LocalizedModule.mkLinearMap (.powers x) M)
        (LocalizedModule.mkLinearMap (.powers x) (J.idealTransform M))
        (toIdealTransform J M) := rfl

/-- Evaluating `localizedEquivLocalizedIdealTransform` on a fraction `mk m s`. -/
@[simp] theorem localizedEquivLocalizedIdealTransform_apply_mk {x : R} (hx : x ∈ J) (m : M)
    (s : Submonoid.powers x) :
    localizedEquivLocalizedIdealTransform J hx (LocalizedModule.mk m s) =
      LocalizedModule.mk (toIdealTransform J M m) s :=
  IsLocalizedModule.map_LocalizedModules (.powers x) (toIdealTransform J M) m s

/-- Evaluating the inverse of `localizedEquivLocalizedIdealTransform` on `mk (of J M n φ) s`. -/
@[simp] theorem localizedEquivLocalizedIdealTransform_symm_apply_of {x : R} (hx : x ∈ J) (n : ℕ)
    (φ : (J ^ n : Ideal R) →ₗ[R] M) (s : Submonoid.powers x) :
    (localizedEquivLocalizedIdealTransform J hx).symm (LocalizedModule.mk (of J M n φ) s) =
      LocalizedModule.mk (φ ⟨x ^ n, Ideal.pow_mem_pow hx n⟩) (⟨x ^ n, ⟨n, rfl⟩⟩ * s) := by
  apply (localizedEquivLocalizedIdealTransform J hx).injective
  rw [LinearEquiv.apply_symm_apply, localizedEquivLocalizedIdealTransform_apply_mk,
    LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul]
  rw [← smul_pow_of_eq_toIdealTransform J hx n φ, mul_smul, smul_comm]
end Localization

section PrincipalNonzerodivisor
variable {R : Type u} [CommRing R]

private noncomputable def mulEquivPowSpanSingleton {x : R} (hx : IsSMulRegular R x) (n : ℕ) :
    ((Ideal.span {x}) ^ n : Ideal R) ≃ₗ[R] ((Ideal.span {x}) ^ (n + 1) : Ideal R) := by
  let f : ((Ideal.span {x}) ^ n : Ideal R) →ₗ[R] ((Ideal.span {x}) ^ (n + 1) : Ideal R) :=
    { toFun := fun a ↦ ⟨x * a.val, by
        have ha : a.val ∈ Ideal.span {x ^ n} := by
          rw [← Ideal.span_singleton_pow]; exact a.property
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ha
        rw [Ideal.span_singleton_pow]
        exact Ideal.mem_span_singleton.mpr ⟨r, by rw [pow_succ', mul_assoc, ← hr]⟩⟩
      map_add' := fun a b ↦ Subtype.ext (mul_add x a.val b.val)
      map_smul' := fun r a ↦ Subtype.ext (mul_left_comm x r a.val) }
  refine LinearEquiv.ofBijective f ⟨fun _ _ hab ↦ Subtype.ext (hx (congrArg Subtype.val hab)),
    fun b ↦ ?_⟩
  have hb : b.val ∈ Ideal.span {x ^ (n + 1)} := by rw [← Ideal.span_singleton_pow]; exact b.property
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hb
  refine ⟨⟨x ^ n * r, by
    rw [Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton.mpr ⟨r, rfl⟩⟩, Subtype.ext ?_⟩
  change x * (x ^ n * r) = b.val; rw [← mul_assoc, ← pow_succ', ← hr]

/-- For a nonzerodivisor `x : R` (`IsSMulRegular R x`), `toIdealTransform (Ideal.span {x}) M`
realizes `(Ideal.span {x}).idealTransform M` as the localization of `M` away from `x`. -/
theorem isLocalizedModule_away_span_singleton {x : R} (hx : IsSMulRegular R x)
    (M : Type v) [AddCommGroup M] [Module R M] :
    IsLocalizedModule.Away x (toIdealTransform (Ideal.span {x}) M) := by
  let J : Ideal R := Ideal.span {x}
  refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ ?_ ?_
  · rw [Module.End.isUnit_iff]; refine ⟨fun z₁ z₂ h ↦ ?_, fun z ↦ ?_⟩
    · have h0 : x • (z₁ - z₂) = 0 := by rw [smul_sub, sub_eq_zero]; exact h
      obtain ⟨n, φ, hφ⟩ := exists_of J M (z₁ - z₂)
      rw [← hφ, ← _root_.map_smul, of_eq_zero_iff] at h0; obtain ⟨m, hnm, hm⟩ := h0
      refine sub_eq_zero.mp (hφ ▸ (of_eq_zero_iff J M).mpr
        ⟨m + 1, hnm.trans (Nat.le_succ m), LinearMap.ext fun a ↦ ?_⟩)
      have ha : a.val ∈ Ideal.span {x ^ (m + 1)} := by
          rw [← Ideal.span_singleton_pow]; exact a.property
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ha
      have hb : x ^ m * r ∈ J ^ m := by
        rw [Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton.mpr ⟨r, rfl⟩
      have hxm : φ (x • ⟨x ^ m * r, Ideal.pow_le_pow_right hnm hb⟩) = 0 := by
        rw [_root_.map_smul]; exact LinearMap.congr_fun hm ⟨x ^ m * r, hb⟩
      have heq : (⟨a.val, Ideal.pow_le_pow_right (hnm.trans (Nat.le_succ m)) a.property⟩ :
          (J ^ n : Ideal R)) = x • ⟨x ^ m * r, Ideal.pow_le_pow_right hnm hb⟩ :=
        Subtype.ext (by change a.val = x * (x ^ m * r); rw [← mul_assoc, ← pow_succ', ← hr])
      change φ ⟨a.val, Ideal.pow_le_pow_right (hnm.trans (Nat.le_succ m)) a.property⟩ = 0
      rw [heq]; exact hxm
    · obtain ⟨n, φ, rfl⟩ := exists_of J M z
      let e := mulEquivPowSpanSingleton hx n
      refine ⟨of J M (n + 1) (φ.comp e.symm.toLinearMap), ?_⟩
      change x • of J M (n + 1) (φ.comp e.symm.toLinearMap) = of J M n φ
      rw [← _root_.map_smul, ← of_comp_inclusion J M (Nat.le_succ n) φ]
      congr 1; ext a; obtain ⟨b, rfl⟩ := e.surjective a
      change x • φ (e.symm (e b)) = φ ⟨(e b).val, _⟩
      rw [LinearEquiv.symm_apply_apply, ← _root_.map_smul]; rfl
  · intro z; obtain ⟨n, φ, rfl⟩ := exists_of J M z
    exact ⟨n, φ ⟨x ^ n, Ideal.pow_mem_pow (Ideal.mem_span_singleton_self x) n⟩,
      smul_pow_of_eq_toIdealTransform J (Ideal.mem_span_singleton_self x) n φ⟩
  · intro m hm; rw [toIdealTransform_eq_zero_iff, Ideal.mem_powerTorsion_iff] at hm
    obtain ⟨n, hn⟩ := hm
    exact ⟨n, hn (x ^ n) (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self x) n)⟩

/-- Canonical `R`-linear equivalence `(Ideal.span {x}).idealTransform M ≃ₗ[R] M_x` for any
nonzerodivisor `x : R` (`IsSMulRegular R x`). -/
@[expose] noncomputable def spanSingletonEquivLocalizedAway {x : R} (hx : IsSMulRegular R x)
    (M : Type v) [AddCommGroup M] [Module R M] :
    (Ideal.span {x}).idealTransform M ≃ₗ[R] LocalizedModule (.powers x) M :=
  have := isLocalizedModule_away_span_singleton hx M
  (IsLocalizedModule.iso (.powers x) (toIdealTransform (Ideal.span {x}) M)).symm

/-- Equational unfolding of `spanSingletonEquivLocalizedAway`. -/
theorem spanSingletonEquivLocalizedAway_def {x : R} (hx : IsSMulRegular R x)
    (M : Type v) [AddCommGroup M] [Module R M] :
    spanSingletonEquivLocalizedAway hx M =
      let : IsLocalizedModule (.powers x) (toIdealTransform (Ideal.span {x}) M) :=
        isLocalizedModule_away_span_singleton hx M
      (IsLocalizedModule.iso (.powers x) (toIdealTransform (Ideal.span {x}) M)).symm := rfl

/-- `spanSingletonEquivLocalizedAway` sends `toIdealTransform (Ideal.span {x}) M m` to
`LocalizedModule.mk m 1`. -/
@[simp] theorem spanSingletonEquivLocalizedAway_toIdealTransform {x : R} (hx : IsSMulRegular R x)
    (M : Type v) [AddCommGroup M] [Module R M] (m : M) :
    spanSingletonEquivLocalizedAway hx M (toIdealTransform (Ideal.span {x}) M m) =
      LocalizedModule.mk m 1 := by
  have := isLocalizedModule_away_span_singleton hx M
  exact (IsLocalizedModule.iso_symm_apply (.powers x)
    (toIdealTransform (Ideal.span {x}) M) m).trans rfl
end PrincipalNonzerodivisor

section ArithmeticWitnesses
private def toAddEquivOfLinearEquiv {R A B : Type*} {s : Semiring R}
    {a₁ : AddCommMonoid A} {a₂ : AddCommMonoid B} {m₁ : Module R A} {m₂ : Module R B}
    (e : @LinearEquiv R R s s (RingHom.id R) (RingHom.id R) _ _ A B a₁ a₂ m₁ m₂) :
    @AddEquiv A B a₁.toAdd a₂.toAdd :=
  ⟨⟨e.toLinearMap.toAddHom.toFun, e.invFun, e.left_inv, e.right_inv⟩,
      e.toLinearMap.toAddHom.map_add'⟩

/-- Concrete `ℤ`-linear equivalence `D_{(2)}(ℤ) ≃ₗ[ℤ] ℤ[1/2]`. -/
noncomputable def spanTwoIntEquivLocalized :
    (Ideal.span {(2 : ℤ)}).idealTransform ℤ ≃ₗ[ℤ] LocalizedModule (.powers (2 : ℤ)) ℤ :=
  AddEquiv.toIntLinearEquiv <| toAddEquivOfLinearEquiv <|
    spanSingletonEquivLocalizedAway (mul_right_injective₀ (by norm_num : (2 : ℤ) ≠ 0)) ℤ

/-- On `ℤ` at `(2)`, `toIdealTransform` is injective. -/
theorem injective_toIdealTransform_span_two_int :
    Function.Injective (toIdealTransform (Ideal.span {(2 : ℤ)}) ℤ) := by
  rw [← LinearMap.ker_eq_bot, ker_toIdealTransform, Submodule.eq_bot_iff]
  intro m hm; obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff.mp hm
  have hpow : (2 : ℤ) ^ n * m = 0 :=
    hn ((2 : ℤ) ^ n) (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (2 : ℤ)) n)
  exact (mul_eq_zero.mp hpow).resolve_left (pow_ne_zero n (by norm_num : (2 : ℤ) ≠ 0))

/-- Non-vacuity witness: `(Ideal.span {(2 : ℤ)}).idealTransform ℤ` is nontrivial. -/
theorem nontrivial_span_two_int : Nontrivial ((Ideal.span {(2 : ℤ)}).idealTransform ℤ) :=
  injective_toIdealTransform_span_two_int.nontrivial

/-- On `ℤ` at `(2)`, `toIdealTransform` is not surjective (reflecting `H^1_{(2)}(ℤ) ≠ 0`). -/
theorem not_surjective_toIdealTransform_span_two_int :
    ¬ Function.Surjective (toIdealTransform (Ideal.span {(2 : ℤ)}) ℤ) := by
  intro hsurj
  have hbij : Function.Bijective (toIdealTransform (Ideal.span {(2 : ℤ)}) (ModuleCat.of ℤ ℤ)) :=
    ⟨injective_toIdealTransform_span_two_int, hsurj⟩
  have hzero : IsZero ((localCohomology (Ideal.span {(2 : ℤ)}) 1).obj (ModuleCat.of ℤ ℤ)) :=
    ((toIdealTransform_bijective_iff (Ideal.span {(2 : ℤ)}) (ModuleCat.of ℤ ℤ)).mp hbij).2
  exact not_subsingleton_iff_nontrivial.mpr localCohomology.nontrivial_one_span_two_int
    (ModuleCat.isZero_iff_subsingleton.mp hzero)

/-- Contrasting torsion witness: `(Ideal.span {(2 : ℤ)}).idealTransform (ℤ ⧸ (4))` vanishes. -/
theorem subsingleton_span_two_quotient_four_int :
    Subsingleton ((Ideal.span {(2 : ℤ)}).idealTransform (ℤ ⧸ Ideal.span {(4 : ℤ)})) := by
  let e := spanSingletonEquivLocalizedAway
    (mul_right_injective₀ (by norm_num : (2 : ℤ) ≠ 0)) (ℤ ⧸ Ideal.span {(4 : ℤ)})
  refine e.toEquiv.subsingleton_congr.mpr ((LocalizedModule.subsingleton_iff).mpr fun q ↦ ?_)
  refine ⟨(2 : ℤ) ^ 2, ⟨2, rfl⟩, ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul,
    Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have h4 : (2 : ℤ) ^ 2 ∈ Ideal.span {(4 : ℤ)} := by
    rw [show (2 : ℤ) ^ 2 = 4 by norm_num]; exact Ideal.mem_span_singleton_self (4 : ℤ)
  exact Ideal.mul_mem_right r _ h4
end ArithmeticWitnesses

end idealTransform

end Ideal
