module

public import TauCeti.AlgebraicGeometry.Grassmannian.Points

/-!
# Contravariant Pullback Along Surjective Linear Maps on Grassmannian Schemes

Let `R` be a commutative ring, let `M` and `M'` be `R`-modules (with no finiteness, freeness, or
projectivity hypotheses on `M` or `M'`), and let `k : ℕ`. Following Grothendieck's quotient
convention, `Module.Grassmannian.scheme R M k` represents `A ↦ G(k, A ⊗[R] M; A)` on affine
`R`-schemes.

For any surjective `R`-linear map `f : M →ₗ[R] M'`, this module defines:
- `Module.Grassmannian.comapSurjective f hf`: contravariant pullback sending
  `N' ∈ G(k, A ⊗[R] M'; A)` to `N'.toSubmodule.comap (f.baseChange A) ∈ G(k, A ⊗[R] M; A)`,
  injectively and naturally in the `R`-algebra `A`, respecting identity and composition.
- `Module.Grassmannian.schemeSurjectiveHom k f hf`: the glued contravariant morphism of schemes
  `scheme R M' k ⟶ scheme R M k` over `Spec (.of R)`, intertwining classifying morphisms
  `toSchemeHom` with `comapSurjective f hf` and satisfying contravariant functoriality.

## Main declarations

* `Module.Grassmannian.comapSurjective`, `Module.Grassmannian.comapSurjective_def`,
  `Module.Grassmannian.toSubmodule_comapSurjective`,
  `Module.Grassmannian.comapSurjective_injective`, `Module.Grassmannian.map_comapSurjective`,
  `Module.Grassmannian.comapSurjective_id`, `Module.Grassmannian.comapSurjective_comp`:
  contravariant pullback on Grassmannian points along surjective `R`-linear maps.
* `Module.Grassmannian.schemeSurjectiveHom`, `Module.Grassmannian.schemeSurjectiveHom_toSpec`,
  `Module.Grassmannian.toSchemeHom_schemeSurjectiveHom`,
  `Module.Grassmannian.schemeSurjectiveHom_id`, `Module.Grassmannian.schemeSurjectiveHom_comp`:
  glued contravariant Grassmannian scheme morphism over `Spec (.of R)` and its functoriality.
* `Module.Grassmannian.comapSurjective_proj_fin_two_int_witness`: concrete `ℤ`-witness separating
  kernel and non-kernel pure tensors under `comapSurjective`.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct Module

namespace Module.Grassmannian

/-! ### 1. Contravariant pullback on Grassmannian points -/

section SurjectivePoints

universe u v₁ v₂ v₃ w

variable {R : Type u} [CommRing R] {M : Type v₁} [AddCommGroup M] [Module R M]
  {M' : Type v₂} [AddCommGroup M'] [Module R M'] {M'' : Type v₃} [AddCommGroup M''] [Module R M'']
  {k : ℕ} {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- Contravariant pullback `G(k, A ⊗[R] M'; A) → G(k, A ⊗[R] M; A)` along a surjective `R`-linear
map `f : M →ₗ[R] M'`, sending `N'` to the kernel of `N'.toSubmodule.mkQ ∘ₗ f.baseChange A`
(whose underlying submodule is `N'.toSubmodule.comap (f.baseChange A)`). -/
noncomputable def comapSurjective (f : M →ₗ[R] M') (hf : Function.Surjective f)
    (N' : G(k, A ⊗[R] M'; A)) : G(k, A ⊗[R] M; A) :=
  ofSurjective (N'.toSubmodule.mkQ ∘ₗ f.baseChange A)
    (N'.toSubmodule.mkQ_surjective.comp (LinearMap.baseChange_surjective A hf)) N'.rankAtStalk_eq

/-- Definitional expansion of `comapSurjective` via `ofSurjective`. -/
theorem comapSurjective_def (f : M →ₗ[R] M') (hf : Function.Surjective f)
    (N' : G(k, A ⊗[R] M'; A)) :
    comapSurjective f hf N' =
      ofSurjective (N'.toSubmodule.mkQ ∘ₗ f.baseChange A)
        (N'.toSubmodule.mkQ_surjective.comp (LinearMap.baseChange_surjective A hf))
        N'.rankAtStalk_eq :=
  (rfl)

/-- The underlying submodule of `comapSurjective f hf N'` is the preimage of `N'.toSubmodule`
under `f.baseChange A`. -/
@[simp, grind =]
theorem toSubmodule_comapSurjective (f : M →ₗ[R] M') (hf : Function.Surjective f)
    (N' : G(k, A ⊗[R] M'; A)) :
    (comapSurjective f hf N').toSubmodule = N'.toSubmodule.comap (f.baseChange A) := by
  rw [comapSurjective_def, toSubmodule_ofSurjective, LinearMap.ker_comp, Submodule.ker_mkQ]

/-- Contravariant point pullback `comapSurjective f hf` along a surjective `R`-linear map is
injective. -/
theorem comapSurjective_injective (f : M →ₗ[R] M') (hf : Function.Surjective f) :
    Function.Injective (comapSurjective (k := k) (A := A) f hf) := by
  intro N₁ N₂ h
  ext1
  have hsub := congrArg toSubmodule h
  rw [toSubmodule_comapSurjective, toSubmodule_comapSurjective] at hsub
  exact Submodule.comap_injective_of_surjective (LinearMap.baseChange_surjective A hf) hsub

/-- Naturality of `comapSurjective` with respect to scalar extension along an `R`-algebra
homomorphism `g : A →ₐ[R] B`. -/
theorem map_comapSurjective (g : A →ₐ[R] B) (f : M →ₗ[R] M') (hf : Function.Surjective f)
    (N' : G(k, A ⊗[R] M'; A)) :
    map g (comapSurjective f hf N') = comapSurjective f hf (map g N') := by
  algebraize [g.toRingHom]
  have hg : IsScalarTower.toAlgHom R A B = g := AlgHom.ext fun _ ↦ rfl
  let φ := N'.toSubmodule.mkQ ∘ₗ f.baseChange A
  have hφ : Function.Surjective φ :=
    N'.toSubmodule.mkQ_surjective.comp (LinearMap.baseChange_surjective A hf)
  ext1
  rw [← hg, map_toAlgHom_toSubmodule, comapSurjective_def, toSubmodule_ofSurjective,
    toSubmodule_comapSurjective, map_toAlgHom_toSubmodule]
  let eqB := (φ.quotKerEquivOfSurjective hφ).baseChange A B _ _
  have hcomp : eqB.toLinearMap ∘ₗ baseChangeMkQ B (LinearMap.ker φ) =
      baseChangeMkQ B N'.toSubmodule ∘ₗ f.baseChange B := by
    apply LinearMap.ext; intro x
    induction x using TensorProduct.inductionOn with
    | tmul b m => simp [eqB, φ, baseChangeMkQ_tmul]
    | add x y hx hy => simp only [LinearMap.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
  have hker := congrArg LinearMap.ker hcomp
  rwa [LinearEquiv.ker_comp, LinearMap.ker_comp] at hker

/-- `comapSurjective` along `LinearMap.id` acts as the identity on Grassmannian points. -/
@[simp]
theorem comapSurjective_id (N : G(k, A ⊗[R] M; A)) :
    comapSurjective LinearMap.id Function.surjective_id N = N := by
  ext z; simp [toSubmodule_comapSurjective]

/-- Contravariant composition law for `comapSurjective` along composable surjective `R`-linear
maps `f : M →ₗ[R] M'` and `g : M' →ₗ[R] M''`. -/
theorem comapSurjective_comp (f : M →ₗ[R] M') (hf : Function.Surjective f)
    (g : M' →ₗ[R] M'') (hg : Function.Surjective g) (N'' : G(k, A ⊗[R] M''; A)) :
    comapSurjective (g ∘ₗ f) (hg.comp hf) N'' =
      comapSurjective f hf (comapSurjective g hg N'') := by
  ext1
  rw [toSubmodule_comapSurjective, toSubmodule_comapSurjective, toSubmodule_comapSurjective,
    LinearMap.baseChange_comp, Submodule.comap_comp]

end SurjectivePoints

/-! ### 2. Glued contravariant scheme morphism along surjective linear maps -/

section SurjectiveScheme

universe u

variable {R M M' M'' : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
  {k : ℕ} {A : Type u} [CommRing A] [Algebra R A]

variable (k) in
/-- The contravariant morphism of Grassmannian schemes `scheme R M' k ⟶ scheme R M k` induced by a
surjective `R`-linear map `f : M →ₗ[R] M'`, glued across the standard chart cover `x' : Fin k → M'`
from the classifying morphisms of `comapSurjective f hf` applied to the universal chart points. -/
noncomputable def schemeSurjectiveHom (f : M →ₗ[R] M') (hf : Function.Surjective f) :
    scheme R M' k ⟶ scheme R M k :=
  homOfPoints
    (fun _ _ _ N' ↦ toSchemeHom (comapSurjective f hf N'))
    fun _ _ _ _ _ _ g N' ↦ by
      rw [← map_comapSurjective, toSchemeHom_map]

/-- `schemeSurjectiveHom k f hf` intertwines classifying morphisms `toSchemeHom` with
`comapSurjective f hf`. -/
@[reassoc (attr := simp)]
theorem toSchemeHom_schemeSurjectiveHom (f : M →ₗ[R] M') (hf : Function.Surjective f)
    (N' : G(k, A ⊗[R] M'; A)) :
    toSchemeHom N' ≫ schemeSurjectiveHom k f hf = toSchemeHom (comapSurjective f hf N') :=
  toSchemeHom_comp_homOfPoints _ _ N'

/-- `schemeSurjectiveHom k f hf` commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem schemeSurjectiveHom_toSpec (f : M →ₗ[R] M') (hf : Function.Surjective f) :
    schemeSurjectiveHom k f hf ≫ toSpec R M k = toSpec R M' k := by
  refine scheme_hom_ext fun A _ _ N' ↦ ?_
  rw [← Category.assoc, toSchemeHom_schemeSurjectiveHom, toSchemeHom_toSpec, toSchemeHom_toSpec]

/-- `schemeSurjectiveHom` at `LinearMap.id` is the identity morphism on `scheme R M k`. -/
@[simp]
theorem schemeSurjectiveHom_id :
    schemeSurjectiveHom k (LinearMap.id : M →ₗ[R] M) Function.surjective_id =
      𝟙 (scheme R M k) := by
  refine scheme_hom_ext fun A _ _ N ↦ ?_
  rw [Category.comp_id, toSchemeHom_schemeSurjectiveHom, comapSurjective_id]

/-- Contravariant functoriality of `schemeSurjectiveHom` under composition of surjective
`R`-linear maps. -/
theorem schemeSurjectiveHom_comp (f : M →ₗ[R] M') (hf : Function.Surjective f)
    (g : M' →ₗ[R] M'') (hg : Function.Surjective g) :
    schemeSurjectiveHom k (g ∘ₗ f) (hg.comp hf) =
      schemeSurjectiveHom k g hg ≫ schemeSurjectiveHom k f hf := by
  refine scheme_hom_ext fun A _ _ N'' ↦ ?_
  rw [toSchemeHom_schemeSurjectiveHom, ← Category.assoc, toSchemeHom_schemeSurjectiveHom,
    toSchemeHom_schemeSurjectiveHom, comapSurjective_comp]

end SurjectiveScheme

/-! ### 3. Concrete `[Nontrivial]` pullback witness over `ℤ` -/

section IntWitness

/-- Concrete `[Nontrivial]` witness over `ℤ`: for the surjective coordinate projection
`π : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ)` (`v ↦ fun _ ↦ v 0`), there exists a rank-`1` Grassmannian
point `N' : G(1, ℤ ⊗[ℤ] (Fin 1 → ℤ); ℤ)` whose pullback `comapSurjective π hπ N'` contains
`(1 : ℤ) ⊗ₜ[ℤ] (Pi.single 1 1 : Fin 2 → ℤ)` and excludes
`(1 : ℤ) ⊗ₜ[ℤ] (Pi.single 0 1 : Fin 2 → ℤ)`. -/
theorem comapSurjective_proj_fin_two_int_witness :
    let π : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ) := LinearMap.pi fun _ ↦ LinearMap.proj 0
    ∃ (hπ : Function.Surjective π) (N' : G(1, ℤ ⊗[ℤ] (Fin 1 → ℤ); ℤ)),
      (1 : ℤ) ⊗ₜ[ℤ] (Pi.single 1 1 : Fin 2 → ℤ) ∈ (comapSurjective π hπ N').toSubmodule ∧
        (1 : ℤ) ⊗ₜ[ℤ] (Pi.single 0 1 : Fin 2 → ℤ) ∉ (comapSurjective π hπ N').toSubmodule := by
  let π : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ) := LinearMap.pi fun _ ↦ LinearMap.proj 0
  have hπ : Function.Surjective π := fun v ↦
    ⟨Pi.single 0 (v 0), by ext i; fin_cases i; simp [π]⟩
  let x' : Fin 1 → (Fin 1 → ℤ) := fun _ ↦ Pi.single 0 1
  have hid : ∀ i : Fin 1, (LinearMap.id : (Fin 1 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ)) (x' i) =
      Pi.single i 1 := fun i ↦ by fin_cases i; rfl
  let N' : G(1, ℤ ⊗[ℤ] (Fin 1 → ℤ); ℤ) :=
    ((chartBaseChangeEquiv ℤ ℤ x').symm ⟨LinearMap.id, hid⟩).val
  have hker :
      N'.toSubmodule = LinearMap.ker ((LinearMap.id : (Fin 1 → ℤ) →ₗ[ℤ] _).liftBaseChange ℤ) :=
    toSubmodule_chartBaseChangeEquiv_symm_apply x' ⟨LinearMap.id, hid⟩
  refine ⟨hπ, N', ?_, ?_⟩
  · rw [toSubmodule_comapSurjective, Submodule.mem_comap, LinearMap.baseChange_tmul]
    have h0 : π (Pi.single 1 1) = 0 := by ext i; fin_cases i; simp [π]
    rw [h0, TensorProduct.tmul_zero]
    exact N'.toSubmodule.zero_mem
  · rw [toSubmodule_comapSurjective, Submodule.mem_comap, LinearMap.baseChange_tmul, hker,
      LinearMap.mem_ker, LinearMap.liftBaseChange_tmul]
    intro h
    have h0 := congrFun h 0
    simp at h0

end IntWitness

end Module.Grassmannian
